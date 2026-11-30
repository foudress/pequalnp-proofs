import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100706__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfff0f0f0fff0f0f0c0000000c0000000fff0f0f0fff0f0f0c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0f0f0ff00000000000000fffffffffff0f0f0ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff8f0f0fff8f0f0c0000000c0000000fff8f0f0fff8f0f0c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff880000ff00000000000000ffffffffff880000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0f0f0ff000000c0000000fffffffffff0f0f0ff000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff8f0f0ff000000c0000000fffffffffff8f0f0ff000000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (12, 76), (14, 30), (14, 78), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (64, 68), (66, 70), (72, 76), (72, 88), (74, 78), (74, 90), (80, 84), (80, 88), (82, 86), (82, 90)]
def r1sG : List Nat := [4, 6, 12, 14, 14, 20, 22, 22, 24, 26, 26, 28, 28, 64, 66, 72, 72, 74, 74, 80, 80, 82, 82]
def r2sG : List Nat := [68, 70, 76, 30, 78, 84, 30, 86, 88, 30, 90, 30, 92, 68, 70, 76, 88, 78, 90, 84, 88, 86, 90]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81424428193860, 81475766469720]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x61458db6
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa8000000000002aaa8000550055000000000055005500aa00000000000000aa00000141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff0079f1c003e000063ff3236d7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8ff4579f5caa3e90abebff3276d7ff5b7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 64, 68)] (by decide +kernel) (by decide +kernel) low_120

namespace S_95
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 93), (64, 68), (65, 69), (66, 70), (67, 71), (67, 83), (72, 76), (72, 88), (73, 77), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (80, 84), (80, 88), (81, 83), (81, 85), (81, 89), (82, 83), (82, 86), (82, 90)]
def r1sG : List Nat := [4, 5, 6, 7, 12, 13, 14, 14, 15, 15, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 64, 65, 66, 67, 67, 72, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [68, 69, 70, 71, 76, 77, 30, 78, 31, 79, 83, 84, 85, 30, 86, 31, 87, 88, 89, 30, 90, 31, 91, 30, 92, 31, 93, 68, 69, 70, 71, 83, 76, 88, 77, 89, 78, 90, 79, 91, 84, 88, 83, 85, 89, 83, 86, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [82528251566156, 31985985869854, 82562409972819, 89176797290072, 89159697843283, 29752502535198, 29786962936862, 82588179776600, 32003165733918, 89159714625619, 81424445035334, 81428739938374]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 5
  | 5 => 81
  | 6 => 168
  | 7 => 44
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd773638d469bd7fb59df5aea89deb1b76d27f50
  | 5, 0 => 0xdca80540dbb2e7a3db74a73fd57c7f27d354c0afd0920aedc9ee87e5c2d06272c19f9c69bf32f997bb3e479eb41aac3cb1cfcef2b0a6e59fac5330b5ac4d42a3a6d451d5a4a9f843a22f9243a05643599ddbdd5998af05e48646a3b082e8c8347dba7ff97d5026497a243f7372c298ce7077adfa6b590ba06a31d1f16973438b5bc9bcb35a41bb67546b97c65406f75150f2662450a3fc1c4ea3c5414d3b5e8a4d17b98949031a4e48c4049f4124593840d14b7a4082ad063f2b4c553485bfaa3347857a320b59aa31cc5b9e2bec69ea2880816b225891671d47a62413e770ee0f336cb80dd39a600ae1bd8b08d33e7d08217de305e41775047f899301057df4
  | 5, 1 => 0xfcb93595fc1e4da0f7841452f5ad4707f223e01eee5be546edcac24fed7e3366ec62e7acec0120c9eb07ba5ce5d572d4e4721c15e3a8f603e38d1b09df554119dcf380f0
  | 6, 0 => 0x5b1680ff5a38cf1f57dd450d5479077d52adf4f651b368b95193967351123fa350338ef64e5a15a94d0247934bde6469493e9618486d835c42d5407041e9521b3ff00e5c3d43f7053ac8deab3a5949f036a9239e35f7b4c235d291d2354e035333f3210032d5dd5d3178bb003113e9d42f8afe2b2e5a38222b4d0e412958a38e2894ea32241be5fc23ed28fb2191aca72045feb6201bf7a01fabe4921e13370b1dd6fe441d317e921c98c297196cd32018a4109e163c85b4127f44eb1117348a1081a2b40db9142c0d0da5660a3f9858092fefa808d33e7d085fb2a007c53258072b072b06dfb0e00680adef047f8993042e5b14031c93390285775d0007b398
  | 6, 1 => 0xbaf7cf90baaba8f4b9a2527cb6d73b30b5bdb607b2ad599eb09173a9af7f30faad82f6a5ac7489feabe5e80eab2ac360a92f41bba8beb3d0a7c2754fa6646c86a494864da21a204da1405b639efe77369de876069c0e13db9b7b146c9a677f2a98af05e498a705a397ed192a92613ec492464c2191eb88aa90f8204c8f7122aa8c2416488bdde98a8a0241dd89ad683a8740627985baf2e183ffe23783d52acc83ab7319837bece680d06db980a20ca7802728ec7f5097207dacc2ec7bee08717922cf3877d83d70755dd770743bf74d72f21ec0729eb32e70c477316eca75c568086ff9664f54916636d4ed64e415725ede7bd75eaae2525dc85cc05bbbb1cf
  | 6, 2 => 0xfe90c564fe31c273fde3a773fb1bb63cf614cee4f3a76d4aea751bb2e976a105e59d1defe5580a5de49714f9e4506f26e393840de022180adf7d3487dd46188ddc60e246dc54c348db39348ad9afdd26d9667cead7d7d0ead62ddf44d4d159abd380472bd105e12bd0ea866ad0550bdaccf9f234caeef1acca612a65ca30f1e8c884586cc819a5d8c7b68be8c19f9c69c0c1930abf2626acbc1cb87cbb5e60fa
  | 7, 0 => 0xfe90c564fa27f0cbf614cee4f0660ed2efc707c4ec0b32d9e63e0d27e4506f26de7714cdde02a806dd0337f1dc0183aadbe94161d6cbe2acd309f04abf6890afb94a8c52b6d73b30b146d476abd398e1a3407d8c98d50eed981c673a937eb9948d056f3f83d52acc7fb0708f77d83d70755dd7706e68de9264d78d5f635a9ce359870de04bba737539b48ded37a98d65305b944b2e5a3822263adc022045feb61a9ed4b00ab1a88408bdcc8708374284
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc88000000000000cc880000c8c8000000000000c8c80000ff88000000000000ff880000cc00cc0000000000cc00cc00ff00000000000000ff000000f0f0f0f000000000f0f0f0f0cc88cc0000000000cc88cc00ffffffff0000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaaa0f0f0f0f000000000f0f0f0fc8c8c8c800000000c8c8c8c8ffff000000000000ffff0000ff00ff0000000000ff00ff00cccccccc00000000ccccccccfffafffa0000000000000000c8c8c0c000000000c8c8c0c0
  | 0, 2 => 0xff00ff0000000000cc00cc00fafa000000000000fafa0000aaaa000000000000aaaa0000f0f0f0f000000000c0c0c0c0888888880000000088888888cc88cc8800000000cc88cc88ffaa000000000000ff000000cccc000000000000cccc0000
  | 0, 3 => 0xcc88888800000000cc8888880000000000000000fffffffffffff0f00000000000000000c8c8c8c800000000c0c0c0c0ffaa000000000000ffaa000000ff00ff0000000000ff00ffaaaa00000000000000000000ccccc0c000000000ccccc0c0
  | 0, 4 => 0xcccccc0000000000cccccc00c8c8888800000000c8c8888800ffffff0000000000fffffff8f8f8f800000000f8f8f8f8c0c0c0c000000000c0c0c0c0ffaaff0000000000ffaaff00ffcc000000000000ffcc00003333ffff000000003333ffff
  | 0, 5 => 0x55ffff000000000055ffffffff000000000000f0f00000f0f0f0f000000000000000005555555500000000555555558888888800000000ccccccccccc8ccc800000000ccc8ccc8888800000000000088880000ffaaaaaa00000000ffaaaaaa
  | 0, 6 => 0xff88ff8800000000ff88ff88fafafafa00000000fafafafa333333330000000033333333f0f0000000000000f0f00000ff00f00000000000ff00f000cc88cc8800000000cc00cc00f0f0f0f000000000f0f00000ffff00000000000000000000
  | 0, 7 => 0x337733770000000033773377373737370000000037373737ff00cc0000000000ff00cc00fffa000000000000fffa00000000ffff000000000000ffffffaaffaa00000000ffaaffaaaaaaaa0000000000aaaaaa00ffff000000000000cccc0000
  | 0, 8 => 0xff00ffff00000000ff00fffffafafafa00000000aaaaaaaaffff000000000000ff000000c888c88800000000c888c888ffcc000000000000cccc0000fafaf0f000000000fafaf0f0aaaaaaaa0000000000000000aaaaa0a000000000aaaaa0a0
  | 0, 9 => 0xfaaafaaa00000000faaafaaaffffffff00000000ff00ff00ff00ff000000000000000000fafaaaaa00000000fafaaaaaffaaffaa00000000ff00ff00cccc888800000000cccc8888444444440000000044444444050505050000000005050505
  | 0, 10 => 0xffffffff00000000ccccccccf0f0f0f000000000f000f000fff0fff000000000ff00ff00fffff0f000000000fffff0f0ffffffff00000000f0f0f0f0ffaaffaa0000000000000000bbbbbbbb00000000bbbbbbbb333300000000000033330000
  | 0, 11 => 0xfffafffa00000000fffafffacccccccc00000000c0c0c0c0ff00aa0000000000ff00aa00eeaaeeaa00000000eeaaeeaa00ff00000000000000ff0000fcfcfcfc00000000ccccccccffffffff00000000ffff0000fffff0f000000000ffff0000
  | 0, 12 => 0xfafafafa00000000000000000a0a0a0a000000000a0a0a0aff00ff0000000000f000f000ffccffcc00000000cccccccccccccccc0000000000000000ffffff0000000000ffffff00cccccccc00000000cccc0000fafafafa00000000f0f0f0f0
  | 0, 13 => 0xeaeaeaea00000000eaeaeaeafff0fff000000000fff0fff0f000f00000000000f000f000aaaaffff00000000aaaaffffccccffff00000000ccccffffff00ff0000000000ff000000fcfcfcfc00000000fcfcfcfcaaaaaaaa00000000ffffffff
  | 0, 14 => 0xffaaffaa00000000aaaaaaaaffccffcc00000000ffccffcccccccccc00000000cc00cc00555500000000000055550000ffffcccc00000000ffffcccc00aa00aa0000000000aa00aa555555550000000000000000005500550000000000550055
  | 0, 15 => 0xffffffff00000000aaaaaaaaeeeeeeee00000000eeeeeeeeffffaaaa00000000ffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x608400406083804060830040a08200406080804
  | 5, 0, 0 => 0x182c11c00a6c10a340141821400ca83046078051808b9300a305820c014182205402832c0850050628a8e00a305942601428b0428028c16089005164410a00a0c80f1c01460b0434028c16085095
  | 5, 0, 1 => 0x60938f00a085154a01460b049802830440980504407a500a305a446015103042802a104107805182c90e00a0c10f4001460b1a38028c16083805182c11f00a78d8b04294182143cea9b06085005
  | 5, 0, 2 => 0x16c450f60a30182240146022468028c06086805180869a00a6c5821401458214bc028b5c287ad5060882c00a7860b04ad460b04a8029e06085155060852900aa01822001460b0420029e060880f5
  | 5, 0, 3 => 0x180c11f00ae81822001418214e4028c160958051609c1300a31b82080141b60440028304414805060880f00a6c58224014d8b04d4028b682879d5660880f00a7860b04494f0c16086a8c16099005
  | 5, 0, 4 => 0x160a18f00a6c5820e014582203cea8384085005060880082a0c10a800141822ad4028c1609f805182c13e00a6c58220015e82203c02bc16085005160893b00a30582020145821aec029b16287005
  | 5, 0, 5 => 0xc160a2005
  | 6, 0, 0 => 0x182c14a1e01860b48085006182c10a9201860304289806160880f7601800c16089005182c10a90018602144cd006180850f4a01860b6c09a806182db021a01800c160868058e0850f7601860b042a3006182c1121e0185c504287806
  | 6, 0, 1 => 0x182db0a1c0185825c287806182e7821401862806085006182c50f1c01860b145078063c30182143d860b048c9806193810a1f358f0c042879a618e85822401860b9808500618e85826a018f0c1608513616085157601864b16085006
  | 6, 0, 2 => 0x3c3058214b1860ba6287ad618085171e01863a16287006182db022001860b04280526160880f00c1860b042a8806180c10a5801863716085006180852c3401860b043e8006182c1105201860b04407806182c1350105864704287806
  | 6, 0, 3 => 0x182c1100105860b0455a806182c1516a01858304407806060850f7601ac8b04287b06b02c10a1e01860b055c9806042879a7601860bac287806182c50e010586550428780616085137601863a16088006182c7b51c01aa0b68287806
  | 6, 0, 4 => 0x182f0021401860304287806180850f3401865f16085006160852c7601860b203c7006182c15e1e01865d0428780618cc10a1e01818214407806182c15c14018602143ed806182e10214018f0b04287bb6160c10a2a01860b05687806
  | 6, 0, 5 => 0x3c305b60429860b143b3006182c1102a018602ca287806182c1641e01862816085006182c1571f8d8f0c160850f6c40c10a1e01aa0b04407806182c1611e01860b2c085006180db0214018182143c030618d810a3401860b14547006
  | 6, 0, 6 => 0x180c10a0105860214680416186c5821401860b041098063c31d0b0429863d04287806d07860b04298603043da806006c5821401460b0460780618087b534018d8b04287806182c10a019d863a06085006182c1136a01863a0428d006
  | 6, 0, 7 => 0x160856c7601860b04b1a806182878e34018582143dd806182c10f4001860b144c70063c305821505908b04287806182c10a24019d1b16085006182c10a1e758582d63dd806182c10a1a01866a04287806182f4a31e018f0c16087b56
  | 6, 0, 8 => 0x180c10a2a0186021454d006742c10a7601860b05ac7806a80c10a1e0180030428a80519bb68a1e01860304407806182c1271e018f0c162878e6180880f3401800304407805182c110260185b60429d806180c50f1c01862216085006
  | 6, 0, 9 => 0x16085381e01860b05d47806182c10ae801860b6c085006160853b0105860b042b60063c305821455b98b04407806182c52c1c018602146b9006182c10a01c5860b042b800616087b57601860b05bc50063c30582203d860b62287806
  | 6, 0, 10 => 0x182c10f6a01860b04347806182c10aee01858a1e39d80618e85821401b40c16085006182c1105801867604107806
  | 7, 0, 0 => 0x3010a1e680300182c10a2601860bd20850f00e30582ae287807182c134143c038cec2c10a1e01ea0c160850f00e0060b0428a806182c10a463c0380182c1101e01860b05e450f00e0060b143c7006f030582143c038c160c10a1e01c00c160850082c30582143cd007
  | 7, 0, 1 => 0x1938582143c038c160850f018dc60b042880f00e30582143dd8073c30582143c0380160850f7601860b042820f00e3370b04287807182c10a1ed4038c160857a1e01c00c160852c00dcc60b04287807182c10a1e3803803c30582143dac8c160850f00e0060304287806
  | 7, 0, 2 => 0x305821ed4030c160b68a1e01c00c742c10a00d8860b0428780718e8582143c038c160850f00c1c60b04287809ae0060b6c085006182e982143c038c16d810a1e01c60b04287805ae0060b04287806
  | 8, 0, 0 => 0x60b04287806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x79840000000061e400000007ff840000f0007803c0000007fe000000000781fbff00f0007987c0fffff8000000
  | 0, 1 => 0x1cccd665972afffff87e040000c0c061e7ccff0007fffc0000ff07fe03f0e0f0e079e7cc1cffd000000000000061e7cc
  | 0, 2 => 0xff007803c01c0007e5fc001c000665940000000001e3cc00c0c061870800f0c07987c81c0007fe0000e0000079e400
  | 0, 3 => 0xc0c0798708000007ffffffff000000000000c0c001e3cc1c0007ff9400ff00f801fc0f1c0000000000e0000079e7cc
  | 0, 4 => 0xe0f00079e7c000c0c061e708fffff801ffff00c0c7e1ffff00000001e3cc1cff07ff97f0e00007ffe4001fffff861bff
  | 0, 5 => 0xe3fff8006bffff000781f800000000000000e333299a68d500c0c079e7cc00f0c079e7cc0000006184001cccd7ff972a
  | 0, 6 => 0xffc7ff87f81cccd7e5ffff1f0f1f86183300000781f800000007fe03f000f0c07803c000000781f800ff0000000000
  | 0, 7 => 0xff0f3f867837ff3f3f9e183300f007fe03c01c0007fffc0000fff80003ff1cffd7ff97fa1ccc06659720ff000079e400
  | 0, 8 => 0xfffffe03ff1cccd665972aff0007fe000000c0c06187c8e0000079e4001c0007e5ffff1cccd00000001c000665972a
  | 0, 9 => 0x1cccd7e597fafffffffe03f000ff000000001cccd7e5ff2a1cffd7fe03f0e0c0c079e708e030201860c4e333281a0000
  | 0, 10 => 0xfffff879e7cc0000078003f000ff07fe03f0ff0007ffffffffffff81fbff1cffd00000001fcfdfe79f3b1f0007861800
  | 0, 11 => 0x1cffd7ffffffe0f0e001e3cc00cc07fe03201cfcd67d97eaff000001fc00e0f0e079e7ccfffffffffc00ff0007fffc00
  | 0, 12 => 0x1cccd00000001cccd064040000ff078003f0e0ffe079e7cce0f0e0000000ffff07fffff0e0f0e079e4001cccd781fbff
  | 0, 13 => 0x1cccd665f7ee00ff07fffbff0000078003f01cfffe6597ffe0fff879e7ff00ff07fe0000e0f0e7f9ffff1cccd7ffffff
  | 0, 14 => 0x1cffd665972ae0ffe7ffe7fce0f0e07803c0e300019a6800fff0e7ffffcc1c00d001940ae33328000000e30028006805
  | 0, 15 => 0xfffffe65972afcfcf67df7eeffccd7ffff2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa4a082f9a540648082e9e540b6aa87ffa54080f002f8a3c092aa07fea14049557fa9fbffa4f082f9a7c0fffffd575ebf
  | 0, 1 => 0x3cccd665972ab6aa8056040064d0e2e9e7ccffaa87fffd4092ff07fea3f0e4f0e2f9e7ccfffffd575ebf64d0e2e9e7cc
  | 0, 2 => 0x92ff07fea3f07d8887edfd403c888665950049557fa9fbff24c0c2618708a4f0c2f9a7c8beaa87ffb540e4a082f9e540
  | 0, 3 => 0xa4e0c2f9a748000002a8a140fffffd575ebf64d0e2e9e7ccbeaa87ffb5406d00f8015c0f3c8884451400e4f0e2f9e7cc
  | 0, 4 => 0xe4f082f9e7c064c0c2e9e7486d55f8015ebf6dd5ffe9ffff405062a9e3ccbeff87ffb7f0f6aa87ffe5401b5f7d061abf
  | 0, 5 => 0x415578004abfffaa87fffd4049557d015abfc333299a68d524c0c2e9a748e4f0e2f9e7cc248082618500beeed7ffb76a
  | 0, 6 => 0xb6ffc7ffa7f87dddffedffff1b0f1d061833490007a9f94092ff07fea3f0a4f0c2f9a7c849557fa9fbffffaa85575c00
  | 0, 7 => 0x5b0f3d0658379b2f1d16183392fa07fea3c0ffaa87fffd400055780002bfbeffd7ffb7fa3ccc86659720ffaa87fffd40
  | 0, 8 => 0x92ff7ffea3ff7dddff65dfbfffaa87fffd4024d0c2e9a7c8f6aa87ffe5407dddffedffff3cccd445162a3cccd665972a
  | 0, 9 => 0x3cddd7edb7faffffffffffff92ff055602b07dccd7edff6abeffd7ffb7fae4e0c2f9e748c030209860c4822200120000
  | 0, 10 => 0xffffffffffff49557fa9fbffdbff7ffffbffffffffffffffffffffffffffbeffd55716ba3fcfdf679f3b1b0a05061800
  | 0, 11 => 0xffffffffffffe4f0e2f9e7cc92ee07fea360bcfcd6fdb7ea6d0080015c00edf5fff9ffffffffffffffffffffffffffff
  | 0, 12 => 0x7dddfd455ebf34888044040092ff07fea3f0f6ffe7ffe7fce4f0e051468cffff87fffff0e4f0e2f9e7cc7dddffedffff
  | 0, 13 => 0x7cdcf6edf7eedbff7ffffbff005507a8a3f03cddfe6597bfe4f5faf9e7ff92ff07fea3f0edf5fff9ffff3cccd6edb76a
  | 0, 14 => 0xbeffd77797baf6ffe7ffe7fce4f0e2f9e7ccc322019a6840fffae7ffffcc2c00d001140ac33329124895410028004805
  | 0, 15 => 0xffffff77dfbffcfcf6fdf7eeffeed7ffff6a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 123 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 123 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 123 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 123 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 30
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcaeef1acc1e12a018e7cad2c027022f5
  | 6, 0 => 0xfbb499c7fb3748e5e76567abe6298117dd3249b3dc0183aac4a12a8c9e86f7579e2506ba981c673a901bf6448f0f263d8d8a200e88e4515373da72516e68de926db588ec5fd5ebf55a855e08525fead3482f42f847996e7e42f86f823ebae16537a98d652e6b3fd013f27ec211cf43e608bdcc87076bf6f6
  | 7, 0 => 0xf37fab4ad89c0bcf91cea01a681b1772315bc64502700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc8100c8100c8100c8100
  | 6, 0 => 0xc81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 81 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 81 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 168 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 44 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 44 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (82, 83), (82, 90), (82, 114)]
def r1sG : List Nat := [19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 66, 67, 67, 72, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [83, 56, 88, 57, 89, 58, 90, 59, 91, 96, 97, 98, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 96, 97, 98, 83, 99, 88, 104, 89, 105, 90, 106, 91, 107, 88, 112, 83, 89, 113, 83, 90, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82648514443360, 56192421879864, 82683140530259, 89177267058776, 80440899359584, 47396228194360, 81544707520864]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x535d4855
  | 5, 0 => 0xfb5c8ea6f15ec3438f08449c86d829fa7ddfb68f7ae0c8df77a67ebb6629a672
  | 6, 0 => 0xd717d1f4cd1a06918519e59a739f5dad599af9dd569c0c2d41e4e9c037f61ac4
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf080f080f080f080f080f080f080f08f0f00000f0f00000f0f00000f0f0000808080808080808080808080808080800f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0800000f0800000f0800000f080000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f0f0f080808080f0f0f0f08080808f0a00000f0a00000f0a00000f0a0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0000000f0000000f0000000f00000000000000f0f0f0f000000000f0f0f0f
  | 0, 2 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x70cc12a8c256815833040a3585405199250298254014663840a3314805
  | 6, 0, 0 => 0x70cc1541861541a0600cc12816233054061992a8018c154100619950201866785406
  | 7, 0, 0 => 0x660aa006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc607fc7fffc001fe001ff00c0c60604607fc03ffe01e01000007ffff8000000180001ff00ff0007f87fbffffe0000000
  | 0, 1 => 0x1cffd667fd7fc00001fffffff00fff807ff80003031fffff811c000660007ff83c39e1e19e100000000007fbffffe00001ff
  | 0, 2 => 0x1cccd7ffffe64733359999599
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dffc6affc7fffd551feaa1ff24c0c60604606d803f5401e0192aabfffffaa9b5551aaaa1ff49ff02aff87fbfffff5555f55
  | 0, 1 => 0x7dffd6effd7fc00000aaaa0aa00aab80557802dbabffffffab7d5546eaa87ff93c39e1e19e1495502aaa87f9b55500000155
  | 0, 2 => 0xbeeeffffffeecf33359999599
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 4 => 1
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb8327d1
  | 5, 0 => 0xd7c05a15aff4d6466ec591036a336ce13a117fb71f14a971
  | 6, 0 => 0xc71ce7d4a8c1c4c760d528e8530637b920203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x2008000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (12, 76), (14, 30), (14, 78), (20, 84), (22, 30), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 68), (64, 96), (66, 70), (66, 98), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [4, 6, 12, 14, 14, 20, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 64, 66, 66, 72, 72, 72, 74, 74, 74, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [68, 70, 76, 30, 78, 84, 30, 86, 56, 88, 30, 58, 90, 30, 60, 92, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 68, 96, 70, 98, 76, 88, 104, 78, 90, 106, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [81544691071072, 90392319907908, 81561902400610, 28786118116382, 81476305044568, 81484557736004]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57bd62654fde4433354249de
  | 6, 0 => 0xef1d8f74557adc514900c2cb4121a499239d0cbe
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab54000001540000015400000154000002aaaaaaaaaaaaaaaa22222222222222255555555000000005555555500000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a11111111111111111111111111111111002aaaaa802aaaaa802aaaaa802aaaaad5555555555555550000000000000000
  | 0, 1 => 0x15554000155540001555400015556aaa80002aaa80002aaa80002aaa800055005500550055005500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x746325463505432105
  | 6, 0, 0 => 0x4832a064863206749832649835060463205
  | 7, 0, 0 => 0x4983206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff000000000ff00ffffcccca1cda0000fffff00000000f0f0ce0ffe38ccccca1cdafffffffff00ffffff000000000
  | 0, 1 => 0x3ff00fff001ffc00ff000ffe003f000ff0ff1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x555506d48492055550ff48ffffeeeefbeff924afffff49002495f0f0ce4ffe38ccccca3cdab6dfaaaaf00b7ffffaaaaf92b7
  | 0, 1 => 0x2df00aaf0017fd20ff550ffe84bf055ff0ff5c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 1
  | 5 => 9
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcea238ca
  | 5, 0 => 0xe2313763e0c55da4d899606bbfe59930bca1ccee86840d857f724ef66f1ec21e3ff12003
  | 6, 0 => 0xd37497c9d208be0ac9dcc0d1ade52d5477c76deb606222843134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x84102841024010000000c8101c810184102c810148102
  | 6, 0 => 0x200002000000000100001000010000200002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 68), (64, 96), (65, 69), (65, 97), (66, 70), (66, 98), (67, 71), (67, 83), (67, 99), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 84), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [4, 5, 6, 7, 12, 13, 14, 14, 15, 15, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 64, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 80, 81, 81, 81, 81, 82, 82, 82, 82]
def r2sG : List Nat := [68, 69, 70, 71, 76, 77, 30, 78, 31, 79, 83, 84, 85, 30, 86, 31, 87, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 100, 101, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 68, 96, 69, 97, 70, 98, 71, 83, 99, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 84, 88, 112, 83, 85, 89, 113, 83, 86, 90, 114]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [82665690519628, 29924401897528, 32003165733918, 79354272633696, 32123424823326, 82665725772897, 28786134573368, 89177332401240, 82700387501139, 89176894489683, 29924401890334, 82588381108292, 90392336750916, 49603807830072, 28820595368248, 82648514443360, 29889941488670, 82700053716548, 89297153573971, 89177334167640]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 35
  | 6 => 477
  | 7 => 1271
  | 8 => 573
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x99f864711fc79d8f
  | 5, 0 => 0xfacba0bde5c6c2c1dc797f86d47bcb66d0c0dba4c99a3d99c4efb5edbbf41633b4675148af2a1ad3a78488c69ef932e49c8bcaba9ab3405f916f1b7790b6d015903315878b502d2a846d9b7f7d6e73c87c76eccc66cf19bf56cb431c4b46219b3e2803803ad5ac4c316ccf093156bb1925d0ce501117936f0f7f11830c8de31809bf654209558cb1018c4c23
  | 6, 0 => 0x2161bc5e2092aea61f5690ca1f34ac341dfe42be1d7f29fc1c7f7e491b16bdc11ab99d9c19aa20e11935f44c18fe09c61898b6e0180a07a117c26f2e173974ec16cbddbb168a2651157a9d111534a23a14e66f9f13d2d9e813cf386b1327a08a1250de42123225fb111df14b10f3578510e121b8103e6e1f102f2ae60f2149610f1860cc0f126c620da4120c0cb997390c9eb4a40c7c13100c049bc30aefbcca0a3779d8093da96208e7d04a08b288a008b24a8308ad5f2308390eba07ea117407dccaf807b98ee2076c8b220626906e0548e5cc040add5003eb20ac03da5f8103d0530a031d4bfb023496f0020a4ffb0114896b0108cdc200c36fed0025a6db
  | 6, 1 => 0x3b49bbed3afaed733ad680b83aa615583a33b17839fd015b3993104939792a8f383a89723794270f3749333f3701c37136bd1708369897ea368be2bc3578ff7f34f3f92c349bfa43337c4276336ec9d7331fb1bf32a5ff6d32994a4c3220654a3203e59e30e30fc2302bd0f72f8f9a762f842f0e2f7f58c82e85bf0b2dcfa2bb2d7402e62d6f445b2cb615eb2caabde22bd108bf2afe22fe2adaf74629e3389a2972f8c42963d1a72917edf728bdd32d287c928627e51a1c27d0ead3275a4acf26ef9f8d26ac982b26ac2c2a261d6b82260edbc025c98aab259f1e35256cedb8255bca9e24d8077c24a77fc923d20f7523a1f86a2321f02c2319360f220fa3fb
  | 6, 2 => 0x62534b7f61efff01618e4d9d61874cf7615b11f05f476c845f40440d5f10d0c25d6039695cf82f0f5c9aeb535c93bafc5bde2b9a5b98ae1f5b9330a75b8153c65b0be0ed5abb9baf59a66b8758a6362758287ed357a1d9da56f6aaae56a3870154b60490549fb7ee53c0fad252d0fd3051a00bb950c0888d4f0efe2d4e4b293b4dfc75294db272544cac7a4d4c861e9f4b90a4104b32ab0e4b179d7c4ab994464a722e714a189521493464f1490f44fa47e6d68747da46a347bdd9e447114a0d46f15bf846a8aadc447fc1c1438a47324196a3d941407a2a40d44b2440cad6b1401d5ec23f54a44e3e4643853e344ee33dd55a553d4b0fe63be3069c3bda709f
  | 6, 3 => 0x81a4c1be811498b3811460e080d06a7f80b2b5f1800b7c407e7e89477e39b0677d42ef567d3228027ce6f0ad7cd47dcf7c81b4da7c6a3d7b7bad63887b7494f67b2aa31c7aee6e397ab5cbe67a6bb2e5791602f9789afcba786ef1a8784495017768f9a177359c47772cdd2576737ed17613aa55744c4a8073e36f6073bff12e73baed47739fc7c171addb4c71390a9b70aa29c6703f70ab6db8cfe16d7e0e756ce433bb6c8893e66c2a9f886bfcf97e6b2c35e86b1f46206a7dab586a00cedb69ed442969dddbec69c10fb569a7b6d169a541896962800869084d0768f7c99a67daf66267b3f5ca670eb9bb66e57bd366c3d65464f030cc64493c9e63ca26cc
  | 6, 4 => 0xa3fb17f3a3897502a35986a1a3244e17a288b7fba25bd25ea1e95c79a15280b4a101eba29fc986f29f457a479f0916c49f08c9d49e8045b29dffdf949d1d05c19b689c559b58a68b9b0223519ac2ff709980d327996bdf4c9794a6959687e4ae966fbb0e955b36a5946ec98093b448ee92a81689916f1b779130a65590edbfd48fd5198d8fb3ba7e8f9e412c8f89439b8f6b61068e8ee4388e5145e68e310d2a8d93eb878d2e94bb8cf5b61e8c15b1748be0f9628b785a318b27de318aef07ec8ab3ac428a03ebd889b4bc2689a6fdf487737666875febc387576aa7871318c886166edc85640154854c0b77852b012b839452c18344ba6b825507ea81c29498
  | 6, 5 => 0xca177b52c9ac4ac8c960c1c3c95a43b8c9439cb4c93cc506c87d169ec7e005e5c69243edc4cff4c7c4c6cb5ec4731d75c2e9d613c20c212ac139ab93c11ea442c0f0c566bf857b3bbf5a2a13bf00a3b5be181ba9bd58f4f8bd3c3391bc8bc069bc4c1450bc44da16bbd49a40ba20fd34b978ca80b96108cfb9587aceb86250f7b7aef793b6b06e5ab6a91299b6893e44b598bfbdb4ce64eeb4637d48b422a4b6b3a9d350b322f903b1c02771b02528b5afed83a0aef6d2c9adc9e379adb1f6ffad24a444ac3c6165ac1e17cba9e7e77ba979e408a93b089ba92d7f37a8f82a4ba8169d9fa7316ecda6f8aefea5ab598aa54dc7e2a5001ff4a4be6970a4a64133
  | 6, 6 => 0xead0ebb7e9680186e9120d69e8aed713e87286f7e7db0e8de7640347e759b557e7476e2fe704dad0e701596ae6ac1afee4b04cc2e4993647e455ed0ee432b5cce26e17a1e1ecb516e1e99c55e1d625c8e0e979afe050451bdfd7dfabdf56d9e8df026020decb4b77dec3d910dd2ef7eadcfd0f8edb233c7bdacd0affdaaa02f4da958fe1da613f44d91b2d43d8a22c28d864823bd7b8639fd6a4eb6bd697596ed60cc101d5f34d7dd59a1703d4e9be3fd4a4528ad3815378d36a3eb5d31d94fbd3043c17d2f5d223d2a0adcad1cab274d13f4121cf756c95cf3b9f46cec06eeece7ff206cdea721acd491dc2cd00c5fecc4325bbcab6c184caad4e53ca291862
  | 6, 7 => 0xfc7ea6e8fc4ee5a5fb60ec2efa9ac4b2fa811ebaf99e1443f8a87676f6b31e28f5d78a13f4c57019f3bcb36cf2c574c6f2bfdd2cf2897e1ff1b23d04f1434a6cf0e99f95f0de5299f0be63d3f06f9e0eef834ab2ef72f422eec602deee52ef4aeda255a1ed4d884deba68102eb4332a8eaf3f1da
  | 7, 0 => 0xb4e86960b1def470b1cf3e20b0bcbd80a8682730a7fa2dc0a61ec200a439f390a43427b0a35e04f0a16b86a0a106d0709f56c9e09e815d90983d0930955fa560929abb70918becb0908571508ff05a508ec0ac908b20ca80891d3ec0858b50d0846faa10802870e07dca6b807ce0880073ebfe606eb86ba06e6a5af06e1b52406d3b6a906af3e7e067b72fa065e6867061b55f705d5d5b505b0d54a055d923e05356f3f04e05b2604a619a8046c56c70448e2bc03ab2eb503a63c32037b8987036f2d99034829b80308928502fecccd02f837d302d6b59701dd0ad401cb171101c0a2e701adefc00108cdc200d8376400d3eb2400a61875008156a600296a2e
  | 7, 1 => 0x19f6988819a3b79719a027c1190d62d619011df918e4ea4e18c96e7718660f52183776f31827dd85181c0ca31806591117f3691517dcf0d817b8136d173e0bcc16f4d725169dd27e1690cf79165ad6cc15ef054815e7beba15c96317158ea45c152e3375145506421443a933143cdd42140a07a413d5a2bc13cca60e13a92fb8139202bd13525e1413252f94132087721313846d1295148f124f981e122b43041217d21811b5688e11af082f1198e55d11949130115b7150115946a01104bc040fc744db0fbcc5970fa5401f0f2a234b0eea8c280eda3acc0e1b05030e150fb00dc3bf030d65691d0d3044cc0cd3c1610c965ca70c451f2e0c3c827c0ba052fb
  | 7, 2 => 0x26c083d6268e3f46267a268c260edbc025fe02b425c8bcd82551c1ca251ff9a024dc2bde24d8077c249ed59224510b1c244a9f27241397e423e0a01d23dea53123daaaca23d7913623d20f7523b7fcdb238fa2e9237f6d082333e8cc22fa8dcb22de9fba22b6f4382277646122732d06226f8be6226e5fe4224850102203a0be2192358f216f511921665c9f20e38a6120beddf120b904b8209172372086e9f020843979203127331e26eaf61e16f1201df150721da94dd21d8628481d2513cb1d2110ea1cfffb461cfbd5e31cda30641caf01861c3ecf361c135e181be0f1111bd7173a1bcad3701b675cdf1b112b631ae869901ae187861ad32a771a82b8fc
  | 7, 3 => 0x33488212332092d73315346132ead7df32d8423c32bdc41632b82aad326a6037323d584731e86e6d31da03f431667a2a313f2de730ea050630d324b630cdbf4d30c1874830b1fb2c3084f21b307643023029bc5c2fae21812fa77c282f890e292f81dc8a2f4f3ae72f3605002f3496002f01caf22ee83a8a2ee22eff2eb0408d2e62bb862e5aef112e2d98992e1b004c2de1a7bd2da28bf22d9f7a2d2d8fa4172d6574822c4f87552c46766c2c0bc31d2bdcf09b2bb254ba2ba56a5f2b895bc02b45d55d2b3fba992ae907422adb17f52abb391d2aacedf72a974a332a5c92ff2a23f4e028e9e73f28b5ac2028a5e6ce2891e9e2282aaa3b28115a8227805611
  | 7, 4 => 0x3f0028873ed3e4373e86b4693e6e63313e5784fc3e47ef593e453cd83e43a00d3d45f12b3d41f7523d3b064c3cf239d73cef58803cabcc2d3c57cc1b3c2cc8ec3be97a793bdd40a63bdc04213bc6ce883b8dcaae3b8ab2743b49bbed3b175ce43af7f12a3ae77a163ad32eb03a7944eb3a6769953a36cbd73a09f12339fd015b39d4aad939529d453927368d38b37c9b38153caa37f5fb6e37ed4d17373c43c53734ec33372af2c3370cfcf836f73e8c36d70d0736bab2ed36ae2358369a158a3684790b367e9fd2366d01ac365aa9d43621d65035d9d3b03511e8b535001e8d34b1ebf2345d26473441319e33c0807b33a88a1d33a0c5fd339a8ba23350d0d3
  | 7, 5 => 0x4c87408b4c5cf5284c44d5cc4c37c6724be803844bb611254bb054c54b96cca04b71dfa84b56c73b4b4b224f4b49022a4b1ddb444b0f9b704ac5b9a74a8523904a77870c49e1d715496e253748e36a4a4891a869484b38dc4842a79c481161ba47e6deab472c79c246e299804699e12446510cc9461875a545cf858c45be6a7d459003fa4581bb164575c7ca455f45b645570b56454c242045117b4044c5664a44b6707344a53e48446036eb443ebf02442856a044046dfa43a9c225438fa482434e2aa4431a0059430dda22428aa71b4286ca78425cbab84160afa840d2088b40bf425e4080d437406011a8401d5ec24019330d400170b13f7ec39d3f66c585
  | 7, 6 => 0x5a6aa0d55a5679105a25d20559fde2ca59b0721d59936b9e5971588e593190ac585f81d5582e95fb5821f3d657105f8756b38935569d4a9c56996fef568b717456719112563da6fe55db901b55b2637e55a41e6f556ef3b35517ad0b5504e7825503964854ff352254edeb3854c5c3a154a85da1549072755462dc16541639a45410e65d539ee2765336fdd752e854d0529eb8125235187252052695518db77e517d032a51390d62512a4ed851187d615091884c508aa8df507963dd503ee0055025c54b4f4a9ac84f071e7b4ee6b9a24e6ece624e55f4f74e52724d4e4481e94dd8066a4db3d8414d9dd3c94d9b1f0e4d4c8d534cb0d6d94cafc42b4c9e3ebe
  | 7, 7 => 0x6808ce9367ae4f0f6791cdda67626fc1675cdf6967429e4466e948406620dbfc66028f3c65da0a8765961224654ca819653b971b6451957a637f1e3c632f3cb5630a18df62e8ab4962d1bbfe62c5b000629bc29f6236c44d61f799d661f330ba61e7721761534d4360fb732f60ed95f060cc931c60b0a066607aee0f607552795ff81b615ff72cc25fb177df5f508c135f4173ee5f0410315f02e4255ec12da15ea905645e83809f5e7a70745e5e39bd5e3bffa95e21f32a5e2052c05e168d085e0842b65e0501665ddd122b5d2a089a5cdf973d5cc5affb5c9683485c8b7c2c5c74f67a5c6f7e7f5bf3cfaa5bc1c96e5b6d81d35ae63bb05ad4c3805abeb49d
  | 7, 8 => 0x75a999bc75a5dada75336791747e9d507430d2da7429f33473a2ad45737b8eb1736600f4735aef7773528da173405c5672ebefca72b1571272723b4772626e60725d1312725c1e6272378e61715f0c54713c407e71390a9b710d8c1d70ec57cc70abd6ca708c04e070833a4e703e3a6a703d20ac70303bef7014f6926fc74e8e6f61bd9c6f0d31046edb41df6ea2cc196e93a4626e8dae2d6e6c0d696e5bde596de78ef06cf638bd6cf2dada6c9e0db56c5f0b096c583cad6c1d2efc6c0ef7276b9f19b56b828e3b6b7def1f6b47c2456b12ba756adf05166ac05b686a9942516a5d6d8d69f047d169d17f0b69c10fb568c9207468c8a28a68b04f7268700b72
  | 7, 9 => 0x8156f9b5813bbc6e80980f6f800b7c407fe70c397f9565377f1601b17ecb9a337e7e89477df65ff57da4d4247d990a207d89fc987d86201f7d475ee27d3ddfc77d2cd0197cf9946c7cf068a87caee35a7c049b887bfaa2187bf58cb67bd4fcb57bce67de7bb9b36b7b92d5907b5841cd7b5428607b4e4f277b4e07a07b1a1ca07ab762d07a9af9cf7a8977857a3c7af979fe75a079f31e18798c0a6d796ca7a0795538f87900302378ce81dc78975718787d85aa787729be785591a87818316777f5cd54776d562d775abe127747599877353d237734fe5277210dc976f458da76f2570576b79a6b768628ac761b00327613468f75f169c575cfaff675b2caa2
  | 7, 10 => 0x8cafb00e8c0fcc978c09a78d8bd8e1a98bcf54e98bc1e06c8ba4d5568b7186288b41456d8ac96ee18a9f34e18a55d2268a516a6b8a4cadd089c800c88951777288f805f588dc4f8288c3331f88bc8d9a88a91eb68882b637880cee8687ef607b87e2d2c087bd0df287bc1b078768387b8754db4c872c744a871318c886c239008698f625864bb01b85fcbcd385d9911b859142d4858bc6a58550838c852758b684e4168c84b70d6c84b012848496e31e84964c1683fff40483b3d10983af0ef9836042e5835d07e98327345183134f6282e3420f82a18ab28285c69182649a2082268c018215a08081e2ca1681bdfde081b2137381834a0a817466718159c9f0
  | 7, 11 => 0x9b78c7539b7673659b680f909b56ddee9b1930ec9abc16a09ab2a5309a383f6a999ffc31999572f6997b641d99599e19994f053598ef890998c009e398349cdc97ee712497ac487c979656a297332a149714bc0196ffd3bf96ec295d965daa89957ed42b9564ff67950e8f5a94e3145094e1a587936a6f3e92f47ab5926ace63920711b691efb2f691e1bce691bb27d0919a97cf912ca47d9113a2ba90779954901abae7900d9bf08ff611ae8f9568fc8f5a87fa8f5371058f4736618f0e14ce8eb24bdd8e7adc4b8e3dd48c8e24fbd48e2367cb8e112fb38dea01ac8dd853868dcebdaf8dc1baaa8da56d178d5e7dd98d5841f38d44168d8d32f1478d20592c
  | 7, 12 => 0xa6f4aca9a6b9f95aa6b7216ca699e0a7a6572f44a5b7b460a5894e32a5458070a4f6b60ba4d55030a4d3afe8a48eb513a450281ba443ff5ca40dcb03a3fa86d9a38b0130a378b4b9a363e25da32921f5a31f8dcaa31ddd0da2d8e078a2d7f20ba2d4b0bba2b19b44a29e7d11a2754b28a20981f4a1d567b1a1d49452a1be52efa17419bfa16f16eaa1519496a08300a5a02cd5ed9f8d98769f7e5b969f73db939f473ef19ef5815a9ee672889ee33ce79ecbd49d9ebf4db09e8aa9979e88e1079e8045b29e32ebb99e18a1319e176ecb9e103f359e0b91d79dede79d9db3b2ca9d826ce29d56dcac9d1992669c0cd8479bec60869bd8e9f99bab27c59b7a6047
  | 7, 13 => 0xb2e488ceb2df2d80b2b73e45b2115aa0b2050e1db1ea7882b1bb3335b1a32fb5b19fc955b12eba5eb0d92a91b0b93c27b09778cab096b845b067c973b05ddf64b0062f0cafdf39f1afbdde2cafabdab9afa095e0af82b266af7c2f46af67e2a1af5c0aa0af52cb6aaf44ccefaec80526ae322b3fae1cc239ade460c9adc0bf04acda571bacc2a15daca577b9ac9d4b7eac8c4250ac2d1129ac124d99abd93535aba94887ab983b43ab95d520ab739c09ab5dbfffaa1d5a1caa0b4670a9efc862a9cf8fa6a9b9bcbfa975b853a96ea61da92d13a9a92cf8e1a9287ba8a8dbced6a8c8c70fa8b2df49a8658d1aa855b37ba830697da7beda6da7504c7ea71a47eb
  | 7, 14 => 0xc086b354c057779fc04f9ca4c047c27ec023fe07bff9f808bf3fd4d6be74658dbe006b84bdc054e3bd67066dbd4fa6e4bd0af0f5bc98177ebc8f75a7bc7dd573bc7cbc86bc53f60abbc3745abb7b8236bb3418a8bb174d9cbb119da2bae7df74bace1b3bbac6341eb9b52887b9509c4ab94cd0e8b9375b9fb8f24769b89a4bd5b88b3d03b87e39feb87d3650b864182bb84bc6d0b7f02d8fb78e6097b739b4d9b730d39fb72f2cf1b72bcdb7b7071ed1b6c626e1b6a0808bb63c00ebb5ecfbc9b5a4d64fb57b861fb56e394bb55bb435b558a759b54488cab50de9bfb50cda0bb50a61c8b4ac0da2b47928f6b422a4b6b3dd09e5b35a91ceb32718a8b2e6f780
  | 7, 15 => 0xccccd2a2cc8bc1fbcc669e25cc34ea2ccb5fd5d2cb4a570dcb385833cb321656cb214f4fcad384d9ca413250ca3f92b3ca31ef17c9f7080bc9e5c2adc9b8d592c96865f5c945605bc93cc506c91b24fdc8a798c7c8863ca7c86f33eac81c2891c7d6f5bac77d6521c74bee12c71ad989c6b2796bc67ed741c5d9fc4ec5d810bac5cbca26c59b4121c56630fac5469705c52ebadcc5186684c4852277c4731d75c4427a68c43be9b6c4198dc8c4177da0c40fef96c3e25d53c3b5201bc3378b52c3246cf4c31dbbbfc2f96f19c2db7a5ac2cff149c2c60f4ac2c02331c2b50eb4c2b02354c248e519c21e179cc1d7e97bc1a7f180c17e92afc16f202fc1141562
  | 7, 16 => 0xd8b2ae45d855a002d8465216d83a1e93d7e44d6ad7b762f6d79fc674d739dc77d7244ef1d68ad725d682427ad66a4724d654ba97d61bb810d600ba5dd56ceadad4ac1907d46da0e1d46a1c4fd4149cced400d373d3c7b23dd3c73abbd39c51fed3984e2ad316e6c8d29e6d04d2868156d275bea4d2514c02d227c0c0d202a09cd1ffc9acd1f00881d1b12bfdd17678aed12d17d1d120e6c4d0f9b3c2d0b97efcd0af28cfd0a890fed0a6de54d09a947fd0563805d045cd86d02fd559d001ffc4cf7d6142cf5d67b2cf007eb0cefcf6b9cede042cce860bb7ce43d518ce2d735ace2061b1cdd8c93ecdbe22e3cd955fcccd8d7ed0cd37f8cbcd203388cce34eaf
  | 7, 17 => 0xe5abbc3ae4e6e788e4802607e459506ae457fac5e44e0aebe44dda14e3f0f065e3e5fccbe3ae8bf7e37f76d6e35e85afe35afae6e358d785e358905ce3408276e3006fe2e2f2b800e2acace3e2a5312be2443485e2279065e15d0f00e13de105e10476d7e0f8803fe0e9f8b1e0268d43e01c9ac7dfd7dfabdfcecda7df026020deafbc18de92ec96dde744e3dde397fcdde30552ddb4c4c7dda7b50cdd87a3d8dd749ccbdd6a2629dd455094dcc2863adcae06e2dc9b0a45dc77b289dc4734e7dc3351e5dc2535d0dbef145fdbbbd8b2dbb49797db5ed6a3db4036e2db3988a3db2d59dedb233c7bda706628da2dc1ecd9ec8cf9d9b69e25d95954fbd9384a3c
  | 7, 18 => 0xf33dafdbf2f19ae5f2cf0fadf293406af2840f3ff23d4da3f21c923ff2086d66f1deea0af1aa0670f14bf770f1378f9cf0bfdb39f0980234f08ea6edf042d506efeb3a30efd50b66ef9277bbef8b692aef2bee39ef08c131eefe3d26ee50e382ee293e05ede0a3acedb5ee6dedaa811feda63b9ded853575ed828e9eed5f8d4fed4a3ecaed207184ecd6a87fec1a55b1ec0c0acfeb4332a8eae07d5beab25453e9f30323e9a35f3de988f496e95de944e8d9930de8438673e81a3faee7ed8c62e7df2950e7c77049e7911db5e776c717e7640347e744fa7de73c13c8e7125129e6cb2dc4e69d1a69e65905a8e6422b07e5fd3d0de5d3c32de5c79adee5b49553
  | 7, 19 => 0xfffeb9c9ffa6754eff8e117aff68985bff0ccf6afedb5971fe204b9ffdd56a8efdd433f4fd9c6aa0fd8d0b63fd5aec58fce54cf1fcd6132afcc3d6bdfc6db308fc64944efc4a3acdfc09642efb9fd784fb4c1dc1fb449628fb1aa348fb0291e7fa954276f9e394d8f9dc8960f97bbcf7f94aabf4f91d2114f8e4b3acf87247fdf86e9ce7f84907b6f7f7b3a0f7b43823f7aedcd5f79fce03f778a92bf719cb24f6e335e7f6be1b59f6b2d1c5f6316362f6025e9df5fc8564f527517cf4cee2faf44aa8f3f42637cef4216b0bf3ebb465f3a93316f38b7a51f342bbfb
  | 8, 0 => 0x1f233dd11ee09f861dc4a91f1d6cc1251d29cf891cf51ab41ca7503e1c726da01bfa5e071bcad3701b7a5e6c1b5611741b2c93f61afe2ed51a8a871e19cec22119532120194af0fa191da05118f6971718d249fc188644d0182316f1166078f415c9f8f41499daaf13b9b29913a6229013741cbf13525e1413172ba7127e084312034bf411aa665d1147512f1134d98b10cf47f70e5087eb0d7d6c860cd5cba30c5d09e50c3965cf0b907baf0abeb7b10a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c156508ff991c07a4118e072f7f9a06f8520306e1b52406d3b6a906a7e25c048b09aa030b9f2e030285c302c61e3b02b2e7c0021425eb01dbcf08
  | 8, 1 => 0x35fd6649357b3705352c5bc1351f28e73415ef49340a2dc333fa8a6f33c660013380ffa7335439d7326090e2321af59831fa58a831e4c1ee31bcaba6316461b02e8161812e33970b2dc2dfc42d9c2f0a2d8fa4172d85324f2d5db3a82d3767d92d0125432c07c3d52be60a062b7606152b6edaf12b61d0852adb030f2a68cb132a4383fa2a0de9f82a03bd0c299e18fb28e43b1e28d33cda285ea28a283e128927fb74ab27b71d742770017727335ae82629e4ba25050bbd24c6e28524b741472472386923d66c0123d4433c23c8f7f123c3d3e622e9472922cbe4a5227c5c63224ab55921fceae321b1134020d53b2f20d44a15209f67771fdcceb81f598dcd
  | 8, 2 => 0x5320374052d9dbb35287781551e8ca484ff417044fb656414f3dc68f4f2eb7bd4f23b3f54f0792e54ee79c974beff0934bb054c54b8cf7014b4f885c4a80849f4982a83a48812873485d335648262bfc47e83f4847aa86504729fcca467d24f3462e36a1460f732745c4a49d44cc331244a1f9124464ac9d44542e9c437dd1d541bedf3841579f7d404bf1993fb6052e3f565a033f4c73e93ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583bef7fd43b860e3b3b772aa23b6203c23ae77a163acd677c3ac240543ab9038339c157c73958a0f33918c5e238bf936638b598033878e26b379bce513799a41a37933a553758d8c13740a3f8366502913621d650
  | 8, 3 => 0x6ba5f3e66ba28d866aad1ab56a08f33d69f4777369a020e968cac95767faecc967c3833566a83bea66a00faf661c891c65ac0cb865a9e55465a3f96a6589e6d0657e3cb165386bc564f452d764e74fd263c0dad3632f3cb56256236e623d59bb61ef8f4561c4ca0961aab76f6176ff93615cecf96068b1075fe8db155ed814615e9179445e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5d2be6265d2251fb5d17cb925cf92bd15c6f44e05c09abb45bc117205bbbe13e5ab1743c5aa50f235a85d80d5a659f515a3189ca59e3bf545843cc1457d4acff5759a0dd55cccda3555817c9551bf51d54e22ead544945c953af9a6d5398c6f2536d36bc
  | 8, 4 => 0x82912c5381a96b4a81825f16814eb243813494a080f8674380bf2f298059a2527eb1fcf27e64327c7e5546467e439ce07e3282a17e29b6107dbe67387cc8d37b7caee35a7c6b15987be224367be06ce07b71e4607b6994847b4f81ea7b34b1e67b0410d47adff66a7a915ed17a8977857a72d5957a5260d57a4a86af79fe75a079fcbc3979eed83c789c2ad6781bbe88775fe21d768099a47665f6b47656ba3b75df2cbd75ae762f75a5dada75a3384475846a727546e97a748abf9d744b2fc67433b9e773d65445736600f472f0848b72ddcc4d709007b3700d6a296fefbffa6f08a1796efb5b9c6d0443e06ce1db266ccba2d86c3fb0cc6c2af9786c0355d9
  | 8, 5 => 0x9e71833a9d99e6009d5b9bb69d5b548d9d4346a79d1eedb49cf57c319c702a6a9c5450049b2729919a64342499f3538199eba47299d191d89856c76d97ac487c976cea5a9749932f96bfd52d969dce7695dafd759575775e9430861d93ef512a9388c7ab93808039936e5d7d92e0a5cc92b76c1d9292db569258643392251e76913ca0a88f7e85b78f15c2b78e8a72468cf9d90f8cf5db518cac0e998ca131358bf9ac1f8abc432d8a80765f8a4cadd08a31c0758a2c30a9891d8b7388e0c85d887fc317887d9a7e87d44ae6873abcfc87229b2986b0ee8f869920c3863e8dca85618e778529b7e684f45e3c84a4eb09843c130383a7510f8379858d82bdd06b
  | 8, 6 => 0xc249bed2c2054b3fc0b1d38bc01f313fbe91cc00be3cff8dbdadf2e6bd0b56b6bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba841ad7ba7e2584ba5dd02cba193071b9a9397fb9821a74b91eec95b91526ddb8a6039ab7f3667ab787051bb6e81122b6d8d75bb54ee1f2b359fd8cb2eae545b2846bcbb2716118b1b9b89cafe6373aafb0dd90aec42586adeac070ad414d38ac928002ac857047ac6a2aeaabd1ae2fabb93d63aba938e9aa913bfaaa3c91dea9c4022ca9a9ef92a87d0737a69ea38aa6762c30a5979a20a54897d8a408e3d7a3d3bf86a3bc95ada2dc573ea2856c09a230c1eda1227608a0cdf1f59fb759849fabd1cf9e7fde83
  | 8, 7 => 0xe02ff8c6e0119ff1e00c7aa9dffc3c88dff6d8e6dfae7212df7e4a35dd2676c2dc730046dc2535d0db22e5a3dadfddefdacbd15ada3bba91d980a4dad909a4cbd8bf007fd76b586dd7244ef1d702bf77d6a4eb6bd6069045d56a2110d553ab03d513ef94d4f91132d4e71ac7d4289873d4029aa7d3e96be5d3261dd9d303e22ad2f20251d2e7ae7fd1bad79ed157a9bfcfe6e6c3cdd866edcdce6d7dcd94c6eecd8669b3cd75390ecd27f3c5cb4a5d35cb078035caada87dcaa8a944ca6f605dca30b375ca247a61c9ebfcccc9819739c749d4ecc6b13515c5abd254c57678aac520b378c50d2899c4fea445c4852277c44606acc35c2706c267a10bc25b793e
  | 8, 8 => 0xff59cf87ff42f187fe27bbcafe02d276fde618fefdae81a5fd95197efbdf11d5fbb7c077fb6d6566fa551912fa15893bfa0434e2f98187cef9305a69f88aecd1f889789af65a6128f617cac1f5e2e823f5d284e5f5a78aebf54c801ef50052a3f4d26aa8f4abbd70f4a87c20f49d0e79f16dda4df1551f9cf0fa02bdf0ca0198f0c94cbff09436cef014d348ef463ff4ee43f5cfed529dd5ed4cb68ced235708eb9a0147eb6e52dfeb693e5be9b49d18e9b0e5b2e955a311e90c618ae7a23e5ee6ede709e6e25abfe61bc707e5b3348ae548998ee5427ecae4c69a9de43e99c8e3db6be9e3006fe2e2699555e1693461e11b01c6
  | 9, 0 => 0xfb97cd91f4ea3e47ebbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b777c4cfb398956eb34acaf8aa179779a4f402a5a11191f490a7af9c904481bd8cbb457b85e9baae6aa615615c4f4d0e5c19f3644d8b8bdc4328eb013f2081f13d421e44343d60ba31caa44b2efa42272a92cbe412859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffccffccffccccccccccccccccccfffffffff0f0f0f0ffffffffc0c0c0c0ff880000ff880000ff880000ff880000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffc8c8c0c0ffffffffc0c0c0c0ff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ffff0000ffff0000ffff0000ffff0000ff88ff88ff88ff88ff88ff88ff88ff88888888888888888888888888888888880000ffff0000ffff0000ffff0000ffffc8c8c800c8c8c800c8c8c800c8c8c800ffffffff00000000ffffffff00000000ffaa0000ffaa0000ff000000ff000000
  | 0, 2 => 0xcccccccccccccccccc00cc00cc00cc008888000088880000ccccccccccccccccc8c80000c8c80000c8c80000c8c8000000ffffff00ffffff00ffffff00ffffffffaa0000ffaa0000ffaa0000ffaa0000ffffffffff000000ffffffff00000000ffffffffffffffffff000000ff000000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xc8c8c0c0c8c8c0c0c0c0c0c0c0c0c0c0ffcc0000ffcc0000ffcc0000ffcc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000000000000ffffffffffffffffcc880000cc880000cc880000cc8800008888000088880000cccc0000cccc0000cc88cc00cc88cc00cc88cc00cc88cc00
  | 0, 4 => 0xcccc0000cccc0000cccc0000cccc000000ff00ff00ff00ff00ff00ff00ff00fffffffffff8f8f8f8ffffffffc8c8c8c8ff00ff00ff00ff00cc00cc00cc00cc00c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0cc00cc00cc00cc00cc00cc00cc00cc000077ffff0077ffff0077ffff0077ffffcc888800cc888800cc888800cc888800
  | 0, 5 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ff00fa00ff00fa00ff00fa00ff00fa00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffaaff00ffaaff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffcc00cc00cc00cc00c8c8c8c0c8c8c8c0c8c8c8c0c8c8c8c0000000000f0f0f0f000000003f3f3f3f
  | 0, 6 => 0xffaaff00ffaaff00ffaaff00ffaaff00ccddccddccddccddccddccddccddccddff00ffffff00ffffff00ffffff00ffffffaaffaaffaaffaaff00ff00ff00ff00cc33cc33cc33cc33cc33cc33cc33cc33333333333333333333333333333333330055ffff0055ffff0055ffff0055ffffcc888888cc888888cc888888cc888888
  | 0, 7 => 0xff00cc00ff00cc00ff00cc00ff00cc00cccccc00cccccc00cccccc00cccccc00cc888888cc888888cc000000cc000000333300003333000033330000333300000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fc8c8ffffc8c8ffffc8c8ffffc8c8ffffff00f000ff00f000ff00f000ff00f000fffa0000fffa0000fffa0000fffa0000
  | 0, 8 => 0x33773377337733773377337733773377fafafa00fafafa00fafafa00fafafa00aaaa0000aaaa00000000000000000000fffaf0f0fffaf0f0fffaf0f0fffaf0f0aaaaffffaaaaffffaaaaffffaaaaffff8888888888888888ccccccccccccccccff00aa00ff00aa00ff00aa00ff00aa00ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 9 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c07777777777777777333333333333333300ff000000ff000000ff000000ff0000ffff0000ffff00000000000000000000aaaa0000aaaa0000ffffffffffffffffcccc0000cccc0000cc000000cc000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffaa0000ffaa0000ffff0000ffff0000
  | 0, 10 => 0xffff0000ffff0000ff000000ff000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff000000ff0000000000000000000000cccc0000cccc0000ccccccccccccccccffaaeeaaffaaeeaaffaaeeaaffaaeeaa33220000332200003322000033220000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 0, 11 => 0xffffffffffffffffcccccccccccccccc37373737373737373737373737373737aaaaaa00aaaaaa00aa00aa00aa00aa00ff888888ff888888ff888888ff888888ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f03333ffff3333ffff3333ffff3333ffffcc88ffffcc88ffffcc88ffffcc88ffff
  | 0, 12 => 0xc8c8fafac8c8fafac8c8fafac8c8fafaffaaaaaaffaaaaaaff000000ff000000ffaacc88ffaacc88ffaacc88ffaacc88f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ff00ff00ff00ff00ff000000ff000000cc88cc88cc88cc88cc888888cc888888333333ff333333ff333333ff333333ffcc000000cc000000cc000000cc000000
  | 0, 13 => 0xff33ff00ff33ff00ff33ff00ff33ff00550055005500550055005500550055ffff0000ffff00000000ffff0000ffffffffff00ffffff00ffffff00ffffff00f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f0000000aa000000aa000000aa000000aa0000ffccffccffccffccff00ff00ff00ff00
  | 0, 14 => 0xcc88ffaacc88ffaacc88ffaacc88ffaaaaaa0000aaaa0000aaaaaaaaaaaaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaafffa0000fffa0000ff000000ff0000000033ffff0033ffff0033ffff0033ffffcc88cc88cc88cc88cc00cc00cc00cc00ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8aaaaaaaaaaaaaaaa0000000000000000
  | 0, 15 => 0xffcc0000ffcc0000cccc0000cccc0000bbbb0000bbbb0000bbbb0000bbbb0000f0f0f0f0f0f0f0f0f0a00000f0a00000aaaa0000aaaa0000ffff0000ffff00000000ffaa0000ffaa0000ffaa0000ffaa00ff00ff00ff00ffff00ff00ff00ff000005ffff0005ffff0005ffff0005ffffaaaaaaaaaaaaaaaaaa000000aa000000
  | 1, 0 => 0xffcc0000ffcc0000ff000000ff00000033770000337700003377000033770000fffa0000fffa0000fff00000fff00000ccccffffccccffffccccffffccccffffcccccccccccccccccccc0000cccc0000ffffffffffffffffffaa0000ffaa0000ffaa0000ffaa00000000000000000000ffc80000ffc80000ffc80000ffc80000
  | 1, 1 => 0xffee0000ffee0000ffee0000ffee0000ffaaaaaaffaaaaaa0000000000000000cccccccccccccccc0000000000000000cc88cc88cc88cc88ccccccccccccccccfff80000fff80000fff80000fff80000c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0cc88cccccc88cccccc88cccccc88ccccf0f0f0f0f0f0f0f0f0000000f0000000
  | 1, 2 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ccc8c8c8ccc8c8c8ccc8c8c8ccc8c8c8fafa0000fafa0000fafa0000fafa000055550000555500005555000055550000ffff0055ffff0055ffff0055ffff00558888000088880000888800008888000037370000373700003737000037370000fafafaf0fafafaf0fafafaf0fafafaf0
  | 1, 3 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ff88ff88ff88ff88cc88cc88cc88cc88fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0cccccccccccccccccc880000cc88000033777777337777773377777733777777cccc3333cccc3333cccc3333cccc3333ffccff00ffccff00cccc0000cccc0000ccccccc0ccccccc0ccccccc0ccccccc0
  | 1, 4 => 0xffaaa0a0ffaaa0a0ffaaa0a0ffaaa0a0aaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0cccccccccccccccccc88cc88cc88cc88fafafafafafafafafafafafafafafafa55555555555555555555555555555555aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0fffafafafffafafafffafafafffafafa
  | 1, 5 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffccccccffcccccccccccccccccccccccc880000cc880000cc000000cc0000008888888888888888ffffffffffffffff0000000000000000ccccccccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaacccc8888cccc8888cccc8888cccc8888ff00c800ff00c800ff00c800ff00c800
  | 1, 6 => 0xfffafffafffafffafffafffafffafffacc88c888cc88c888cc88c888cc88c888ffccffccffccffccffccffccffccffccff88ff88ff88ff88ff00ff00ff00ff00c8c8c8c8c8c8c8c8ccccccccccccccccccc80000ccc80000ccc80000ccc80000ffff0000ffff0000ffaa0000ffaa000055555555555555550000000000000000
  | 1, 7 => 0x33223322332233223322332233223322aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc3333333333333333ccc8c0c0ccc8c0c0ccc8c0c0ccc8c0c000770077007700770077007700770077ffaaff00ffaaff000000000000000000ffffffffffffffffffff0000ffff0000
  | 1, 8 => 0xffff0000ffff0000ffff0000ffff008888880088888800888888008888880000555555005555550055555500555555aaaaaa00aaaaaa00aaaa0000aaaa0000c8c8ccccc8c8ccccc8c8ccccc8c8cccc00aa00aa00aa00aa00aa00aa00aa00aaccddffffccddffffccddffffccddffffff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 9 => 0xffc8ffc8ffc8ffc8c8c8c8c8c8c8c8c88888888888888888cccc8888cccc8888ffeeccccffeeccccffeeccccffeeccccaaaaa0a0aaaaa0a00000000000000000ffff0000ffff0000cccc0000cccc0000005500ff005500ff005500ff005500ffffaa0000ffaa0000aaaa0000aaaa0000ffffffffffffffffcccc0000cccc0000
  | 1, 10 => 0x8888ffff8888ffff8888ffff8888ffff8888888888888888cc88cc88cc88cc88ffaaaa00ffaaaa00ffaaaa00ffaaaa00cccccccccccccccccc000000cc000000ffaaffaaffaaffaa0000000000000000cccccc00cccccc00cccc0000cccc0000cccccc88cccccc88cccccc88cccccc880055ffff0055ffff00ffffff00ffffff
  | 1, 11 => 0xffaaffa0ffaaffa0ffaaffa0ffaaffa0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0fffafff0fffafff0fffafff0fffafff0c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8ff00ff00ff00ff00aa00aa00aa00aa003377ffff3377ffff3377ffff3377ffffff0000ffff0000ffff0000ffff0000ffff88ff00ff88ff00ff88ff00ff88ff00
  | 1, 12 => 0xffff00ffffff00ffffff00ffffff00ff05050505050505050505050505050505ff88ff88ff88ff880000000000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaacccccc00cccccc00cc00cc00cc00cc000000ffff0000ffffffff0000ffff0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00fffaff00fffaff00fffaff00fffaff00
  | 1, 13 => 0xffffffff00000000ffffffff0000ffffffffffffffffffffaaaaaaaaaaaaaaaa0000ff000000ff000000ff000000ff0088888888888888880000000000000000ffccffccffccffcc0000000000000000ffffcc00ffffcc00ffffcc00ffffcc00fafafafafafafafa0000000000000000fafafffffafafffffafafffffafaffff
  | 1, 14 => 0xaaaaffffaaaaffff0000ffff0000ffffffaaffaaffaaffaacc88cc88cc88cc888888aaaa8888aaaa8888aaaa8888aaaaaa888888aa888888aa888888aa888888fffafffafffafffaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffcc
  | 1, 15 => 0xff00ff00ff00ff00ffffff00ffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaafff0f0f0fff0f0f0fff0f0f0fff0f0f0ffccff00ffccff00ffccff00ffccff00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffccccffffccccffffccccffffccccff00cc00ff00cc00ff000000ff000000fffffffffffffffffafafafafafafafa
  | 2, 0 => 0xff0fff00ff0fff00ff0fff00ff0fffbbbbaaaabbbbaaaabbbbaaaabbbbaaaacccc00cccccc00cccccc00cccccc00cc050505050505050500000000000000000000ffff0000ffffffffffffffffffffff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff000000cccc0000cccc0000cccc0000cccc
  | 2, 1 => 0xffaaffaaffaaffaaffffffffffffffff33003300330033003300330033003300bbbbbbbbbbbbbbbb0000000000000000f0faf0faf0faf0faf0faf0faf0faf0faffffcc88ffffcc88ffffcc88ffffcc88aa88aa88aa88aa88aa88aa88aa88aa88ff00ff00ff00ff00ff00cc00ff00cc00fffffffffffffffff0f0f0f0f0f0f0f0
  | 2, 2 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000fffff0f0fffff0f00000000000000000ffff0000ffff0000fff00000fff0000033333030333330303333303033333030aaaa8888aaaa8888aaaa8888aaaa888800050005000500050005000500050005eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa55554444555544445555444455554444
  | 2, 3 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0000000000000000000ff00ff00ff00ff33333333333333333030303030303030fff00000fff00000fff00000fff00000fafafafafafafafaffffffffffffffffff00ffccff00ffccff00ffccff00ffccfffff0f0fffff0f0f0f0f0f0f0f0f0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 2, 4 => 0xffaafaaaffaafaaaffaafaaaffaafaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaa0000aaaa0000aa000000aa00000055555555555555555500550055005500555500005555000000000000000000000000ffff0000ffff0000000000000000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8fffafffafffafffafafafafafafafafa
  | 2, 5 => 0xff00f000ff00f000ff00f000ff00f08888cccc8888cccc8888cccc8888ccccffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff00550055005500555555555555555555ffffffffffffffffcc88cc88cc88cc88eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa
  | 2, 6 => 0xcccccfcfcccccfcfcccccfcfcccccfcff5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0cccc0000cccc00000000000000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaaffffaaaaffff0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaffffffaaffffffaaffffffaaffffffaa
  | 2, 7 => 0xfffffafafffffafafffffafafffffafafff8fff8fff8fff8fff8fff8fff8fff8ddddddddddddddddcccccccccccccccc00003333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeeccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaff88ff88ff88ff888888888888888888
  | 2, 8 => 0x3333333333333333ff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaa00aaaaaa00aaaaaa00aaaaaa00aa
  | 2, 9 => 0xccccccffccccccffccccccffccccccffff00ff00ff00ff00ff00aa00ff00aa00aaaaaaaaaaaaaaaa00aa00aa00aa00aaff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccff5555555555555555444444444444444444444444444444444444444444444444ffccccccffccccccffccccccffcccccc
  | 2, 10 => 0xaaaaaaaaaaaaaaaa88888888888888888888888888888888aaaaaaaaaaaaaaaa05050000050500000505000005050000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 2, 11 => 0xf0f00000f0f00000f0f00000f0fccffccffccffccffccffccffccffccffff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300ffaaffaaffaaffaaffaaaaaaffaaaaaa33332222333322223333222233332222f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f033333333333333333333000033330000
  | 2, 12 => 0xffffffffffffffffffaaffaaffaaffaa00ff00ff00ff00ffffffffffffffffff0033003300330033333333333333333300cc00cc00cc00cc00cc00cc00cc00ccfffcfffcfffcfffccccccccccccccccc0000000000000000ffff0000ffff0000ffffc8c8ffffc8c8ffffc8c8ffffc8c8ffaaffaaffaaffaafaaafaaafaaafaaa
  | 2, 13 => 0xfa00fa00fa00fa00fa00fa00fa00faff00fc00ff00fc00ff00fc00ff00fc00fffaaaaafffaaaaafffaaaaafffaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fffffafffafffafffa0000000000000000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0000ffff0000f0f00000f0f00000
  | 2, 14 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000ff44ff44ff44ff44ff44ff44ff44ff4400550055005500550000000000000000ff000000ff000000ff00ff00ff00ff00005500550055005500ff00ff00ff00ff88aa88aa88aa88aa88aa88aa88aa88aaffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 2, 15 => 0xfffafffafffafffafff0fff0fff0fff00055005500550055ffffffffffffffffffffccccffffccccccccccccccccccccffffff00ffffff00ff00ff00ff00ff00ffff0033ffff0033ffff0033ffff00330f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00330033003300330033003300330033a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
  | 3, 0 => 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeef0f0fffff0f0fffff0f0fffff0f0ffff5544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ffffaaffaaffaaffaaf0a0f0a0f0a0f0a0bbaabbaabbaabbaabbaabbaabbaabbaa
  | 3, 1 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffafffafffafffaf0f0f0f0f0f0f0f0
  | 3, 2 => 0xfff0fff0fff0fff000000000000000000000ffcc0000ffcc0000ffcc0000ffccff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccffffff00ffffff000000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 3 => 0xff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffaabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000aa88aa88aa88aa888888888888888888fffafffafffafffaff00ff00ff00ff00ff55ff00ff55ff00ff55ff00ff55ff00ffffffffffffffffc8c8c8c8c8c8c8c8
  | 3, 4 => 0xaaaaaaaaaaaaaaaaafafafafafafafaff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f50000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccccccccccccccccccffffffffffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffff00ffffff00ffff0000ffff0000
  | 3, 5 => 0xffff0000ffff0000aaaa0000aaaa000055555500555555005555550055555500aa880000aa880000aa880000aa880000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00ff55ff00ff55ff00ff55ff00ff55fffffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaffaa0000ffaa000000000000000000000000ffff0000ffff
  | 3, 6 => 0xf000f000f000f000f000f000f000ff0fff0fff0fff0fff0fff0fff0fff0ff00000000000000005555555555555555ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffff0000ffff0000ffffaaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000
  | 3, 7 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffccccffffccccffff0000ffff0000ffffaaaaffffaaaa0000000000000000ffffccccffffcccc000000000000000000000000000000000f0f0f0f0f0f0f0fffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0ffffffffffffffff
  | 3, 8 => 0xfffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffffccffccffccffccaaffaaffaaffaaffaaffaaffaaffaaff00005555000055550000555500005555ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc33333333333333330000000000000000
  | 3, 9 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00fffffffffffffffffff0fff0fff0fff0ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3014080040180802004
  | 5, 0, 0 => 0x4808022000282404010f80140c1e0207400a0902810380050d82404010d282404010c801412010c05000a09028042e00504808021600282402150a00140c130204000a1208804200f5030381a04002818080c05801412020082800a09040040e005
  | 5, 0, 1 => 0xd8240a0111282402230a00141202008a400a1b03038080c507010182800284822011387540c0e0609800a1b0480802195128181c040028240a011200143609010042ca0901004300050d824040111a824022210801412010d05000a060700818005
  | 5, 0, 2 => 0x6c12020086143609010042aa090280454005
  | 6, 0, 0 => 0xd8241c02008bd812010809862006048386a011780180c0e010403a0060d8241c04008698121e1a004200060483802330e80181204008c8620060481002300580181205020045e0060481004010a8018120e170045a00604808022d0580183609098100210604808021016001812020089c56006
  | 6, 0, 1 => 0x48080227218018120e009084c00604838820117801812401f8044e006048e008011380183609010047c1d60483804011e8018121302004780060483804011180181213020bc7600604810023a05801812131c80420006048e00401080018123701004300060484c08011b001812011383c28006
  | 6, 0, 2 => 0x484c02102680181202008c0004c62586c12020084181213020045a0060484c08010b80181202009283a00604808024919001812370084028006049200801080018123701040760060483804012380181202230042000604808203b00115812130100464006049100401080018120e0680448006
  | 6, 0, 3 => 0x4834ae01080018120e2b0045a5560483404011380181213020049e0060484402270e9518360902004203160d824040129875812521f8044e0060484c080128801812040404076006049400401278018360907010024e604878080117801812130089c4c006048044e0c0a001812040100430006
  | 6, 0, 4 => 0x483804301d80180c0e0217c180060d8247e01138758120e009784c006049000401138018120200840ba00604814ac01080018120e2e0044400604808025b0e80183609070100242604810ae011680181204008bc1600604878081c0e801812022d09c3a0060494004012c801812040096016006
  | 6, 0, 5 => 0xd8240401081258120200874c20060303880040800181202008c016006048045a260580181202008f81e006048041e320a0018360909808021060484c6a01080018120502004340060484c08012c8018120e2e004c00060489c3a3b0a0018120e008c0280060d824a0020089d800090100446005
  | 6, 0, 6 => 0x4838022313001824020089c3a00604808d4100780181238008404c006048042014348018121334004200060d8241c0117899812040099c160060499804011380180c0e080744c006049940801138018123802004640060484c081a1d80181213021902000604838c60131001836090981002276
  | 6, 0, 7 => 0x4808021d2c80181213008c84c00604808023e060018120111074e600604838040139001812050200420006048387e01168018121302004e20060d8240401139c18120113874de0060480802273700181204008403a6d6049b004011680181213020043000604808022f0013181202358401e006
  | 6, 0, 8 => 0x4838042f1d8018360607010201d60d82402100785183609010401e3b60d82408011682d8120e0107018006048100277058018121302004600060484c08101d8018120e318045e0060d8240401081d98125c020044e006048044e143a801812043a004200060d8241c04009798120e0091c4c006
  | 6, 0, 9 => 0x48380a011100183609070080242604808022f05801812011f07428006048087c1d1d801836093e0080210604810022f3d80183609070100223604838f401080758120400868160060d8247004008418120400840f200604838022f0a001812020081c1e0060480802273c001836090703402226
  | 6, 0, 10 => 0x48380801430018120e0200474006048d00401138018128502004200060480802840780181213020050600604a0808010820581280020045a0060d8241c040085983609098042026604808027f0e8018120200840fc0060d8241c040091d836090981002326048381a011500181213021f420006
  | 6, 0, 11 => 0x49b0040118001812020089c008e60484c08012fa358360907010021960484cc601080018120e010042a0060d8241c0400a31812040084042006048e00801168018128b02004200060483804014500181204080ec62006048d4028905801812024409c3a006000181c0406001412404380420006
  | 6, 0, 12 => 0x484c02100a00183609010044e926048dc0401080018120400908160060484c0401180018121e008903a006048380801488018121301040760060494002270a00181204010043400604970040113801812500109c76006048140801138018120e009c84c006048092001080018128f020045e006
  | 6, 0, 13 => 0x483804014b001836090125402106048385e3b130018120404004200060480802274a001812042b8045e00604a4c0801178018120108124280060484c08271d80181202081247600604838ac01179558120e0e0304c006048340a01110018000902804440050903822010807581235008b416006
  | 6, 0, 14 => 0x48093a01080018121302005380060d8241c04009c98120e0100536006048440210079518120400a683a0060d8241c0121099812011385000706048045e26058018120e1a0040e006048380401388018120200a643a0060480802980e8018120e01004300060483808012c00181202008412e006
  | 6, 0, 15 => 0x48e0080138801836090128c022760494004010d00181240010049e00604810025e0580181201138742800604838040118001812022d0401e00604810022f1880183609010044ea2604808021050801812a0010044e0060d824049f0084180009010042a0050d8249004008418120e020053c006
  | 6, 1, 0 => 0x490004012c8018120e008544c0060481408011900181213010045e0060d8241c04178ed8121e200044400604838028a1300181213020043400653024040113801812020097d2400604a940401180018120e1f8045e006048401e3b0a001812130200548006049b00401178018360907010380c6
  | 6, 1, 1 => 0x484c08321d80182402008401e00604814040113801812040088c160060d82480020089d812020089d540060484c080154801812132b004205560481402101300183609020045e0b6048395001168018120200840008160483402220580180c04080741600604a9c04010800181250010047c006
  | 6, 1, 2 => 0x484c086b0800181202008f800706048080227002c183609010049e1d604abc10010800181213021a8200060480802ae0780181237010044e0060481002470580181204040055a0060480802273a80181213080ec4c0060483808013b801800090100430005560241c0400aad81213020047c006
  | 6, 1, 3 => 0x483872015b0018120400868620060d8240a040084180c0e5a8103a00604808027e19001812b4008401600604838027113001836090f004441d60d8241c0400acd836090701002156048e0080159001812b1020045e006048380218130018120e010045e006048101001138018360907010028a6
  | 6, 1, 4 => 0x48100401118018120e0088974006258240401080018120113a48280060d8242604080ed8120e008c04c00604838022d2680181238020045e00604ad4260111001812131f80420006048080210002e5812b8020045a4c604a94040117801812020083c7800604adc04011380183609010043a596
  | 6, 1, 5 => 0xd8241c04009c581202440401e0060d8240401082f981213020057a006048d4022f058018360907010021860484c022f1300181204008406200604a5402100a001812020094c3a0060483808010eaf18121302005760060484c04010d001812020085c1e0060484c0801038018120e1a80512006
  | 6, 1, 6 => 0x481010011900181204009c8160060481002c3058018360907010023060484c08014200181202008f892006048044ea20a0018129f0084028006048080227610018360907008022d6048386a0116801812130200582006048dc0401190018120e008403ac060482002100015581213020057e006
  | 6, 1, 7 => 0x4810028905801812020084192006048381a040e0018120200b212400604804201d638018120e008bc4c00604808023e6300183609010044e0f604810380c0580181208008404c0060483804010d00181213020044e006048080227628018120e208045a00604808021062001812a30089c28006
  | 6, 1, 8 => 0xd82408012102d8120e020059e0060d8241c0400b39812cd020043400604808021000331812400089c28006048080210630018120200b2c180060490004271d8018121302040380060d8241c04210ed8121e020045a006048105e3b05801812b50400420006048080210650018360909810022f6
  | 6, 1, 9 => 0xd824080800841812023589c3a00604a000801080018120200b501e00604808d4270e80183609010044e0c60480802270e8018120400b046200604810100139001812020089c00d360480802d20e8018120200840ec0060484c0801688018120400841a00060484c080123801836091b80802106
  | 6, 1, 10 => 0x481408101d8018120400a28160060002404010d0014127c01004200060481002271880181202008f944006048e0080108001812d8010044e0060d8241c04008bd812040089dae0060d8241c0400b59812d5010042000604808021018801812010803c28006048049e1d0a00181213008684c006
  | 6, 1, 11 => 0xd8240401078c9836090089c3a1460483802dc130018124001004340060d82404270e8ed8360907008023060484c0801190018121300841b60060484c08016d001812d9008403a0060d8241c01168998120e1c8045e006048043a590a0018120400854160060483804012100181202518047c006
  | 6, 1, 12 => 0x490004011f0018120200a0c1e00604ae008011793181205020044400604808022724801812df01004200060d8242604008698120e008684c0065306c12020089d812de010042000604b740401080018120e20804600060484c0401138018120502004be0060484c02101300181202008b4004c6
  | 6, 1, 13 => 0x1204009c41600604838022d0a0018120e01004bc00604838ac0108395812020089dc8006048100218058018120200b8c3a0060480420be0a001812e202004201d604838022f268018120e318045a00604808022770801812e00100420006
  | 7, 0, 0 => 0x483808011689800e1b0481002100782dc3609010044e1d003825ce01138744c0070483880010836c00e0907158201d1d955c120e020040e0f00382408e8008401600704b9c02100e93400e09070e402270e801c001b0484c08010830241c012f8304c0070484c0801080c800e1b04838080108399c0009010044e920030241c0d008404c007
  | 7, 0, 1 => 0x487808010807400e0907010022f05801c3609070042026613824260400841dc0070483802220609800e09020044e1d0a001c360907010021021b824080113875da0070d8241c7c0200420e09020084e1d1d801c12040084016007638241c040097c3aeb7048380802008c000e097500802100e801c120e01004200074b86c120e02040381d7
  | 7, 0, 2 => 0x48380801083cc00e0909958080108001c36090701002f2193825700400840564c70483880020089c00e0902005521d05801c1256008403a0b2ab8257002008403a4c7049b004010803000ef10480802100e801c120400bc03a0b00386c12400981002107048100401078c800e090215c201d1d801dde0e02004201d0038241c40008404c007
  | 7, 0, 3 => 0x4810023e0e82c00e0901004200f13001c120e1f804200c0038240801083dc16007048380801083d800e0973810021007801c120400841ea0b0038241c02008b43a0070002404950084000c0902074643b05801c120e0100420f40038241ca002004200070483804010b87400e0920010203b05801c1204008403a730038241cb5020045a007
  | 7, 0, 4 => 0x483802270e93400e09070d0040108001c120e7c804201d0038241caf1a00420007048dc26040084000e090701002107734dc120e0089d2426003824201d1d898160070483808013f87400e1b048380810060edc36091a804201d05b8241c0400840fc0070494004010800098e095c01002270e931c120e023e0022d0038241c04080ec00d37
  | 7, 0, 5 => 0x4bf004011387400ea604838080108001c00090127c021000306c120400840180b704811f6010802c00e0909810021000131c120e2b00420aa2ab8241c0400a101e0070483872010828800e0907010020706001c120e01220201d003825f413020042000704838ac0400841a6e0902004200b0034dc00090701002720030256a02008401e007
  | 7, 0, 6 => 0x4c0402100e82c00e1b0483808012f831c120e023ec025f003824080142076000070d8241c0d0200420e0907004201d7f801c1204358403a0b0038240801083f8160070d8241c04008c8e0e090701002a21e001c120e010049e1d0038241c04008c8dc00704bf404010803c00e000480802275100181204350403a0b0038241c34020044e007
  | 7, 0, 7 => 0x49b002100e85000e090700802a219001c120e02004200082386c120e008404c707049b004100e8ec00f030480802100e801c1202008403b00003800120e02070180060483808a3008f000e0909810022f0e801c120e008404c6e0038241c0200840008e70483a04010807400e0907254021013001c00090128c02270030256a1e008883a007
  | 7, 0, 8 => 0x4adc26040084000e09010042000261c1c120e28008203b0038241c05020042000704ae008010828898e095c038080117801c120e1a805081d00386c120e02004440c7048387e100e8ec00e0907010021055001c12a501004200f0038254a020093c3a0070483802100ec1c00e0907010021083001c120e0f004441d0038241c01828744c007
  | 7, 0, 9 => 0x48fc02100e82c00e09070044ea213001c130b07010022f00386c120401004200f7048393e010809800e0907004210a13001c12b80228c02102638241d09008403a007048380908008bc00e090700420a226801c120e010043a59003800120e020bc7600604838a0010805000e0907140040118001c120e0128c02320038241c5c0100420007
  | 7, 0, 10 => 0xd82408100e8ec16e090710008011b001c0009020045e0b0030241caf020045e0070483808010643800e0907010023200435c121101004200f0038241c1302040760070d8241c020089c3ae0928008021005801c12b5008883a0b0038241d0c008404c0070483808070e8ec00e09070d402270e801d4c090701002420038241c0400a1018007
  | 7, 0, 11 => 0x483804010825000e090710008011e001c120e0200421100038001240010044e006878241c040084000e090718c0210001c1c120e518044e26003a98360907010203b7048388004178ec00e000d8241c04009098120e1c8043a320038241c401c80420007048380802008bc00e090728c021026801c36090701002274938241c04008a818007
  | 7, 0, 12 => 0x480802100e8022ce0952808021006001c131502004201d003a98360902004200b704838021d1e09800e090701002274a001c1240020045e0b0038240811008403a4c70483808010ec5000e0902008023e0e801c121302004200b0038241c410089c3a0070483802108989800e09020040e1d05801c120e0200421120038241c01888404c007
  | 7, 0, 13 => 0x4838021013001d2e09070042014001c1c120400841c20b0038241c3500840860070d8241c0400840dce1b04838089500841c12028c804201d0038241c63008403a0070483804101d800e0e0907010022f0034dc120400840920b00382408010846016007048388002008c800e091a804200f05801d581b0483808010838241c04080762e007
  | 7, 0, 14 => 0x483802100ec78aae0902005080b001c1c120e2001002170038241c0400a643a007048380401082f800e090f00802100e801c120e020043b1d0038241c040097e3000704c7008010803c00e090718cd4100e801c12b8020043a32263c6c3609070100210704838680108000aae095c100080108131c131a008403a0b00382404011387428007
  | 7, 0, 15 => 0xd8241c020084144e0901004200b001c1c12b8008403a262638241ca00100420007048386a010828800e0907011081d1d801c120e00874644d0038241c40008409a0070483809200084000e0907010020755001c120e0147c021000380012020093c3a0060484c08010800102e09020057a1d05801c120e20010022d0038240801423d416007
  | 7, 1, 0 => 0xd8241c044f80420e1b04838080108429c00090701002150030241c0400840012370483802100e85000e090700802300e801c120e020046c6e0038241c01168744c0070483802170e89800e095298c02100e801c1202008403a00913800120e02005140060483880011389800e090700802d40e801c121e020044e1d0038241d210200420007
  | 7, 1, 1 => 0x483804019484000e0902004201d3d801c12040084017280038241d2702004200070483804010849800e000487802220e801812042b8042125003825f43f0089c3a0070d8241c040089d44e1b0483804a300841c12040089c16003838254a02008417c0070494026040084000e09070d5460108001c120e0200421240038241c340200464007
  | 7, 1, 2 => 0x481002104902c00e09070b802100e801c1204008425c0b0038241d2d02004200070481002101582c00e091a804200c05801c0009010043a5900306c120e0228c022770483808019607400e0901004201d05801c120e20010024f0038241c34008404c007048380801084ac00e0907010032a17801c120d02810021000380012050200420006
  | 7, 1, 3 => 0x4838024f0e89800e09020044e1d05801c1331010044e1d0038242604008683a0070d8241c040084226e1b04838080108109c12b809810021000386c120e1c804201d70d8241c0400c4420e0902004202f05801c133007010022f0038241c41518042000704a9402100e85000e0907004201d97801c126c07010022f003a98120e0100420007
  | 7, 1, 4 => 0x48380801084d000e09020fc02270e801c120400841ae0b00382426048400420007048380801998c800e09020401e3b05801c120e010044e0f0038241c0400840013270483808012f8bc00e1b0483808010e8f1c120e5a8d0021000380012130204076006530241c040089c00e000d824040113875812400100420270038241c040097d24007
  | 7, 1, 5 => 0x4838203b1330800e1b04838800200841c120400841cc0b0038241c3500874640070480802277707400e0901004201d004d5c120e200d402100038241c040810c760070483880040096400e0907008021055001c120e00a886426003824a004010044e0070d8241c0400841d2e090f010021051001c120e09810022f0038241c04008bc00557
  | 7, 1, 6 => 0xd8241c040085c3ae0902008021024801c360907100080113b8241c010e9644c00704838080113aa800e0902040381d05801c120e518046426003824ac020089c3a0070487808a30084000e090701003370e801c124009810203b0038241c049b004200070484c08020084000e0907010021000205c360907008021d1938255e130200420007
  | 7, 1, 7 => 0x483a7604008bc00e1b0483802100e935c123508074760b00382408019d074160070483a72040084000e09070d0080139001c120e2801002100038241c410087464007000241c040086000c0907009460116801c120108099840b0038241c4020804200070483880043204000e090701002109c001c360907010022d0eb8241c0200840ea007
  | 7, 1, 8 => 0x483808010831400e099f838080116801c120e020045e260038241d3e020042000704a0826040084000e090981002100034dc00090701002710030241c4034004200070481002f21902c00e0907010033d002c1c120e02005283200386c120e0089c3a267000240401082f800c090700802830e801c12040089c3b3c0038241c370100420007
  | 7, 1, 9 => 0xd8241c0400d0420e0907011d00108001c121101004201d263800120e010045a00604838ac0108154e0e0902040183b05801c128f02004201d003824040113874004c70483802104a09800e0907008022706001c120e0084280260038241c020084000b0704be804011387400e09070dc080113801c120200841961d00386c120e1a01002107
  | 7, 1, 10 => 0xd8241c04008b400e090f100080108001c120e010045e1d0038241c042f83076007000241c04008c000c09070100210a2001c120e2001002710038241c040089c00b07048381a04080ec00e092b15c02100e955c120e5a810022f00386c120e020049e1d704810040113800e0e09a181002100e801c120e020043b420038241c040400420007
  | 7, 1, 11 => 0x487802100e89800e090718c02270e801c36090701002a219382408011902c007070483808017807400e0907518080108001c36090100420270eb86c13450701002107049b0a0020084000e09008403a1426801c120e080ec4c003838241c63008405600704810ae0108000e0e0907008025f0ea35c120e2000464260038243c040087464007
  | 7, 1, 12 => 0xd8241c045180464e1b04838021051099c12010809816003838241d48008883a007048380801083dc00e09070e4021007801c120e8f80420260038241c04009f8640070487804011387400e09070e4024f0e801c129302004201d0038241c04008768e8d704810025f0602c00e090700420be13001c120e5b80802100038241a040084016007
  | 7, 1, 13 => 0x48100410078ec00e09072d4081c0e801c12500980802100038254a0e020045e00704cc026040084000e1b048386a0108075c120e020041e3c0038241cb7020044e0070d8241c0400874b2e0004808022707801812042b804201d003824d8130200420007048381a040097c00e0907158d6100e955c360901004200f003825ce010803c4c007
  | 7, 1, 14 => 0x530241c04008c800e09070044e1d0a001c120e008424c2600382426040097c200070483804010852400e090215cd6100e801c12020084144002638241c0213874760070d8241ca3008404ce0901005081d05801c120e0200420005cb82408010803c28007000242604008bc00c0902004440c05801c120ea4004c01d00382408010803dda007
  | 7, 1, 15 => 0x484c08010808800e09010044e1d05801c124009810022f0038241c0400841fc00704ae008010803c98e1b04838080108251d4c0907004202600392c120e02004200070483808010852800e090128c021000131c12130200420002ab8256e3802004200070d8241c41008403ae0907008020f19001c120e0681002220038241c040084000d37
  | 7, 2, 0 => 0x48387e0108000e0e090701002aa19001c1204008403a310038241d4c008403a007048380801a587400e0907004200f26801c120e3180420a20038241c0400c1864007048d402100ebb400e090704c08010d001c126c010047c1d00380012370100420006049b0040108000e0e090740402100e801c12040089d240b00380012020084000456
  | 7, 2, 1 => 0x483802105509800e0902004201da8801c120e02004183c0038241c6351804200070483808010854000e099d84c080108001c120e020069e1d00380012020089c180060d8241c04080ece0e0907010203b37001c120ea7004201d0038241c3900840180070d8241c400200464e0907008021016801c120e0089c1e260038241c010809a9a007
  | 7, 2, 2 => 0x48380410510ec00e1b04838091f00841c120e020040e00383bc4360901004201d70483808010855000e00048101001080018121302004202600382408014210c160070d8241c04008417ce1b04838021d19099c120e2b0040e1d2ab86c120e20004202670483808100ed4c00e1b04878080108075c121e02004210a0038241c0108076a4007
  | 7, 2, 3 => 0x481002845102c00e00048380801178018120e02004215500382404010e8c8004c70490004010800098e0907008020c19001c360902004200b3838241c370200464007048387e010807400e0901004204305801c120e0084144140038241c4002005060070484c0801080011ae0902004206e05801c12044a804200b0038241c020084184007
  | 7, 2, 4 => 0x483808011900160e0907005061d13001c120e1b804202600382408011390c1600704ae008010803098e090728c02100a001c12fa2001002270038256a1302004200070483808010ed6000e09070080210ab801c120e2b00420e12ab86c120e02004215670483946011689800e09a401002270e801c1250010044e1d0038241c0d020045e007
  | 7, 2, 5 => 0x483802100613400e090215c021070801c120e0981002100038242604008405e0070483808010387400e0907010021dae001c120451805080b0038241d5b31804200070483808010ed6800e0907008021062801c120e0100420f200386c120e02004212670483809590084000e0907140080113801c120e1c80420be00382404010828816007
  | 7, 2, 6 => 0x483880040097d1ae0907100c60108001c120e1728c0210003a98360907010021070481002275102c00e090128c021005801c120e0089c18260038241c010809800b070484c08011387400e09968d4021005801c120eae804201d0038254a500100420007048113e010802c00e0902004210a05801c12fa0089c3a260038241c040084174007
  | 7, 2, 7 => 0x4a9426040084000e0907012c00108001c120e008bc3a26003800120113874280060481146011382c00e09070103a3c1d801c00090109c3a3b0030241c040097e14007000241c02008c000c1b0483804010803dc0009070045a26003024040108076be007048380801af03000e09070d4021007801c120e318043a3200382570020089c3a007
  | 7, 2, 8 => 0x483804015487400e090701002c849001c120400842260b00382472010807416007048380801b187400e090701002847a801c120e020050800383bc4136202004201d70484c0801080c400e0902006221005801c360907010022707b826c20e020045a007048396e04008c800e090142002270e801c0009010041e320030241c012f8744c8d7
  | 7, 2, 9 => 0xb30241c56008403ae0902008022749001c120e010047c1d0038241c010e8c828007048396e010809800e090710002100a001c120400874780b00386c120e0200420aa704838041d190ec00e095780802270e801c120e0200420ca0038241c04008757e007048388002080ec00e0907010021db2801c120e00d783b640038241c040084192007
  | 7, 2, 10 => 0x4810021005801d2e09b581002100e801c120e02005960c003824800400840f600704838080108002d4e090710008271d801c120e025a4201d003825700408074764c70490008014202c00e0907010021072001c120200da0201d0038241d67020045e0070495c04010807400e090715802270e955c000909810021a0030255e57008403a007
  | 7, 2, 11 => 0x48384e1d1d89800e0900a103a2605801c120e01004200069b86c120e0228c022d70d8241c04008408ae09528080210001c1d4c1b0483808012138241c100e8ec9a00704810ae011387400e0936008021024801c120200874640b0038241d6d02004200070490004010802c00e090701002840e801c1202008401e140038241c04b60403a007
  | 7, 2, 12 => 0x487808010803c00e0907008d4100e801c1240020044e0b0038241c0400c18780070d82404010807498e09075b802100e801c1238578100210003824801302004340070d8241c020084018e0907009f60108001c120e020045e6e0038241c350084018007048380210a489800e095881002100e801c36090701002830eb86c120e1b81002107
  | 7, 2, 13 => 0x48380210135bc00e0998838080116801c120443804201d00386c120e020044e0c70d8241c040084160e09008403a4d05801c36097d01002270eb8241c02358403a0070484c08a30084000e09020092a0108001c120e020044e0069b824080116874160078786c120e0200420e09070d008101d801c12040085c3a0b0038241c01078c84c007
  | 7, 2, 14 => 0x48380401080c000e000484c0801080018120e2b00420a22ab8247004008403a0070483802101689800e0907010021018801c36090718c02100eb86c120e020045e1d70483ae6010807400e09070100210b9001c123402004200b0038241c01085c44c0070483808010835c00e000d8241c04008b58120e02006e01000382402270e89816007
  | 7, 2, 15 => 0x4838aca300840aae0902004217705801c120e28010023200386c120e5b810021070006c1202008401ec09070100210bb001c120eba81002100038240801218c81600704810040113a8800e09020049e1d05801c12010809c3a140038241cd8020044e00704838080108002e8e09020093e0108001c120e020045aee0038241c0d2b00420007
  | 7, 3, 0 => 0x241c02008bc00c09010044e1d00151c120e1a8403a3b0038240210218981600704ae00801081308ae0907010033a0e801c120e008883b790038241c01085e04c0070481004a30089c00e093600802270e801c120e0828876260038246a010802c00707000241c040086800c09071f0080108001c12042b80420a20038241c56020045a007
  | 7, 3, 1 => 0x48380210ab89800e0947900080108001c120e28008022700382426040084034007048387e011387400e090215d460108001c360907004201d0a3825700400a0c3a4c704838a0010809800e0902005443205801c120e0083064260038241c40020054800704d2004011387400e0909810021d19001c121e02004200c00386c120e010403a3b7
  | 7, 3, 2 => 0x483802107909800e09020043a5905801c120e098080210003824ac02008401e0070002404011f07400c1b04838080108525c120e010040e1d00382408a3008c8160070480420a21302c00e090710008010d001c1213008403a2600386c120e0209c3a3b70d8241c04008bc00e1b0481002840e82dc120e020403b7a00382404012f89c3a007
  | 7, 3, 3 => 0x483804010812400e090700802108c001c12a3008404c0b003824ae0108074005570483808104a0ec00e09072d402240e801d4c1b0483804010838241c40010045e0070483808011680098e09be00802100e801c360907010020f193824040113874005570483882100e8ec00e1b0480802100e82dc137b02004201d003825f40e020045a007
  | 7, 3, 4 => 0x4838805600840aae090749c720108001d4c1b04838080113b826ce13020042000704ae0c6010807498e09070100210c0001c120ebf81002100038241c0200841c200704839bc040084000e1b04838021007899c0c0e0217c201d0038241cdd02004200070d82408011387416f7e04838080108001c120e0981002270038241c0400df418007
  | 7, 3, 5 => 0xd8241c04008405ae0907380080108001c1202008401e0026382404010807704007048388004008f800e0907010038108001c120400841280b0038248004010044e00704be804010803c00e090700802bd0e801c12340202002100038241c40020c87600704a4c80040084000e0907158021d19155c1241008403a0b0038241c400200552007
  | 7, 3, 6 => 0x480802270e89800e09070100210c2801c120ead8100210003824260400840dc007048383a321d89800e09072dc080116801c120e020042184003825ce040089c3a007048380801c187400e0907100203b13001c121e020403a3b0038240401080749a00704810ae010e8c800e0907005521d13001c12400215c0210003824d8020084144007
  | 7, 3, 7 => 0xd8241c040084184e1b048380810510edc1204080ec1600383824ae01080744c007048100210c382c00e090759c08010834dc120e010044e00383824d80251804200070480b0c010807400e0920010023205801c120e90810022d0038241c011f0744c0070483804010839000e09070fc021051001c12cd0981002100038241c042d0403a007
  | 7, 3, 8 => 0x483802100ee2b12e090200420be05801c120e31804200f003824021d19098160070491026040084000e1b0483a720400841c1240008404c0b00386c120e28010021070483880043504000e1b048380801060c9c120e1fa8c0210003800120400840620060d82408010810c16e0907013100108001c120e01005081d0038241c04008c800d37
  | 7, 3, 9 => 0xd8241c01080304ce09073ec021013001c121e02004be1d00386c121302004201d7c683808010807400e0907008021017801c120ec6004201d00386c120e02004215770481004012787400e0907010020751001c12048f804200b0038241c40021ac2000704838021013001a6e0907010038b0e801c120e01004202b0038256a020089c3a007
  | 7, 3, 10 => 0xd82408a30084016e0901004201d00649d4c0907010203b003800120e020048400604838d6100e89800e0907010022d05801c120e0228c020700382480040084062007c88241d90008403ae0907010021016001c12130263c021000386c120e0200420f270483b1c010807400e09071a8201d13001c12fd010044e1d00386c120400841440b7
  | 7, 3, 11 => 0x2426020084000c0902005080f05801c12a5010044e1d003824d80200874640070483804010839800e0936100040108001c120e0219802100038001250010044e0060483802100785000e090f01002220e801c1204008424c0b003800123f0089c3a006048380410078ec00e0949810021037001c1202008407c1d003824040108030004c7
  | 7, 3, 12 => 0x483808010865000e09070fc021d19001c120e01040381d0038241c0108134d200704838803f0084000e0901004200f05801c120e0200508430038241c380200420007048386e040086000eac04838080108001c120e00e4c3a260038481c04008403a00704838a4040084000ea604810021005801c123501004201d003824080200874b2007
  | 7, 3, 13 => 0xd82408020089c3ae0931804201d00131c3609070103a321db8241c6300840180070483804010810c00e1b048388004080edc120e02004206e0038001213020044e00604838a002008c800e090701020aa1d801c120eca804201d003800120200840920060d82426040084000e1b04838080154875c120e5a90002220038241c0400bc878007
  | 7, 3, 14 => 0x483880040081c00e1b04838201d1d899c0009070045e260030241c040089c8600704838021026b0800e090700802f219001c12042b804941d00382422020089c3a0070d8240857008403ae0907010028451001c12400980802100038241c56008403b9770481002270782c00e1b0483808011f075c1204008403b96003c6c120e0200420007
  | 7, 3, 15 => 0x483b34040084000e1b0483808010834dd4c1b0483808011938241c3702040760070483808a300a1000e0907664080108001c12400981002270038241c0400e605a0070d82408010e8c816e1b0490008010802dc120e0981002320038246a0142074160070483888040084000e090200420aa05801c120e0089c4cc20038241c0400ab83a007
  | 7, 4, 0 => 0x2586c120e0200420e0907010023c001c1c3609008403a2605b86c120e021a8201d700024040113800e0c09ce01002100e801c360907011f60108382402100e850004c70483826010809800e0907004200c0a001c120e020040f9b0038241c01038744c0070483a5a350084000e09010403a3b00131c120e1c80420003838241c020803076007
  | 7, 4, 1 => 0x4838080108001cae091b810021005801c120e0084092260038241c01084604c00704838a43f0084000e0907006bc0c13001c360907010d6100eb8254a0200841440070483808101d80160e090228c022d05801c12b807010022d0038246a0113874160070483808010867400ea60d8241c0108099c120400a10180b0038241c40008bc4c007
  | 7, 4, 2 => 0x4838040119000e0e090701002360e801c131c020044e1d0038241c11008403a54704838800400afc00e0907010021000435c120e5b8100271003c0c12b802004201d70483802107089800e090200802105f001c120200840180b003800120e02004bc0060483802100ee7c00f9e04838080108001c120e2001002bd00382408014187416007
  | 7, 4, 3 => 0x48380802008b400e095c008021007801c12380228c02100038001204008b4160060494004010809c00e095c0100210261c1c120e2b0042e1d2ab8274002008403a0070483808010e8f000e09020044e0c05801c36090701002530eb82408010802c00b070483802bd0e89800e0907008025f06001c120e318403a3b0038241c0d0100420007
  | 7, 4, 4 => 0xd8241c04009083ae0907100040108001c12040097c3a0b46b824c601080741600704810ae010b87400e0907008022206001c120e0200419470038241c01081340070704810022f0e82c00e0004804200f0a0018120e08804201d2ab80012020803c760060d824d802008403ae0907100080142001c120e0681002270038241c022d0403a007
  | 7, 4, 5 => 0x483804013003000e09070403a3b0a001c36090714004010838241c01420744c0070484c08010809c00e00048381a011100183609072d402220eb826620e020045e0070483808010868800e092000802270e801c120e02684201d00386c120e1f804201d70490162040084000e0901420021007801c120e0089c4c003838246a010810c16007
  | 7, 4, 6 => 0x483802100e93400e0952900040108001c120e008405e260038240801080774a00704838ac010803caae0907004201dd2001c00090701002230030257004350403a4c7048d402105102c00e0907004202b13001c120442074760b0038256e040084016007d18241c0400aac3ae00048e0080108001812af01004200f003800360907010022f6
  | 7, 4, 7 => 0x483808010869c00e091aa8c021005801c120e1f80421130038241c04d30042000704838080117bb800e09008403a1405801c1204010044e0f0038241c0400890180070d8241c130200420e0907140820108001c120e0217c380c0038241c020089d240070d8241c040081c3ae0901004200026115c120208074760b0038254a020087464007
  | 7, 4, 8 => 0xd8241c040090800e09070401e3b13001c120ed4810021000386c120e0200420497000242604008c800c090209c3a3b05801c36090701002108c38241c56020045e00704bf004010807400e091c100080108001c12042b804200f0038241c65020042000704ae00801080762ce0902004201dd4131c360907100080117b82404016409c3a007
  | 7, 4, 9 => 0x48380801085dc00e09070092a0108001c120e008c84cc200386c120e020057a1d7048380801218c800e000484c0210130018120e00841cc260038481c02008403a00704cb408010802c00e09020041e3205801c120e20010201c00386c120e0200420e1704ea804010807400e00048380801238018120e33008021000382408010852416007
  | 7, 4, 10 => 0x483802102189800e09a2838080108001c12fa07010022f0038246e040100420007048380801080011ce0907100080123801c120400840160099386c120e0100420707049002604008c800e09070d40210001c1c120e080703a260038241c0108074de0070481002841387400e090718c02830e801c12010803c4c0b0038241c0200840dc007
  | 7, 4, 11 => 0x49006a010802c00e0902040863b05801c120e0200421330038241c0200ab83a0070483882015487400e1b048380801139c1c120e2b004200c2ab8248013008404c0070484c0801d604000e0902004202d05801c120e020044e6e0038241c0400b2018007049b01c04008b400e0907004201dd5801c120e020045e002638241c4002005a2007
  | 7, 4, 12 => 0xd8241c040084124e1b04838080155831c360907010021015b8241c020089d4400704810ae010803000e09070093e0108001c120e01004210a0038241c040097c5a00704838a004008c000e0907170080108001c1204010044e0c0038241c5002040760070483802100a1d400e1b04838080142075c123500874640b0038241c01790c84c007
  | 7, 4, 13 => 0x48380801086b800e0907009460113801c134801004200f003824a004008401600704810020c1902c00e0901004200f00151c121e0200421ad0038241c0400e00640070d8241c04008405ee0936008021007801c36090701002103b38241c04008b4005570481002106102c00e0902041443b05801c120e08030762600382426040807476007
  | 7, 4, 14 => 0x483804010844c00e090700802103c001c1204008403bb291386c120e020401e3b704804200c1302c00e1b04a94040108075c12020097c200f0038241c0200c4420007048380801086c400e09072bc080138801c120e06810023200382408010855c16007048380801086c000e0901004201dd7801c120e1f804200f0038241cb7020045e007
  | 7, 4, 15 => 0x907008021d1e001c1202008401e002ab8266213020042000704838023213000e0e090f0100210001c1c3609075cc02100eb8240801083c816007
  | 8, 0, 0 => 0x2408010802c00707048395e040084000708000241c048f8042000704838040108074004c8000241c010e8c84c0070483809080084000708000241c40008404c007000243c04008403a00704be81c02008403a008000241c04080ec0070704838a004008403a008000241c400200464007048380801080767800804ae01c04008400070804838ac040089c3a0080481002102187416008
  | 8, 0, 1 => 0x4ed01c04008403a0080483803ac080744c00804a957004008403a008d18241c04008403a00804838080108077500080006c120e0228c0210704838800400eb02000804cc41c0451804200080483b6604008403a00804ae01c04350403a00804838080113874004c8048380802008400070804be81c040089c3a0080483808010832c3a00804811460108074160080006c120e0200420a27
  | 8, 0, 2 => 0x4a940802008403a0080483809b6008403a00804838080108077640080483808012f842ae0080490008010807416008000241c040089c1e0070d8241c04008401e00804838ac0451804200080483808010807400eb8000241c02008401e007048380801080776a0080483808a300841dc0080d8241c04008404e1d800298120e0200420007048388004080747600804838ac040084144008
  | 8, 0, 3 => 0x48380990008403a00804be81c045180420008048380401080741600804838ac010807400558048380801080776e0080006c120e020043a3270006c120e2001002107048388004008406400804838080108288004c8000241c04008415400704cc41c040087464008048380801420741600804cc41c40020042000804be81c0400841440080483808010807400d38048130c010807416008
  | 8, 0, 4 => 0x241c020084018007000241c0400a0c3a007049b01c04008f83a0080483808010807714008000241c3702004200070483808010809984008049b01c040084000708000241c04518045a007048380801770746400804838800400841dc0080483808011387416008dc0241c04008403a0080006c120e008403a2670483802100e8c84c0080483808a300840004c804cc41c01080744c008
  | 8, 0, 5 => 0x48380801dc8403a00800000120e020045a00604838080108000aa708048d40801080741600804838ac01080744c008048380801be8403a008000241c040089c18007000241c040084000b070d8241c04008401800800025f4040089c3a0070d8241c0400eb0201d80483808012f84000708048380210770744c00804838ac04008746400800024040108074004c70483880560200420008
  | 8, 0, 6 => 0x483808010e8c8004c804838800400840004c8000241c040097c3a8d704838090800af43a008000241c63008403a00704be81c0400874640080483808010810c1600804be81c400200420008000241c04008bc3a0070483a9004008403a00804838a002008403a00804cc01c04008403a00804838080108074005487886c120e02004201d804ee81c04008403a008048396e045180420008
  | 8, 0, 7 => 0x483808a300840160080483808010809800708000241c0208074760070d826620e02004201d8048131e0108074160085306c120e02004201d804ae01c040084056008048388004008bc3a0080d8241d6202004201d804ae01c02008403a0080483802100e898004c80483808010828816008000241cb70200420007048382604008403a008000001202008401e00604be81c01080744c008
  | 8, 0, 8 => 0x48395e02008403a0080483a7604008403a0080483808010807401bc8000241c04008429200704838080108075b6008000241c041387476007048396e4002004200080d8241c040807476008000240801420741600704838080108076be008048380508008403a00804838098f0097c3a008048380801080777600804ae01c040089c3a0080d8241c04008403a328000241c010807428007
  | 8, 0, 9 => 0x48380801b40403a008048380857008403a0080483808010e8c8780085306c120e0200420008000241c010803c4c0070483808020089c3a0080002408011387416007048395e040089c3a0080d8241c5602004201d804838080108074018980d824080108074160080d8241c0400841dc1d80483809080089c3a008000241c040083c64007048396a0400840007080002404010807416007
  | 8, 0, 10 => 0x241c0408288760070483802100e89816008c88241c04008403a0080d8241c04008403a4c8048380801038740055804ae01c0400841440080d825f40e02004201d804ef81c04008403a00804839fa04008403a0080483808f8008403a00804a941c040084000708049b01c0400840920080483808010e8c8160080483808010807401bd80483880040084016008000241c04008405a007
  | 8, 0, 11 => 0x2408a3008401600704838035e080744c00804838ac040085c3a0080481002840807416008000241c0400841e400704838080200841440080002408010828816007000241c01080304c007048395e040084144008000242604008403a00704be81c0400842260080483809080084144008000241c50020042000704ae01c045180420008000241c0400830640070002408010810c16007
  | 8, 0, 12 => 0x483804010807400558000241c0400aa43a007000241c56008403a55704ae01c04008746400804ae01c40020042000804810021013874160080483804012f8403a008049b01c040089c3a008049002604008403a008048380811008403a0080006c120e02004200f70483a9002008403a00804838040108074005480483808010810c3a0080483808025180420008049b01c02008403a008
  | 8, 0, 13 => 0x483808011387400558000240857008403a00704838090800874640080d8241c04008403a0b8048388004840042000804ae01c01080744c008b30241c04008403a00804838ac04008401e008000241c04008f83a007048380401080883a008048380801080768e0080002408020089c3a007000241c040e8c8760070483808012f89c3a008000241c400204076007048380839008403a008
  | 8, 0, 14 => 0x4b9c1c04008403a00804838085f080703a0080006c120e02004200c7000241c047d8042000704cc41c41008403a008000241c040084000d370483a1001080744c008048380802008746400804838800401004200080002408010e8c816007048395e0400874640080002480040084016007048395e400200420008048380401081803a008000241c100e8ec4c0070483af804008403a008
  | 8, 0, 15 => 0x49b01c045180420008048380986008403a00804efc1c04008403a008048380801138744c0080483880040084000d380481002100e82dda008048380801080749a00804838040108074008d8049b01c0400841440080483808010803c004c80483808010807704008048380401080744c00804be81c04008401e008048380801080903a0080002402100e89816007048395e01080744c008
  | 8, 1, 0 => 0x4cc41c0408074760080d825700e02004201d8000241c3f008403a007048380801083203a0080483808a3008400055800024d802008403a0070483808a30097c20008048396a040089c3a00804839fa02008403a008048380801082880055804838ac0400840180080483b6c01080744c00804838080108076f20080481003ac08074160080483808012f84144008048396a02008403a008
  | 8, 1, 1 => 0x49b01c40020042000804cc4080108074160080d8241c0400841561d80d8241c0484004201d80483802100ee284c00804838080108030004c804a941c02008403a00804838080108074019280481004010809c3a0080006c120e020403a3b700000120e020045e0060483ace04008403a00804be81c0400840180080483808010807401c08000241c500100420007000241cb5008883a007
  | 8, 1, 2 => 0x29836090701002107000241c40020045e0070d8241c0401004201d804838080108074dc008048386a04008403a0080006c1204008403a0b70d8241caf02004201d80481002100e8c816008048380810770747600804cc01c400200420008d186c120e02004201d8000241c130200420007048380801082884c00804a941c040089c3a008049b01c040087464008000241c040081c3a007
  | 8, 1, 3 => 0x4838025f080744c008048380841008403a0080483808010e8c800558048388013020042000804838800400840005580481002100e82e000080481002107707416008048396a0400841440080483808012f874640080483880040097c200080483808a3008404c0080483809c1008403a008048382202008403a008049b01c01080744c00804838ac0408074760080483808010803c16008
  | 8, 1, 4 => 0xd8241c04c8004201d80d8241c040084000708048380210110744c0080483808100e8ec004c80483808f85180420008048386a01080741600804f081c04008403a00804be81c0408074760080483802100e898005580483804a3008403a008000241c02008400070704838d004008403a008048396a04518042000804838800400840440080495808010807416008000241c0400af43a007
  | 8, 1, 5 => 0x4e801c04008403a0080483808010807786008000241c04008405e00704838800400840008d80483808010e8c84c0080481002100e82c004c8048388004008404c008048380801080301600804be80801080741600804a941c0400841440080483a3804008403a008000241c0400a103a007dc06c120e02004201d80483a7640020042000804cfc1c04008403a008000241c040089c00707
  | 8, 1, 6 => 0x483880040089c3a008000241c0400841cc007048396a01080744c008048380908008401e008048388004008405e008048380801087103a008000241c040803c760070d824d80e02004201d8000254a02008403a007048388002008403a008048380801038403a008048396a0400874640080483802100e898008d8048396a40020042000804ae01c04008401e0080483802100e89801898
  | 8, 1, 7 => 0x24801302004200070d8241c0400840441d804838080108000984580483808100e8ec1600804a941c040087464008000241c01080998400704a941c4002004200080481002100e82c01228000241c0400840860070d8241c04008403a558048380802008401e0080483b8a04008403a0080002408010803c16007048395e04008401e0080d8241c040097c201d80000012130200420006
  | 8, 1, 8 => 0xd8241c04008403a8d80d8241c04008403a2680483809080084018008048380801080a83a008048380801080761c008000241c040803076007000246a010807416007048380801420403a00804ea81c04008403a00804ae0080108074004c804ae01c04008401800804a941c01080744c00804839f804008403a0080483808016409c3a008000241c0400bc8640070483808010807401978
  | 8, 1, 9 => 0xc886c120e02004201d8048394601080744c008000241c01080980070704838058f008403a0080483809c6008403a008000241c040097c18007000241c0d02004200070d8241cb502004201d8048396a040084214008000241c04008c8007070483880045180420008048380801080763c00804810040108074004c804838080200840180080002408010803016007048395e040084018008
  | 8, 1, 10 => 0x483880040087464008048380908008424c0080483808010803c00558000241c020089c3a0070d8241c02008403a00804b9c1c01080744c00804ae00801080741600804f1c1c04008403a008000240802008401e0070d8254a0e02004201d80483808012f8401e008048380801080775e008048380863008403a00804ae01c040807476008000241c040088818007049b01c04008401e008
  | 8, 1, 11 => 0x49b01c040084018008788241c04008403a008048100401080741600804abc0801080741600804a941c39008403a008048388001080744c00804ba81c04008403a0080d8241c040089c3a00804812100108074160080483802100e8989a008048380801080742800804838080108075da0080483808020807476008048380801e40403a008000241c040089d240070002408100e8ec16007
  | 8, 1, 12 => 0x4cfc1c0451804200080483ac404008403a008000241c02008414400704838080108030005580481002100eec8160080483808012f840180080d8241c0451804201d80006c120e02004207070483808010803c4c0080483ace4002004200080483808010e8c801c08000241c0400840dc007000241c044a8042000704f241c04008403a00804cc41c0400aa43a00804ae01c04008403a4c8
  | 8, 1, 13 => 0x483804010809c3a008818241c04008403a008000241c04518044e0070d8241c045180420008049580857008403a008000241c040089d44007000241c02518042000704839f8040089c3a00804838ac0400840007080d8241c040084144008000241c044f8042000704838800400840dc008048396a04008401e008530241c04008403a0080483b9404008403a00804ae01c0400a0c3a008
  | 8, 1, 14 => 0x49b00801080741600804838085f0807476008000241c04008747800704838080108000987080000012020089c3a00604be81c04008400070804a941c04008401e008048388004c78042000804a941c040093c3a008048380801080304c008000241c39008403a00704ae01c63008403a0080d8241c4002004201d8000241c0400c4420007048380801082a83a008049b01c040807476008
  | 8, 1, 15 => 0x4838ac04008403a558000241c40020044e007048396eaf02004200080d8241c0400874640080481002100e82c005580d8241c400200420008000257004008403a4c704810025f0807416008000241c020087464007000241c4001004200070483802100e89ac8008048396a040084018008000241c040084000e970483808100e8ec005580483b1e01080744c00804838ac04358403a008
  | 8, 2, 0 => 0x48396e04008403a008048380210e20744c008048380919008403a008048380401d60403a008000241c34020042000704ad43c04008403a0080483808100e8ec4c008048380801080740116804a941c0400840180080483804010807428008000241c01138744c0070d8241c01080744c008000241c01080749a0070481002101107416008000241c04008b43a007000241c040085c3a007
  | 8, 2, 1 => 0x4ad40801080741600804a941c04008417c0080483808012f874008d8000241c0400a886400704838080108074780080002404010809c3a0070d8241c04c7804201d8048380801080740122804be81c3f008403a0080481002100e82c008d80483808010802c00708048396a0408074760080481002100e89816008000241c040093c3a007048380801082a800558048383c04008403a008
  | 8, 2, 2 => 0x48388004008404e00804838083f008403a008000241ca3008404c00704cc41c040089c3a008049b00802008403a0080006c120e01004201d7048380401080746400804f2c1c04008403a008000241c35008403a007000241c0400874b20070483808010e8ca1c008048396a040097c3a008000241c045180464007000241c01082884c00704cc41c02008403a00804838ac0400841c2008
  | 8, 2, 3 => 0x4838080113bb83a008048380801af0403a00804838ac02008403a008048380801087303a008000241c040084128007048380210138744c008048395e56008403a008000241c41008403a00704a9408010807416008048380401083b83a00804838a0040100420008048396a04008883a0080006c120e020044e1d7
  | 9, 0, 0 => 0x483808a3008403a008000241c04008400070704a941c04008403a008048396a04008403a00804838080108074008d8048380801080744c008048380801080883a00804838080108074005580483808012f8403a008049b01c04008403a008048380802008403a0080002408010807416007048395e04008403a008048380908008403a008000241c04080747600704ae01c04008403a008
  | 9, 0, 1 => 0x48380801083b83a0080006c120e02004201d7048380801080746400804cc41c04008403a008048380801d60403a008000241c01080744c007000241c040087464007000241c4002004200070483808010809c3a008000241c045180420007000241c040084144007000241c040089c3a0070d8241c04008403a008000241c02008403a00704838098f008403a008048388004008403a008
  | 9, 0, 2 => 0x241c0400840180070483808010807416008000241c04008401e00704838080108074004c804be81c04008403a00804838ac04008403a008
  | 10, 0, 0 => 0x241c04008403a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf01ffff0f0f0f0f0cc03f0f3e6000000007fffffffff800078f30000000030300000003ffff0800003ffc000001fffe01fffe03f000000000ffffffffff0000f1e60000000000000000007fff8000000000003fc03fc03c3f003f7fffffffffe000000000000000000
  | 0, 1 => 0xf000000cccc000000e38cca007ff000007fff8000007fffff000007fff030303fffe23ffff0ff000380381818181811007018708001fffff0000ffffff000001ff800e0000786078600001c079f0000000003fffffffffc000000001e0000000000000001fffe0000
  | 0, 2 => 0xf01f81f00000f0f00003f001e000000000787878786601f879f3000000003c3000000000e03c801fffffffffffffffffe0001ffff0f000000cccc000000ffffca00000000007fffffffff800000003fffffffc0000000003fffc0001e03f03e1e1e1e1e19807e1e7cc
  | 0, 3 => 0xf000f000c00000f1e67800000078780000007ffff90003c71c73333333332ab8e332e5400000001e001e001800001e3cc00000000ffffffffffffffffff80000000606000000001f86100000000003c3c00000000fc3c800003f00018181e1e00007e187c0
  | 0, 4 => 0xf0000000f0f000000003f0f2007ff000ffffff80007f80007f03c00700703fffffffffc0e03cf98003ffc000001e1e00007e003c000000000f0c0f000c00380f3e6000fc000000078780001f800f03fffffffcfcfffffffc0000f7fe00380001818181800007e18700
  | 0, 5 => 0x1f81c0c0c0f0f08803f0c3e4000e380000007fe6007fff80fc000700703c303c303200e03cf981e3ffc019998000001c71994000f1c71cccccc000000e38cca007fffffff800078780001f800f0000700003c303c303000e03cf99fffffffe0000000001fffe1c33
  | 0, 6 => 0xf1ffe00ccccffff00ffffcbf8787fc0f9f9f9f8786e81f87bf34007ffffc0003fffffffffc07fe1e3fff980001fffe01fffe03f00fff800f0f0ff0f03303f00de187f03f078787878799fe07860cfc3fffffccccffffffc0000d7fe00380381818181811007e18708
  | 0, 7 => 0x1f80000000f0f000ffff01e0780fc000787878780001f879f000070070000000000000fc000001fc000001e1e000001f81e1800ffffffff00ff00ff0f03ff0200000ffffff8607fffff81c079ffc000000000003fc0003fffc07e01e000001ff98000001fffffc00
  | 0, 8 => 0xffe07e3f3f3f0f0f77fc0f3c1b878e38007fe67fe6007fc67ffc03c0000000000000000000000001e000001ff99fe01e1ffffffff0f1fffffccccffffffe38ccbff800e00e0787878786601f879f300071c0000003333003fffc06401e3fff999999ffff55ffff97fa
  | 0, 9 => 0xf0000000f0f0f000c003f0f3e67ff1ff1f8787878799fe07860cfff800003fffc0000000003f801ffc000000000000000000000000f000000fffffffffffffffffff8000000000000000001f8000003c71c00333333330038e332e401e000001fffe000001fffffc00
  | 0, 10 => 0xffe000000000000000ffff00007fffffff80007fff807fff80fc0007ff80000000000000000000000000000000000000000000000f0000000f0f0f0f0cc03f0f3e6078ff8e666667e7e557fffe5fa83c0000003030000003f03c20001e38e3999999999955ffff972a
  | 0, 11 => 0xfffffffff0f0f0f0cc03f0f3e67ff1ff1f879f879f9bfe3f860cc3c71c00000033330038e300640003803818181818111ffff8708f0000000f000f000c00000f1e6000000007f807f80787e007effc3ffffffc3c3ffffffff03c37fe003fffff8181fffffe07e187ff
  | 0, 12 => 0x1c71ccf0c0ffccfa0380f3ff878e38e600000000007fff800003c7e07033333c3c223ffff2f90000000019801fe0141f80193fa001ffe000000000000ffff0000000fc0e0606060604401f861c203f81fffc3c3c3c3ffff03c307e00000000000000000007e00000
  | 0, 13 => 0xffe07fffffff0f0fff0000fe1ff8700019999980002a80001a017ff8000000003fffffc000007fffffffc01fffffffe01fffffff0000000000000ff0000fc0001f8000000007f800000007e007e0003c000003333000000000032801e03fffe00001fffe01fffe03f0
  | 0, 14 => 0x1fffccc0c0ffffaa03f0c3fd07800000666666665571c665ca83c71c73333333332a800032e541e0000000000000001fffe00000fffffff0f0fffffff00000dff800fc0e0000078780001f800f00007e0703c303c3c3200fc3cf981e38e398000000000000000000
  | 0, 15 => 0xf0000000f0f000000003f0f20007f0000067e78000007fc7e7000000000033000000003f00320001e000001fffe000001fffffc00001fffcc0000ffffaa000001fd7ff000ff80007fff807fff80fc3c3fffffc00cffffffc000007fe1e38e3980000000001c7180000
  | 1, 0 => 0xf00000000000000000ffff00007ff000001f9f8000007e079e0003c000003fc00000003fffff001e03fffffe1e1fffffe07e1e7fff01f81f0f0f000000003f0f2007fffffffe6660000007fffe50003c00000000000000000000000000000001e180000001ffffe400
  | 1, 1 => 0xff000000fcfc000000fffffa00078e38e60000000000000000003c07e07c0000000000000000000003f0381e1e1e1e19807e1e7cc00000000ffc0000000fffffe00000e00e07800780060000078f30007e07c30303c3c3300fc30f98000000000000000001f8000000
  | 1, 2 => 0xf000000cc00cc00a0e000c995000e00e0786078606401f879f303c000003ff30000003fe33f801e1c00000666600000038e66800ffe00033ffff000055fffffe0280000000606000000001c061003ff8000003cfc000003f1fc30001e38e001ff99ff99e1ff19ffff
  | 1, 3 => 0xf000000ffccff00f0ff8cffff800fffe0606078784401f861f203c000003fc03fc03c3f003f7ffe03f03e1818000000007e18400ffe3fe3f3f3f3f3f77fc0f3c7bf8003f07f87807879981f8790cfc07ff803c3c00000000fc3c801e03f0001e1e1e1e18007e1e7cc
  | 1, 4 => 0xf000000cccccc00a0ffffcb95078e38e67ffffffffffffffffffff800003fffffc03c3ffffffffe03f03e18181e1e11007e187c80f1c71ccffccffccfaff8cfffff871c71999999999aa8e399a3543c71c00333333332838e332e541e38e399ff99ff99f5ffffffff
  | 1, 5 => 0x1ffe00ff00fffff0fffffdfff80fc0f8787878786601f879f300000000000000000000fc0000000380381ffffffffffffffffff00000000f0f0f0f0cc03f0f3e6078fffe6666666665571c665cabc0700703c3c30302200fc3ce10003800000001e18001fffe03c0
  | 1, 6 => 0xf1fffccffccfffffaffffffff800e00e0606078604401f861f23c07fffc3c3c3ffff33ffffcff8003fff800001fffe01fffe03f0001c01c0f0f0f0f0cc03f0f3e600000000786000000001f879003ff8000033330000003ffff2801e1c71c66000000000000000000
  | 1, 7 => 0xf007e0c0c0c0f0f22fc0f081907800000666666005071c665cabc07e07c3c003c003000003c799e03f03e01e1e1e1e67f81e183300000000f0c0f000c003f0f3e67ff0001f9f9f80003b80001e01c3c7ff800000000000000000001fffffffffffe000001fffffc00
  | 1, 8 => 0xfffffe00ffffffff000000fff8000e0000606060600001c061c03c38e38cccccccccd540000d1aa1e38e0019998000001c7199400001f81f0f0c0f0f0cc0380f3e6078000e6666600005500006502bc3ffffffcfcffffffc0fc3dffe003ffc01fffe0001fe0001fc0f
  | 1, 9 => 0x1fffc0f0c0f0c0c80380f3e6000e00e0787860604401f879c23fc7e07c3f3f3c3c333ffffef981e000000000000000000000000ffe00000f0f000000003f0f200787000ff999980007f80001a03c3c00000333300000038e332801ffffffffe1e000000007e1e400
  | 1, 10 => 0x1fffffc0c0ffffff0380c3ff800e00e0606078784401f861f203c71c0033333333003ffff2e41e03f03e0000000000007e000000f1fffcc000000000000000000780fc000787800000001f879003c07e0703c3c3c3c2200fc3cf91e1fffffffffffffffe0001ffff
  | 1, 11 => 0xf1ffe00ccccffffa0ffffcbfd0780000066667f80507fffe5fe83c7ff803ff33ffffc3fffffffe00000381e181e001900001e7cc001ffe000000cccc00e38c01907fffffff9f9ffffffffe079effc000007fc00000003fffffc001e003ffc018181fffe01ffff87f0
  | 1, 12 => 0xffe001ffffff0000fffffffe07f871c7198019801982803980000007fff000000000000000000001e38e3999999999955c719972af01f80000000f0f00003f001e0000fffffffff8000007fffff0003c71c73000033330038e3006401e3ffc01ff99fffe01fffffff0
  | 1, 13 => 0xffffffffff000001ffffffffffe66666665571c665ca8007ff8000003fffc00000007e000380380000000000000000000f01ffff00000000000000000007fffc0007ffff878007ffffff003c71c7300000000000000000001e3fffffff99ffffffff19ffff
  | 1, 14 => 0xf1fffff0000ffffff000001ff878fffe6606078784401f861f200071c73303033332a80e030e54003803818181818111c71987080f1fffccccccccccaae38ccb9507fe3fe7e7e7e7e7ddffc7e7cefff800003ffffffffffffffffffe03fffe1e1e1ffff9807e1e7fc
  | 1, 15 => 0xffe001ffffffffffff0000ffff878fffe666667fffd571c665fe800000003fc03fc03c3fffff7ffe03ffc01e1e1fffe01ffffe7f0001c01c0ffc0ffc0f8ff80ffffffffc0f87ffff878667ffffff30007e00000000000003fffc0001ffffffffff99ff99f5ff19ffff
  | 2, 0 => 0xffffffffffff00ffff0000fe0787fe38e667e7e666557fc7e7cabc00007c3c3c00003300fc3c819e1c71c66000000000000000000001fffffffffffffffffffffff800fffff80007fff87ffff80fc0007ffffc0003fffc03fffc07e0003f03e00001e1e198000003cc
  | 2, 1 => 0xf1fffccffffffffffffffffff80003f0000000787807e07800c03ff1ff3c0000000000000000001e000399ff99fe01f5f801ffffffff81c0fffff0f088ffffffe4000e38e0606066664471c661ca0007ff8000003c3c003fffc0781fffffffffe01fe01e1f801fbff
  | 2, 2 => 0xffffffff00ff00000003ff02007ff000000000000000000000003ff800003fc00000003fffff0001fc000001e1e1e0061f81e18330f1c01c0ccccc0c088e38ccb847870001980198000028000000003c7fc7333333f3f2ab8ff32fd5e1c70060666660608838e668c4
  | 2, 3 => 0xf1c71ccff00ff00f0fc00fdff800000007fff80007f80007f03c3f81f83c3c003c00c3f000306600000001fe00000001fffff8000f1c71ccffffffffffffffffff800ffff800007fffe67fff80ff3ff800003fc03fc03c3f003f7fe003803819981998151c701972a
  | 2, 4 => 0xf1c71ccccccffccaaffffcbfd078e38e66600660050700064ca83c00000000000000038e300001e1c71c66000066660038e600d0f0e00000000000000000000000000fffff8000000000000000000007fff03c303ffff23ffffcff81e3fff99ff99ff99f5ff19ffff
  | 2, 5 => 0xffe00000ffff0000f00000fe07800fc0f8606078786601c061f303c7fffff3333ffffffffff2fffe03f03e1e1e1fffffe07e1e7fff0e0003333333333551c73346affffffffe06078784401f861f203c71c73333333332ab8ff32e541e38e39800019999540000032a
  | 2, 6 => 0xf01ffffff0f0f0ffcf03f0f3e6787000007f99ff80787e39fefffc00000000000000000000000001e38e399ffff9999ffc719ff2f0ffc7fcfccccccccaae38ccb95078fffff8000000000000000003fff1c733ffff3332abfffffe55ffffff99ffffffff55fffffffa
  | 2, 7 => 0xfffc71ccffffffccfaffffffff800fffe07fe07ffffc7ffffffffc3fe3fcfc3c3c3c3300fc3cf980000fc1e00001e1e6600000033ff1ffffcfcfcffffeefffffbff780ffffff87878786601f879f303c71c7333333fffeabffff2ff4003fff81818181811007018708
  | 2, 8 => 0xf0f0f0f33fc0f0c19f87fff1980007fff807fff80fc03c71c733ffff3332abfffffe541e3fffff999999ff5fc719972af0000000fff0000000fffffe0007f03f0007878787807e07860c03c71c733f3f3f3f3bb8ff3efdc1e0003999998000155c719940a
  | 2, 9 => 0xf01f81fff0f0f0f0ff03f0f3e7800fff0000006666007fff80c803c71c73333300002a800032814003ffc660001fffeabfffe03f5f01f81f0fffff0f0ff03f0ffe7f871c7199818181822003818313c00e00c0c0c0c0c11001c0c189e03f03e1e1e1e1e199ffffe7cc
  | 2, 10 => 0xf1c71ccc0c0c0c0880380c384000e00e0666666665571c665cabc380000000cc00000001cc00001e38e3ff99999999ffc719972fffffffff000000ff0003ff00007ff000e67fff80005500007f028007ffffc0003fffc00000007e01e38e3999999ffffffc71997ff
  | 2, 11 => 0x1fffff000000ff0f000000007fffc0fffffff8787f81f87ff3c007fc0000003f3f003fffc07c01fc0fc1e00001e1e01f81e00300f1fffccccccccccaaffffcb9507f0380607878606117e078608bc38e38cffc03fc03c3f003f7fe1fc0fc1e1e1e000001f81e1800
  | 2, 12 => 0xffffffffccccffffaaffffcbfd7ff000ffffffffffffffffffffc3f80003c3c3c3c3ccff03c3067e00003e1e1e00001980001e40cf01ffff0f0f0f0f0cc03f0f3e6000000007fff8000007fffff003fff00703ffffc30323ffffff981e3fff999999ff9955ff1997fa
  | 2, 13 => 0xf0001ccffcc0000fa0000fe07800fc00000007ff8007fff80fc03c71c733ff333332abfffffe5400000001fe1ffe1fe7f81ffbffffe00000ffff0000fffffffe07878fffe6000000000000000000000000003fffffc03fff003ffffffc00001fe00000001f801f800
  | 2, 14 => 0xf1fffffccccccccaae38ccb9578700000199980000000001a003c07ff8c0c0c3fffd13fffcc7e9e1c00066000000000000000000000000000000ffff00ffff01f878700019ffff80007f80007f03c3c70073333330302a80e032e141e3fff999999f9f955c7f997ea
  | 2, 15 => 0xf1fffccff00fffff0fffffdfff8700019ffffffffffffffffffffffe07c3c3c3c3c3300fc3cf99fffffc000001fffe01fffe03f0ffe0000fffff000033fffffe01ffffffff807800780601f8010003f80003c3c3c0000cc000030061e0003999999980155c001972a
  | 3, 0 => 0xf1ff1fcccccfcfceee38ccbf7000fffffff807ffffffe007efffc00e38c0c0c0cccd1071ccc1a9e1c71c6666006600a0380068d5f01f8ff3f0f0f3f3dd03f0f3ee800000ff800000007f80000003c3c7fff333003fc0283f00327f41e38ff9999999f9f55ff1f973a
  | 3, 1 => 0xf01f81f0fff0fff0fcfff0ffff800fff0000007fffffffff80ffc00000003fffffffffc0003f81e003ffc000001fe0001fffe03f0f01f81f0f0fff0ffcf03fff3e67fffffffffff80007f80007f03fff8007fc0000000000000000001e3fff99fe01fe01e1f801fbff
  | 3, 2 => 0x1ffe00000000000000000000000ffff800007fffe6000000ff0007ff83c0003fffccffffc07e61e38e3999f9f9f9f77ff1f9f3bf00001f0f0f0f000cc0000f3e67fffff000000000000000000000007ff803fffffffffffffffffe000000000001fffe01fffe03f0
  | 3, 3 => 0xffe001ffffff0000000000fe00078fffffffffffffffffffffffc3ff1c73f3f3f3332ef8e333e57ffc00001e1e0000001ffffe400001c71c0c0c0c0c0880380c384078fffe600007fff807fff80fc3c3fff800cccffffc03fffcd7e1ffffffffe181e181900701e7cc
  | 3, 4 => 0xf1c71ccccffccffafe3ffcb9578700019ff99ff807afe007effc007ffffffffffffffc0003ffffffc003e1fffe0001980001fc0cf01f81f0fffffffffffffffffff870000019999980280e399a35400000003fc03fffffff003f7fffffffc01fffe000001fffffc00
  | 3, 5 => 0xffe00000cccc000000e38cca007871c70019999999800e399a3400000000303000000038e330801fe3fe3f9f9f9f9f9ddc7f9f7eeffe38fffffff3333ff0000fe6fffffff007ffffffff87fffffffc3c7fff333330000003ffff2800000000000001fffffe000003ff
  | 3, 6 => 0xffe001ff00ff00000f000002007ff000ffffffff807ffe007fffc00000000cccccccd5471ccd1abffffffe1ffffffff99fffffffcf01ffff0fff0fffffcffffffffffffffff80007fffff800000ffc3c71ff3f33333f3eef8e332e77e1c71c66666600000038e66800
  | 3, 7 => 0xffff81f0fffffff0fcffffffffffffc0f87fff8000007fffff003fff1c730000000000000000001ffff03e00000000000000000000000000000ff00ff0f03ff02007fffffffffffe666557fffffcabfffffffff3f3f3f3bb8ff3efdc00000001ffffffffffffffffff
  | 3, 8 => 0xffffffffffffff00f0ffffffff800fff007f807f80787e007efffffffffffc3c3ffff33ffffcff9fff8e3ffffff9999ffc719ff2f00038e3300003333550000006afffffffffffff878667ffffff33ffffffffffc3ffc3f3ffc3fffe1fc0fc1e000000000000000000
  | 3, 9 => 0x1fff8e3999999999955c719972affffffffffffffff00fffffff87fffffffff807ffff87ffffefffffffc7f3fffff3f3bbffffffdc003ffc000001fe0001f80003f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf55ffff0f0f0fafaccb7faf3fe555b6dbffffffffffffedafeffd552492035755555403ffff4a8088bffc00aaabfffe01fffea3f0b99ec9faffffffffff6fb5f3e6222492002aaaaaaa807fffa850088924957fc03fc03c3f243f7ffffffffff55555555ff24955ebf
  | 0, 1 => 0x1f082080cccc444400e38cca807ff492407fffaaaa807fffff501557fff035757fffe23ffff4ff0223803818181818110470187080016db7f0000aaaaff0000015f988e4040786078600013c879f02224924abfffffffffd24940000be924901bbbaaaaa01ffffb540
  | 0, 2 => 0xf11f81f0f0f0f0f0cc27f0f3e608840040686828280013d869500c4200203c3014100009e43ca81776db7ff55555555fe00015ebf5f492480dddd555500ffffdaa0666db6957fffffffffedb780003ffffffffffffffffffffffffffe23f03e1e1e1e1e1984fe1e7cc
  | 0, 3 => 0x310c80d0f080f000c02690f3e67aa492407afaaaaa807ffff95007c71c73333333332ab8e332e54444924abf401f401e16921fbff0000000055555555006db550a028848040686828280013f8695004420020343414140009ec34a80a23f0101a1a1e1e0004fe1a7c0
  | 0, 4 => 0xf1090080f0f050500027f0f2a05dd000ffd55500007f80005703eeefb6ffffffffffffffed7fffe88bffc00a0a1f5f4016ff4a3f0310c80d0f0c0f040c02790f3e6200fc000282878780013f828f02aadb6dfca8aaaaabfc0000b57ea23a0101a1a1a1a0004fe1a740
  | 0, 5 => 0x511f81c0d0d0f0f08827f0d3e4222efb002aaaffee807fffa8fc0c4720743c303c303209e43cf98bebffd019999dddc01e79d97b01f1c71ccccccccccaae38ccb957ffffffffd7d7d7d7fdbfd7fffcc4720343c303c303009e43cf98aa924900000000000004940400
  | 0, 6 => 0x5f5ffe80ddddffff00ffffdbf878dfc0f9f97978786e93f87bf35117ffdfd5557fffffffffd47febebfff99bbbbffff55ffffb7fa4abf800f5a5af0f03327f05de187703f078787878799ec07860ce82db6dfc888aaaabfc0000957ea23a0381a1a1a1a1104fe1a748
  | 0, 7 => 0x445fa4005555f5f500ffff51e0788fc040787878780013f879f014474070343434342209fc34e901dc048001e1e0a0a01b01e1800dddb6daa00ff00ff0f036f0200188f6dfff8607d757f93c879ffd1136d8015557fd5403fffd47e0fed24901ffbaaaaa01fffffd40
  | 0, 8 => 0xaee07e3f2f2f0f0f77d80f2c1b9f9e79407fe67fe6007fce7ffc07c208202222000000208222800fedb6dabffbbfeabe1ffffffff1f1efbffcccceeeeffe38ccbdf888e00e0686868684413d869d211175d0015557777403fffd46c0bebfff99bbbbffff55ffffb7fa
  | 0, 9 => 0xf10d80d0f0f0f050c027f0f3e67771ff1f97979797bbec27962deee800202aaa80000000002b801ffd24901555400000124955c001f082080dddd555500efbddaa078848040787828280013f8795007c71c20333333330038e332e40be924901bbbaaaaa01ffffb540
  | 0, 10 => 0xffe92480ffff555500fffffea07fffffffffffffffffffffffffd117ff8000002aaa8024928056088924800000000000124940000f1090080f0f050500027f0f2a02faffae66eeefefed57fffedfa8390090003434141403603c2000bebaeb99bbbbbbbb55ffffb76a
  | 0, 11 => 0xfffffffffafafafaffb7faffffe771bf17879f879f9bec37860cc7c71c20333333330038e332e40aaba4b81abababab11ffffa748f10d80d0f0a0f000c026d0f3e63336db2aff807f80787f6d7effc3bdbfdfc3c3ebebfff603c357ea23fb7ffa1a1f5f5fe4fe1a7ff
  | 0, 12 => 0x311cd3ddf0c0fac8fa2790f3ffafaebae66eeeeeeed57fffedda97d7e97037777d7d623ffff6f90444924abfe01fe01e1f921fbff445ffe005555ffff00ffff51f8288fc0e0686878784413f869f203b81fdfc3c3c3c3fff603c307e80120000a0a0a0a0004fe0a140
  | 0, 13 => 0xbba05bffaaaa0a0aff0000ae1fd0500019911100002a800012017ffa49202aaa8000002492ab801fffffd01fffffffe01fffffff022249255ff00ff00f0fc90fdff9112492aff807f80787e487effc6c000202222000000000022801eabfffe1ebebffff99ffffe7fc
  | 0, 14 => 0x511fdbccd0d0fafaaa27f0d3fd0f841040666622220071c6654006c51473222222222a800022c54fed24901ffbaaaaa01fffffd400ab6db7f0a0aaaaaff00000d5fa88fc0e0686878784413f869f21c47e0743c343c3c3209fc3cf983e38e39911111111550411162a
  | 0, 15 => 0xf5492480f0f0505000b7faf2a00ff4124067e7a2a2807dc7e740088924957fc03fc03c3f243f7fe3e104101bbbaaaaa01df7bb5400016db4c0000aaaaaa0000015d5dd000ffffffaaaaffb6daff53e025b6dfc008aaaabfc0000057e3e38e3999999999955c719972a
  | 1, 0 => 0xf5492480f5f5555500fffff2a05770120017978282806c0796001fda49203ff75555403fffffa81e23fb7ffe1e1f5f5fe4fe1e7fff11f81f0f0f0f0f0cc27f0f3e67fffffffffffffffffffffffffd7d2492022220000002492a2800ea924901ebaaaaaa01ffffe540
  | 1, 1 => 0xff492480fdfd555500fffffaa02faebae644444444554925458abc47e07c2828282833009028d18a23f0381a1a1e1e1104fe1a7c877692480ffd5555500fffffea0188e40e87840784064134879f31447e07c34343c3c3309fc34f98444924abfe01fe01e1f921fbff
  | 1, 2 => 0x1f0c30c4cc88cc00a0e288cb95388ec0e8786878686413f879f30fca08203ff31551003fe73fa81c1c20800666622220038e66840ffe924b3ffff555555fffffea288840040606020200011c0614033b8490003cfc14540361bc30007e79e5abff99ff99e1ff39ffff
  | 1, 3 => 0x3f2cb2d5ffccff44f0ff9cffffaaafffe068687d7d445bfd69fe0fcb2cb57fe23fc03c3fa63ffffe23f03e1e1e1e1e1984fe1e7ccaee2fe3f2f2f2f2f77d80f2c5bf884ad47f8782d2d1993f8795cfd57ffa03c3c3ebe802dfebcfe1e23f01a1e1e1e1e1804fe1e7cc
  | 1, 4 => 0x5f4d34c4dddddd55a0ffffdbb50f8e38e66eeeeeeed577deeddabffb6db57fffffd57c3ffffffffe23f03e1e1e1e1e1984fe1e7cc3f3cf3ddffccffccfaff9cfffff071c71999999999aa8e399a3547c71c31333333332838e332e54fefbefbbffbbffbbf5ffffffff
  | 1, 5 => 0x667ffe55ff55fffff0fffffdfffaafd2f878787878665bfd79f314424020343414140009fc34a8022380381abababab10df6ba74800000000505050500025b050a02fafffe6666677775579e765eebc4740703c3c34342209fc3ce9088bb4800aaabebaa01fffea3c0
  | 1, 6 => 0x7f7fffddffddfffffaffffffffa88ec0e0686878684413f869f23d57fffc3d7d7ffff33ffffcff8aabfff81ababffff11ffffa7f8311c81d0f0d0f0d0c827b0f3e638848040786828280013f879503ffa49203fffd555403fffffa81c1c71c6644444444aa20844895
  | 1, 7 => 0xe407e0c0d0d0f0f22d80f08190f861862666666225071c665cabc47e07c3c283c283309b43cf99e23f03e14b4b4b4b98948b468c710d80d0f0d0f050c027f0f3e65550001f951500003b80001601d7d7ffa022222aaa802492a2d61ffffffffffffffffffffffffff
  | 1, 8 => 0xbbb6da80aaaaaaaa000000af58088e0040606060600011c061c02828a28cc88888889540000912a3e38e1019999999801c7199720311e81f0f0c0f0e0cc2790f3e60d8000e6444400005500004502bc6ff6fffcbcbebebfc9fc3dffe88bffc000001555401249402b0
  | 1, 9 => 0x755fffd0f0c0faeac8b7daf3fe088e00e0686868684413d869d23fd7e97c3f7f7d7d733ffffef983e18618911111001410411162affe92480fafa505000b7fafea0505000bf911100007f80001203d7d2492033331111003cf3b2a01fffffffff5f5f5f5ff6ff5ffff
  | 1, 10 => 0x111edbffc0c0eaeaff2380c3df888e00e0686868684413d869d217d75d2037777777403ffff6ec1e23f03e1e1e1e1e1984fe1e7cc5f5fffcc8888aaaaaa924a8b5d788fc040787878780013f879f03c47e0703c3c3c3c2209fc3cf91416db6fe44455555fe00004abf
  | 1, 11 => 0x5f5ffec4ddddffffa0ffffdbfd2fa6db626eeeffaad07fffedfe9fdfffb57ff77ffffc3fffffffe620903a1e101e001904921e7cc445ffe004444eeee00f3ce41d8577b7fbf9797d7d7ffec0796afd112495fd55555557fffffd429eaabffd01ababfffe01ffffa7f0
  | 1, 12 => 0xffe925ffffff5555fffffffea7e06186110019801982803180001557fff020202aaaa22492a0d70bebaeb999999999955e79d972af11f8080f0f0f0f00027f0f3e0000b6dbfaaaaffffffb6daa8ffc7c71c73333333332ab8e332e54fefffd01ffbbfffe01fffffff0
  | 1, 13 => 0x8892492affffffffff492500007ffffffff77777777ff9e777efc005b68000002aaa8000000056022380381010101011004010608f55ffff0a0a0aaaacc924aa35e7fffd2407ffffafa807ffffff00fcf3cf76aa22aa23ea4822bd7e7e7df7ffff99ffddffff39ffff
  | 1, 14 => 0x1f1efbff8888aaaaff82088b5fafafffe66c6c7d7d555bfd6dfe84471473303032322a88e030e542a3843818989898911c71987087f7fffddeecceeeefaf3ceefdf8ffe3fe7e7e7e7e7ddfdc7e7cefffa49203fffd555403fffffa81e23fb7e1e1e1f5f5984fe1e7fc
  | 1, 15 => 0xbba001ffaaaa0000ff0000ae078f8f7de6666677775571c665ee999b6d957fd57fd57c3fffff7ffeabffd01ebebfffe01ffffe7f0333c93d5ffc0ffc0f8ff90ffffffffd2f87ffffafae67ffffff31117e90015557d7d403fffd4781ffffffffffddffddffffbdffff
  | 2, 0 => 0xbbb249ffaaaa00aaff0000ae078ffe3ae667e7e6e6d57dc7e7cabc42407c3c3c14143309fc3ca9981861844004400440a008400000016db7f5555ffffff6db551ffa22fff952aaaffff87ffffa8fc1117ffdfd5557fffffffffd47fe002d02e000014141980000028c
  | 2, 1 => 0x5f5fffccddddffffaaffffdbfd02203f0002828787806c07800c07ff1ff3e2a2a2a2aee482a3c76764927bbff11fe01f5f921ffffffffa5c0fffff5f588ffffffe40a8e38e0626266664471c661ca1117ff8015557fffc03fffd47e1ffffffffff55ff55fffdb5ffff
  | 2, 2 => 0xdddb6daa00ff00ff0f036f02007ff6db6ad555550078492557affffa49203fffd555403fffffa801dc06c0a1e1e1e0a61b01e18331f1c21c0ccccc4c488e38ccb844040001100110000028000000017c7fc7337373f3f2ab9ff36fd5c1c70860666662628838e668c4
  | 2, 3 => 0x3f3cf3ddff88ff88fafe98ffff8000000000000000000000000003b81f83c3c283c28cf60283066ccd24801feaaaaaa01fffff9403f3cf3ddffddffddfaffbdffffa22fffb82aaaffffe67fffa8ff3ffb6db57feabfc03c3fb6bfffe263823899981998151c701972a
  | 2, 4 => 0x5f5df7ccddddffddaaffffdbfd0f8e38e66644664455714465ca87c20820333311110038e332a01c1c71c6666666666aa38e668d5e0e10400222200000010422400000b6dbf800055557f800000afdd57fff43d757ffff23ffffcff8feffffbbff99ffddf5ffbdffff
  | 2, 5 => 0xbba000d5aaaa0000f00000ae07888f40f8606070706611c061e317d7fffff7777ffffffffff6fffe23f03e1e1e1e1e1984fe1e7cca0a0003333331111550c313422fffffffffd7d7d7d7fdbfd7fffd7c75c73373737372ab9ff36ed43e38e39911111111550411162a
  | 2, 6 => 0xf11fc9faf0f0f0facf27f0f3e67172cb2aff99ff88f87e79fefffc42402028280000000090288003e38e3999999999955c719972a1ffc7fcfcecececebbf38ecf9d8f8f7dffc44455557fc10445afffff5d733ffff7776abfffffed5ffffff99ffffffff55fffffffa
  | 2, 7 => 0xfffdf7ddffffffddfaffffffffbbbfffeaffeafffffc7ffffffffc7fe3fcfcbcbcbcb74dfcbdfba0000b41e000014146600000033ff5ffffcfdfdffffeefffffbff788fedfff8787d7d7f93f879ffc7c71c73377777776abbef76ed4aabfff818181d5d511679587b8
  | 2, 8 => 0x50505050048050000727fff19bbbbffffaaffffbafd47c71c73377777776abbef76ed43e3cf3dd999999dd5fc719972af7692480fff5555500fffffea007703f0007878787806c07860c07c71c73373737372ab9ef36ed43e1043999998888955c719950a
  | 2, 9 => 0xf11f81fff0f0f0f0ff27f0f3e7a22fff002aaaffff807fffa8fc07c71c73222222222aa08222c5488bffc66aaabfffeabfffea3f5f11f81f0f0f0f0f0cc27f0f3e67071c719991919192a8a391a357800e00c0c0c0c0c11011c0c189eabf4be1ebebebeb99ffffe7cc
  | 2, 10 => 0x1f1c71ccc8c8c8c8aaa388cb95088e00e0626262624431c261c230304100000cc004400018c00003e38e3ff99999999ffc719972fdddb6daa00ff00ff0f036f02005dd000e65555000055000057028005b6dfc0002aaabfc0000057e3e38e3999999999955c719972a
  | 2, 11 => 0x12492a000000aa0f000000007ddfc0fffd7d78787f93f87ff3d117fd0015557f7f403fffd47c01dc0fc1e1e1e1e1e67b01e18335f5fffccddddffffaaffffdbfd07703a0607878686916c078608b8b9e79dffc8bfc8bd7f34bf7fe1dc0fc1e1e1e1e1e67b01e1833
  | 2, 12 => 0xffffffffffffffffffffffffffddd000ffffffaaaaffb6daff53c2a80003c3c3c1414cd20143007620003e141400001980001440cf77ffff5faf0fafafcb7faffff800000002aaaaaaa8036daa8503fff69743ffffd75723ffffff98bebfff99bb99ffdd55ffbdb7fa
  | 2, 13 => 0x3b2001ddaa880000fa0000ae07a22fdb002aaafffa807fffa8fc1fdf5d733ff777776abfffffed4444924abfe0bfe0be1f92bfbffffe92480ffff555500fffffea03fbfffeed54455557d492557afc88924957fc03fc03c3f243f7ffffd24901ff54aa0001fdb5fd40
  | 2, 14 => 0x1f1efbffcccceeeeffe38ccbdfd05000001111000000000012003917ff8c1d5d7fffd13fffdc7e94140006644440000aa00004805444924005555555500ffff50a050500019911100002a8000120146c70073323230302a88e032e14bebfff99b9b9fdfd55effdb7fa
  | 2, 15 => 0x7f7fffddffddfffffaffffffffd0500019bbbbaaaaaab6daba517fffe97c3ebebc3c332dfebff99fffffd01fffffffe01fffffff0ffe9248fffff555533fffffea1eeedb6d5007d007d0781b5010002a80003c28280000cc00003006360823999911980155c101972a
  | 3, 0 => 0x1f1ef1fcccccececeee38ccbd7111b6dbfff807fd57ffe487efff810e38c0c4c4cccd1071ccc1a9c1c71c6666446644aa38a468d5f11f8bf3f0f0f2f2dd27f0f3ee800000bf800000007f80000003d7d7fff337623feaaabfb6b6ff43eb8ff999b9b9f9f55f71f973a
  | 3, 1 => 0xf33f93f5fff0fff0fcfff0ffffa22fff002aaaffff807fffa8fc2224924abfffffffffd2494000088bffc00aaabfffe01fffea3f0f11f81f0f0f5f0f5cc27f5f3e67fffffffd55555557fc92557afeee8007feaaa80003fc0002b81efeffffbbff11ff55f5fdb5ffff
  | 3, 2 => 0x667ffe55aa00aaaaf0924aad5f800b6db80000555566000000af1117ff83d5557fffccffffd47e63e38e3999b9b9b9b55d71b972ab10481f0f0a0f000cc2490f3e67fffff405555555500492557ac1117ff8015557fffc03fffd47e000000000aaaaaaaa00db6aa140
  | 3, 3 => 0xbba001ffaaaa0000ff0000ae078f8f7dffeeeefffffff7deedffc7ef1c73f3b3b3332ef8e333e57ffd24901fffeaaaa01fffffd40151c71c0c0c0c8c888a388c3943fbfffeeffeefffffd7ffffffff93fff801dddffffc03fffdd7e1fffffffff5d5f5d5ff6fb5ffff
  | 3, 4 => 0x1f1c71ccccddccddaae3adcb955152493bff917f807afe487effc005b6dfc0002aaabfc0000057f774003e1555400019800015c0cf11f81f0f5f5f5f5cc6ff5f3e67070c30899999988a80e399a35488924957fc03fc03c3f243f7fffffffd01fffffffe01fffffff0
  | 3, 5 => 0xffe92480eeee444400f3ceee807071c70019999999800e399a3405420820313111110038e330a01fe3fe3f9f9f9f9f9ddcff9f7eebba28bffaaaa2222ff0000ae4fffffff6afffffffff87fffffffd7d7fff337777fffeabffff6ff400000000000000000000000000
  | 3, 6 => 0x998001aa00aa00000f000002005dd249ffffd57f807ffe487fffc00000000444444440030c44081ffffffe1ffffffff99fffffffcf77ffff5fff5fffffcffffffffffffffffd55555557fc92557afc7c71ef3f33333b3aef8e332e77c1c71c6666666666aa38e668d5
  | 3, 7 => 0xffffb7f5fffffff5fcffffffffffffd2f87ffffafae67ffffff33fff5d732aaaa2222aa492abc55ffff4be1555541419924955e8c000000000055005500012500007fffffffffffffffffffffffffffffffffffbfbfbfbffdffbfffe444924abfeabfeabe1fb6bfbff
  | 3, 8 => 0xffffffffffffffffffffffffffb33fff2aff807fd5787f6d7efffffffffffffffffffffffffffff7f78e3ffdddd9999ffc719df2f00028a3300002222550000004afffffffffffffffffffffffffffffffffffffebffebffffebfffe1dc0fc1e141414146720141833
  | 3, 9 => 0x1fffaeb99dddd999955e79ddf2afffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7f3fffff7f7bbffffffdc88bffc00aa01ff5401fdb4a3f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 461 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 461 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 461 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 461 then wireAt i else 0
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
  | 4 => 1
  | 5 => 53
  | 6 => 570
  | 7 => 1481
  | 8 => 795
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x33b5e4c3
  | 5, 0 => 0xfd58ba5af437d361f088c36eef1125cdedb8a8f4e1e99c55dbab7dabd0d2d9fccfcb6115cf7e2195c8af1e91c89457cec27fa842b6779ec9b6754823b1f066a5aec724e7ab27f699a222c7ef9ca642158a5ab29b7f03a0b77c6a3d7b7a8f332872e48b426e702b956d216da16b1f462069fec2bb6879da855ea148d85e4ca40958b3cb605010365e4947c60d421df1bc39e031bd37fcceb232da40a92f5839622e81c9312d1d7da228c61a3024db53c1227564b91ddc63a81cf29d051c884afc16a4f81314eed00f13905c660afbac420a3d7208
  | 6, 0 => 0x22bbc5662281a701227c9eb6224b851e21f4776621bcd34d215505bb1fc5dd621efaff6a1e26332d1e16f1201dfbe5921ded351c1beb46b71b2ffadf1ad2a6b91a83cefc1a2a15e518a40d09184f683a16ccf49f1699835713a36100138e625013627f1613252f94126c8cbc11d69c47116694b5115946a011578d53112df578109f91cb105fb5cc0fb876110f60dfd50d78eb260cfae7540ce315090cdef9430c524d760c3540d20b576d260ac3ac9f0a43427b0a3cfd460a0da3f70988010609099d7608a476860827447f0809b46306f496e506da89ed05aed416057c543a054c98ad04d38400034a8a3e01d9d37f016a27fc00b9b4d4009e090d008156a6
  | 6, 1 => 0x3b46e0e33b3966eb3ae112933a9b0dd43a7091c0390664e837f5fb6e37a5665c370a1774369e9847366d01ac35538b03354d9404349e14ad3491f7593448732533c587e433a89a1e3382d4ae3360f5da32fbce5e32f4d7cf32af7688326c5aa7320fc39131bcaba6317f439c3179d0d031667a2a315d2cfb3073a6ac302f142f2faa7fae2e69cbf72e2855cd2dca3dd12daa1bae2d95f5f12d332ccb2ce74f732cd612062bcd80c82b63978d2b6109312b4ff20b2ac783472a3f65d92a0de9f829e57cb7299f92eb28de412d2861a910284af4a52820592b27f5a2dd279654362791869b272431d22615ea6a258a80ae240186ec23ef9b3e23723c782340ffad
  | 6, 2 => 0x5a8fa82359fafd4659b5d700598ee60f597920c05903542957937d60575594f5570755ea56bd6751560490b255a41e6f550699d254005e5a540026df53f0a15a53a1a54552e854d0526105ad51f4a1d451e198755191480d5099a16e4f935bf44e61185c4e52724d4e51ef034e303c224ded3da04d8fe2224d4c8d534ce904d24c1805df4bf38a434b71dfa84b5c11d94ae0826f4a825cb649d83d9f49518e46492690f448b08d974802406547fcae5a47bf107e46ad7cad452e3c1844f2f24744ce1ce6445d76cc4338a3af4283636c418be501413383bf40ca32ac40bb957640a34ca6407cda103fec048d3fe62b543e16932d3d1706f33be6f78d3bdb8584
  | 6, 3 => 0x7af7979c7a8902437a13624c79670ed579622eb379092370787a733e77e4c457776571aa774f1a727728409576f7d5c675fc566f75a812e775a5dada756753ca7526b2bf74d8afe674a79e08734826ce7279a22c71b9c74070f9eadb6ffd165c6f08ebb16e97317b6da001806c47bdcb6c130e876bf32ad66be30b1d6b5dce446b3959646ae96d6d6ad6fd8969babba56944288468c9e91868700b7267fad54467f6b97e65c0bd2a6526272864d6f59764cfb3426489d10e64731598640de01163ec987c638ea1b2633a601a62dcea5f62d76c33629b1d66621cfa94604c13966047f7d05ff5511b5ecd8fdb5de368a25d1ed61c5ca43c625bf063995b42f2c6
  | 6, 4 => 0x9536f82e9536e06b950ae36094c45a7d942ab3ed93c7f689936a6f3e9150a60790f5063290b49cb990b4130a8f7bfac98f11dd5b8df8055c8df7492f8d643be68d01cea08cf6f2258c8ddf9b8c14caf28b51ee1f8ad59e2d8aa71fe78a4bbf028a2d2f7689ce254689b920ea8980e5c688adb62c88590ac88848f5f1883b21f48811616287cb9c3986f5493a8625db0d860d4ee88540cdbc85380cea84904e9684903f5f848f2dfd83f430af83be50c98350f31582bb704382b1e2c2821ac48d81fee29a81b5919381002d4880fef47e80ab34d980a21bf280275b377f075b797de437d37da4d4247d2112827c826c737c5ce3ef7c3fe4e77c2b97f37bc3a9e4
  | 6, 5 => 0xaeb47073ae3a9792ae1b3894acb5683dac85688fac65258bac08eacdabf481a9abe40478abdfe8b2ab3fe68baae42c24aadf0354aa924d59aa8b879fa91843e8a9100776a90ad264a8f26ceca800c50da7fe8cb0a7f7ecffa72e2ab7a70b4a7ea623a25ba5d3e692a517a725a4781267a4024db0a31f8dcaa31a00a0a2a528f5a1b729f6a1afae66a1672759a13a4e2da1373b57a12a092aa105f35aa0c290ed9f6409e89f5458839d60fd5e9d04481e9c2780dd9bec60869bbb8cbe9acd71129aadd0439a1375739944e6be9933f38397d678fa97ac487c97a51c2c9785756a969f8a71965bd351961a4d9895da255895ae41dc95a709679599685f956a5085
  | 6, 6 => 0xc5b93a7fc4fe7073c479ced2c35850e2c3285121c30401abc2f08aadc2b827ccc2a0fa51c199c950c181d5d0c11ed75ac11528c3c0a1405bc086b354c02929b3c01b0696bfd490a2bea661edbe74658dbe4ff4a6bd4fa6e4bc72896cbc46b902bc3a1b3ebb9645dabb7b8236ba6790fdb9ca5ce6b9653da6b956cdcdb9450f5eb85cbb1ab8369657b827c63db820bb3ab7fe58d1b7e43eaab75b7e8bb6f7ec62b6d14a46b641e29db588bfa5b5210f05b4a0b5d6b4418bd9b3a795d9b33d77d1b2b458c1b282e6d2b27de0cdb207a2b5b1ded2e7b1ac02e0b103f66ab08dcea4b087d4a9b0351b58b00e7bdbaffc7769afa18480af6eefc7af450564aee46255
  | 6, 7 => 0xe490b85ae47ac2b9e41ea114e3bad233e336f41ee32a30ebe2c8de61e1d81714e105aa3ce0b32b4ee06711b4e04d03bfe002b826dfe95399dfca0baedede17f2ded9f9ddde36cf32ddb4c4c7dd508f0fdcc12c0ddc3196c1dbb9dc2ddb3db54fdaef3ea3dadb39dbd9d79070d8d7b7e8d83a1e93d7ab609ad720cb0dd5d80bb3d4f88887d4d4f10bd3a95244d39f26fcd300aedbd1cc90b8d15bf8d4d0a7bc44d086ff97cfacee5ccef19440ce6a2ac0ce356180cde65654cda74cf9cd6c64ebcd5edf38cd07ce33cc96e560cbfe5330cb494a07ca419231c93df5d5c91d6d18c8ee55d6c8d97bd4c8b7c1bbc87d71b7c7baa9f2c753d97cc7487a86c5cea3d3
  | 6, 8 => 0xffd67e56feedcbe0fe62cee6fe4402bcfe1534b5fcbc35acfc4067e8fc20b5edfc1fc58bfb9eb0c7fb598432fb596b16fb3b5fa9fadcf646fa805e35f97cdad2f9616a6ff82ac7b1f7d7c7bbf6c38893f698cbd5f6036dbff5e3bec7f5bda399f56b979ff4fe1185f494091ef42f9dc3f3e2f5eef3626676f2ec6452f1b5900ef134d4e0f0af9807f0a39f4af09d7c7ef09832cbf067712ef0339f1bef6cdfb7ef4c1a07ee9d5302ee15dbe6ebb0f1a8eb597f4aeaf479b2ea83df59ea5cf426e9f05c4de95afd93e8438673e72c121fe7032fd4e6f69a92e54397e4e4f6f84fe4c261bfe4959bff
  | 7, 0 => 0xb20270b0ac65b250a9c659f0a899ff40a3bd57e09abf82b095f58b008ff991c08d2564308c240fe085741900854b33408439c0e082364b407f001d107c502a8079d6595079798d60792a65306d8467d06a58873069ee059067ddc8706702c4b062261d5061aca1005f64e7405adbcb6059a1c9705936841056a173205566afd054d91460508f76c04e6f83804c274a204bc783904a7d7bc049def260402e11603b4ae7b0378c966031d5df902ff5ee202f77a0f02f6ee5302bc342702b351c802b1b4e6029be8b60285c8da022e5fef021931bd0217f6ea0209e4530205049601ff728b01c1d4af01b36e5000e6e35400e3454100b040de00957acb005fcfe3
  | 7, 1 => 0x166030cc163115271626646715fa42c915f327ca15ec30af15decb0815d297c9154ba2b41545b6f715398ceb153713f214d1eced146ac20b13fdc17713db80c413b89b31133f340b1335302c12f4614a12ae7ffd126ee6ee125b67c51247350612373fbc12244500120d0f3e1209bffe1206bda9119c0cd8116af141115dfbf911585926114e4262110a1a1b1101dd4d10e7060f1090d493105b5a671010e1a30f6004aa0f00e8f20e68cf550e02eb100d943bdc0d8acb3d0d757c760d6683470d5866180d1f9b0c0cff68d80cfc52f40cbe7aec0ca2e5a90c63c9de0c51f0e90c3bfefa0c3670f10c33e2950c22cb6f0c0222b40bf766050bb16cc90b4d2315
  | 7, 2 => 0x21e8668921aab8b821a9affa218e6eda210d4d7220bf63c9205bea2e2014f6c6200418631ffdbfd21ff036351fcb55db1f8edde81f546afd1f5130e61f28eb591e9c7e4d1e99ebb21e78be8a1e4bb9171daf3f791d47c8c21d04ddf91cdfae901cd9d5571cd19f961cbc460c1c9de1971c9b82401c1fbec51c1b4f211c0f84c21c0c404f1c072f171be51b771bd8fca61bd3ee0c1bcfc3bf1b5765041b436b241b411cdc1b2429571a95aa831a74c35919f13e8319a4fbc2197d745f1935201218c949bb18b17776188ddd5718780cfb184137a0182d10ee18046e9c17e62cd317bf34b417a26f3817643bc3175e0d3117219a4d1707ea2216d9da4616a70093
  | 7, 3 => 0x2aff62512afcaf0c2af239c12ac92e7d2a97ccdf2a838c252a57f2012a2b1e112a23f1f72a0de9f829ffda8d29c92c4f296d635e294ccd72290bafe22904cf2528e7344628d519c92899f5ac289969d0287bff5628727a44283e12892823bbeb27e4ecb6279c0d67279a9358278b7ca52763609f2755dd07274327e326d21f0126aad175268b5817265d7657260f2fa5260d67ab25fbf88525b728c2259602d1257f3708253a3e042523cb9b24f5ea6824b2ba8124a81ff22442f90223d66c0123ca97f723c3d3e623bd7fd623b65b9023a126b0231151c222e9948c22ccbf0422861e72227c5c632272cfa3222e29c8220049b521fd997521fc0c0b21f97daf
  | 7, 4 => 0x365fa8203642a918362e5c2435d2ac5935c66e1535bc405d34f8f660348bc674347febe2343e582e3416267d33f944ca330fd5ca32d9ddf0328181fc327d376f3245056c31fa58a831e7888831d5f72f31d1db6931c4d8643151dea33127fb4a311257153109063e30d78cf9309f5c5330166e86300cc5472fbfc64c2f97392e2f7bea182f2ce4cc2f001df12edb74172ea2529b2e5488252e3c7fa42e17c79a2dc2b55f2d5390b72d458a992d3c4e342ceadf432cc7021e2cc663a72c89e7172c7c665d2c76e7bc2c6869772c5b01772c2442da2bebff812bbc8b712bb265cd2ba14e5f2b9e37bc2b6ded562b6264c42b57f9062b40d7532b2ee6b12b1e3314
  | 7, 5 => 0x4128b85840f80d6b40e77b5b40b4bc8040a8b0034084be1e40741277404389863fcc8e133fbaa9753f8ec7693e9ab4e33e9706b43e70278a3e358df33e06d4c33df1af803dc54e1d3d98530b3d889c443d6d90453d6b85a73d53b7463d30a39d3cd24bcf3cc63f523cc33cfd3cbe34743c9c18253c763adf3c01a6cb3bf9ddf13b5279633aa6996f3a7ddcbe3a3f04ee3a15bdcf3a12801f3a0ea20039c4b5a939c157c739a231d3399a680e3944da05393070e1390fc926390e57c4390a1faa38e40d9c38d54b7038cfb0da3881e6643878e26b386169bc3832967a381509df37e6fc043786d8fd376e87fa375409f43720725736e9b4de36b8760236b1bf2b
  | 7, 6 => 0x4ca8ccdc4c16ca034c0ef5b44bbd63774b65898a4b4d3a7b4adab48d4ad662074ad4bf8d4ac1297b4abafacf4ab6d73b4a80849f4a50ca294a1cc89e4a03ca2049ff594849c2e74149a100fa498c6bec49880388497ebefa495953bc494aa0a149489e2a48eba98648e27d6448d1af4748871e5a484fadc848471d16481ce815481a5d4d47fac98d47fa24914767001747608f3a4740aba6470492d146dbfe3246c0e4b8467018b64603dc30460260f14598f8e744ff4dfa44a9e418449cab7f442e6dcc43fcd50743f0a5d143bbe51b437dd1d5436df6ca4308a04542b07a5d428bfec14283636c4214259341ce606a41c2214a4168482f414c2a24412de94d
  | 7, 7 => 0x5922bc1f58c271c258bb830558b753e75889655a58542b18584ff6c5583bc26957c60876577cac46572a366257070c4f566e4b1d5644c5d0562a450e56156b0c55be50ef555b6abc54e28a3654b9a3ca5442c47553c58bb153b74a9a5347aaef53387eaa52f5349d52bef0ce528bda6c5288d817527bd51252747b555263eb31525f0f3151d1e6ce519388af5165e34b511d5c4e50e5822850c3c1f5508cb812505c8c79502950cc4ff417044fdce9894fa9cd984f9b58fd4f9ad1f84f794c924f73a01a4f594f494f39a49c4f0b84d34f0792e54eff78564ef179db4e6f646e4e2d781e4dd4226b4dcababa4da4a55e4d7ce0cc4d5727714d3068584cbfb126
  | 7, 8 => 0x64e7d4c564e74fd264e4a61b64e1c78564c513706489d10e6477d9f764271bc16401096263e896a263e67dd563e0daa363d7187c633a601a62f5311d62ccf2c462b8b0a9627a8019621f44dd620adbb961fab13061dfb506616d90ec61109d0b610e0eaf6107235260fcf78960fa863460ae44c56066503d6026668c5fd8f5d75fd6aac35fd6473d5f57bf115ef28c9d5e5e75555e248cf35dfd2e695dd98a345da366f15d8126cb5d2251fb5d1cc4d15cb79de15c8581a55c7888225c35b7855c19f3645bf34b495beec3b25bea40a25bd210fe5bb272975b7021465b5bdba75b128f205af582115ac5551e5aa9b1995a0cd130599b44fb5984db2259571cb4
  | 7, 9 => 0x6ec677196ea37a076e872d706e748d076e730c246e14b2e16e144d456dd47e7a6d25bd346cf5228b6ce4a5b76cb71cf26c8ffb9b6c895a616c85ab036c8448876c6df3a36c4c33a66c15e9156be197186b4f0bcc6b4ae2e26b0090816af397156ab70fe66aab08bc6a8d8bfc6a5b11cf6a5568536a43689a6a37df896a31dc946a11400c69ff9ad869fc764669da8a6469cebe9e697ec2f16971b3f86947c99569352f2a6931d89668fe19c468f996fa68f20d4768ca457668b734a4681dfcc567c25a2a67bc2ba9679e92206792fae06769073666cbbb6066c92d0466b815de66882cc0665c371365f834e665f745da658549d7655ad6176534f21a64e99403
  | 7, 10 => 0x7aa4048c7a6c2b387a2bede47a1ed5ca7a181bda79decae479da6ed8797008947956009f792cbe247920274f78d1f4b478af36c1785f88fd7806fab377f3687c77e1fdbd77e1331077dab3ce779c153b775bb92976a18abe7679e2cb76754d9d76689af4764ed88176497d33763f83c37609b9cf75d8b59375b65fd375ad674975990a0b759330d274fa5bd4748abf9d746a552e7347d38f7318b35072d6cc9f72bd698a729ab36a728b6a447288e37c72395a88722a8a6e7212f91972011d0271b9222871a13f9a70e66c6970bbaed670b1481870b0c74f705bd5bb705255ab7044a6ce702c0d32702138a7701d973e6fcc5e616fb1d58c6f14064c6ed607c6
  | 7, 11 => 0x845e76be841b5931840eb8c683f759d683bdb7d783bda70983b60a8a83b5fb24836a64388340ba06833ce7a08320314983053d4882efcd1082dc400582c79095828287ca827fdacf8211b84281eee4a581df1af981bd6e23818078c38141899c811d4ceb81141d2980e6c3608021e1647fbbfeb07f61f45d7f544fe57f19fcc57f0d5c5f7f08f1957ea358697e991f327e7c93037e3f99827d6c15fc7d58310d7d4a1ef37d2b15527d1f84c27cff4c067cbaebfd7caa47f77ca3be827ca1df8b7c8e66227c6b15987c5a822b7c51e9927c23b9497bd3be817b9c8d817b849a017b72c8097b57b72e7b447fd87b3c6fc47b35cfc17b31f1ee7b2929c17af6e92c
  | 7, 12 => 0x8f15c2b78eec82708ed7b53c8dafcf868dac16758da4a5348da15e9c8d86b0a18d67bf0a8d5a122c8d40570f8d03730c8ce575f98cc75b0d8cbb457b8c9d484d8c6299ca8c5bedf68c3f7de58c384a368c06087a8bef4d348bce22d18bafc4db8b9b95078b4205528b3783d88b15cc168afb01f28ab372f489e8d54489e1cbbf89da4aa789a81592898c180c89791292893e637789253eea88e82bac8899a3e988816c49886a1e11883da61f87e6404787cbc636878029b287741d358761a369875bae16870a926486a6bff6868e90528676cf71865fa30686394e9585966c7e85820d048540cdbc8533706884de186f84d1ef85846c584a84648dad846045eb
  | 7, 13 => 0x999e74a49966336f993fbe53993a630598dcbe0e98d1428798d1323598b731ef98935c5e9886f9ef9885e98e984822e49811da3697b68f5e97aebae597acbdb1975b89c19758876c9752cf47974c7aef9725561796e4dc7b96c9855e96c3f03e95ffada995738f3a953d68bf94f202d4946403759458c1d993e2e94093da54a193ce17f7939604c39388c7ab935fb066934a56b593358ca09329b46892cbdb9a929e47d1927e86e49267466c92581d029254013c91ae24cb91a06b6c91945fd991890c55916844c69162ab099146956391238f3e9113b1af910cf41090d4009890a7af9c9066cae39041c92b903a895d8ff1716e8fe4f7088f9cdb348f212ce3
  | 7, 14 => 0xa5b70c88a5577d20a51b8a5ba4f402a5a4cde5cda46d194ba46037bda401d783a3e7e7a7a3d9a470a3d3bf86a38273fda2d1f228a2d128c4a2b7fc6fa294f7bea28cf627a2836283a2410fa2a1c4a359a1bba7cca1732308a1672759a113d58ea11191f4a0fc0317a0e07800a0d8e4b1a0c6f477a06ecb91a018f10b9fabd1cf9f9ed0dc9f22ad409e9860309e937c8b9e71833a9e3579fd9e0341399dbd96649d94ea5e9d8adec59d693aad9d5e24d09d4562d09d39b84f9d1eedb49d1cd3b69d09b6859c9822559c6c5b109c5450049c542b6c9b99000f9b3dfa729ae44e4e9ad5d2789ab5ef7f9aabf60f9a8f70539a53094c9a2705429a057c5799eba472
  | 7, 15 => 0xb11c225ab099e289b03607c1affe681aaffadb47afddf874afb28417af95b2a8af607fceaef18a41ae96cd4fae46bcf3adf88a58adc1bc9cadb6327dad414d38ad166f31ad121609ad051304acf33ba9acef2883ace65a85accf9843acc838f7ac928002ac5bd2c7ac0fcd90abb50135ab915a7fab4cffe7ab392a54aae116caaa6a355faa5256f7aa5056b2aa10cf39a9b3cc2fa994c2c5a9862eeba964a337a95088d8a902be62a8faef52a8bfd6b0a8b0567ea89a937aa89574a1a88a8f0ba868787fa82c6217a818a017a80d0559a8069e47a7a9eb0fa7a959eca7169fb4a7017182a6dfbf41a6b3d68ea6b39975a69833a6a67d49c5a6319fd8a6076445
  | 7, 16 => 0xbe140749bdcc3961bdb64b1ebda6d551bcf25bdabca882cfbc48b831bbdc97b0bbc864ccbb8d5eefbb83c426bb6cec2dbb62f2bdbb33d263bad70f36babc7905baa095d9ba841ad7ba286b0cba21ccb0ba1d6aceb9d94287b9c542bdb9a197a3b8adcae5b8a4789eb89f86c5b846c6edb7e0d884b7dca10fb7a1f54db7a087e6b780820cb777c4cfb7599c14b754e947b6c19e31b697b0b6b678c9cab6227460b5f12616b5d55140b5cf45d4b5c72fceb5a174f8b55e57c8b55c4863b5582c3eb53e23dab4dfba77b49f0a9db4098ec8b3bfe351b398956eb374fb76b34acaf8b30afdeab2ab3aa7b219a7b7b1e492b9b1e2dbb3b1da8becb17be717b170af62
  | 7, 17 => 0xc8bc9a67c860569ac76de763c763f3e1c75404f1c6ebced0c6e5d93ac6e1bd74c66d6c3bc6629bd9c65511a7c639282cc5ee5549c5c2c8f7c579d2b2c57678aac5687563c55a2346c52bf8d3c4cca68cc4c92326c4b8d431c4b81831c45d49c2c45af3f8c44606acc43970abc4106828c3d6a785c3d0f86dc38ac537c38757b6c3376a2fc2f55353c2a73ab7c2a30e25c285137dc27ba007c22a08b0c1ef4465c1dd8b94c19e8ce4c1894602c18604b2c17df125c16dc736c16ce0f6c1498822c11c134cc1065cbbc0f75b16c07bc497c0295ca1bfee87bcbfe32be9bfd66a53bfb53233bf96f89dbf8f9a32bf6e1062bf4f5cdebf42b562bf16cc31be555a6c
  | 7, 18 => 0xd49befadd476dfffd40d082cd3e96be5d3bf3db6d3ba81add3b13f3bd382c126d31ed56bd31ebaeed2ba8ec5d27f003ed1f036bad1d31f08d168923cd10f2d3ad0e77031d0cfb8d0d0c93758d09f043ed094f522d02833bad008803ecffe75a4cfe00e55cfd87c68cfb91ec9cf135dd6cf1008b0cefdb9a1ceaf8706ce3ec4abcdd59e19cdd1fc9ccda62531cd8e717ccd77485ecd679067cd654347cd3d5fe9cd27f3c5cd12cf75cd12216ecc478247cc432170cb6ff940cb5a5184cb30ed25cb1388dccaf61bb6caf4f3c1caed72a9cae3e5e9cad3b8f0cac3a190ca9be243ca82e4d1ca716375ca078586c9bb3a42c9b9bb10c98c4d42c96a27d9c8f25432
  | 7, 19 => 0xe13c0a65e123dac1e11b01c6e05bc80ee02fe6a6e00646dadfcc4edcdfca0baedf675661df5e8ecfdecd7d82de5dd1ffde4f25d3ddf25f6fdda95888dd8c6fafdd7500a9dd1950dedd18b4c9dd17d239dc9f5b07dc56c7bfdc4e494fdc1bc729dc02a276dba68adddb80ec10db322c43db2e107ddb0e39a9dacbd15ada6b6eeeda208f12da05f54ed9c529f5d9a24d22d99397fcd9541a87d8fdc39bd8c02ba6d8726130d8200bf9d7eff94dd7afbafdd7835ce7d74fbb92d74b9fccd73385e9d723b091d6e62819d6bf8ec1d633f60ad5dd21aed5cdfea4d5a4643dd5723b89d5411c2fd53a5323d4f9c91cd4ec4897d4eb6a13d4e71ac7d4d56aead4bd2fcc
  | 7, 20 => 0xe9d6bf0ce9d2a346e984d8d0e9739715e8d49d57e8a85c02e8a6674ce882b4b7e87e4c4ee84dec09e8314373e82b19fee804970ae7b50888e798ba22e772088ce75ca57ce7014dfae6e25abfe6be85d3e68f466ce61f7211e604c103e5cf861ae5665bbee563cd62e552b63ce53cb0e6e51bf545e500e72fe4d7559fe4ca4778e490b85ae4721336e453c108e4205b86e4107ca4e406020be3e840e8e3c57f71e3ac5001e3a2571ce37f4679e3540c96e3470991e33c102be2e1055ee293de15e26fa990e2646d41e24db8d6e241f56be24042b0e23d0160e2326e0de2231d5ce20967a4e1991867e182da1be179f19de1776341e1664c1be154300ae13c4d92
  | 7, 21 => 0xf494a606f4763a64f47355f1f4683be9f4182a96f3e928d1f3c09ea2f3977d39f3667ca4f2cfa4faf264f621f23ccafbf22a66b7f1f919cef1e1c55ef1a46b17f1804b39f14fc0fbf10cdba5f0ca90eaf0b3f493f0af8180f0a15c78f0970b03f086ebd0f05528faf008d9a9efea4737ef7bc3b0ef59e4f5ef564f34eefaa97beee682d4eeab2706ee5c41c7ee5922bdee545ea6ee4b3756ee3a64e7edd8a7d4edc84c15edb1d2a7edab5e4fed8598dfed7f06a7ed755617ed37ed8decdf4bdaec6f1ed8ec26a709ec1a5c24ebf66933ebf182b8ebeee81bebbf6fd7eb8207cdeb7c9501eb7a9e3eeb69e513eaf3ab7dead7139aea86bbddea7a949eea4dbb54
  | 7, 22 => 0xfed7e13afed0e117fe9a3438fe189a75fde618fefd9364acfd576461fd3b8b21fcef2d78fcef2995fc8ae343fc29c4fafbe50d2bfbdf11d5fbc7885bfbb3eaeffb97cd91fb914d86fb3647f0faccf6ddfabe59a7faa06856fa6d2ca9fa6a700ffa479e7dfa0eb0fffa03ea7bf9f3480af9eec8bef9e8ef85f9deadd5f9bdfba6f93e9820f939f38bf8b10098f8adcb76f8652d4af8029c7af7daad3ff7cea0c2f7bd783cf780c77cf72cb833f72a3f4ff724aca4f6eb728af6d1ef86f6c39d6ef6941e5cf6819ca5f64e45d9f5c285e8f5a78aebf55246cef54c801ef53c2b1cf52ec368f51b9b1bf4dc2195f4d944e9f4c404daf4b04334f49dd205f496d472
  | 7, 23 => 0xffdf9f6affc092f1ffa4c84dff5e4a71ff54216aff15095eff0cacfbfef5b678feeafb53
  | 8, 0 => 0x13e066d313e03d40139e092c12afea6012621fea1212504611f56dd811a74fbc11337061100673930fd78a7a0fc3b1df0f3fa5900f3ad1d20f0eb80d0ebc67fb0e6e27760e1ba54d0dd52f760dcb36fc0dc84fe20c773f860c61d3620bfe0a830b0609310a39349c0a1fa6d609d68ccf09b19a3509362f25090539cd08f35af20833f08107db97c807d6e69c07c4f17b074f616d074f5184069910f8068a02260681adb406313f63060e483705dedabf053879fc04d9263804c063540449746d040b579703c5ab7202aad2c5029f3d03025d084f02364b0c017be39a0163536b0149a9e5011ae94c00e34df100ddf2a3006724390028e6e600274461001a2430
  | 8, 1 => 0x2e5ad0f42e4d59812e1d54c32de250752dbc729b2d8692982d137bb42cb507312c76797b2c54b4db2c15bd4a2ad6a3842aa02e0c2a23fcd82a134ad929c14690298a64c92946da27292cd5a028f77bf628c93b4a28775138281f543526e82b0126e769e8264ef7d72603f20d25eb3ab624adcced248ae71724582c842406283b2337f35b22e2f89f22a83ace2272cfa322643afd22628db621d1e5fa211ed87820e76f1520c162cc1f5f298b1e7a9e281dedaf2f1da0ad9c1d6b14241cca14431c8ec7671c4f9d401ab270b81ab0bdc01a8e34071a69146e19056fde1827512417beeb921783eafc16bebe4f168f19c115ecdf7b155b231b1526407d14d87607
  | 8, 2 => 0x41270551411db98441063c8740fbaa5140c24e1740bb7374404f1c0b403c12c63fa2db913f96d4a93ef803273eaffdf93d5b38783d4653de3d421e443d0801793cecc7523cd658e83cc3a4413caadeff3c82caf53c5a87423c4fa8a53bec44403b833cf43b20111c3a9b4ae03a5d6d8d393070e138fa1ff638e13390378e462f37839df3375cae6737599ab236b8da2f36a4a3bc360b263135d682b235758c3a353ad8eb351f4ba53517af4534a6bbf3348ca959346eef6933dd3309330fd5ca32f7a62632c6f13132624d2e3209bee431f62cad31b98c5b31a908833158e5f730ef0df930bd70412efd20052efb36e42eeb9d9e2ee480802ecb0af82eada934
  | 8, 3 => 0x530624a652f4ce4052c74340529792315288adbf5193eedc5169f3c25146eedb4fd860234fd261444f47666b4f402cf04ef8d9b44ea4dd984ddd2f934d654bd94d6518eb4d4d1ae64d2c78994d1f0d0a4c976bcf4c197ce34b8bd0864b7de2204b68370a4b53c2cf4b1a6c944ad6c4c949f9435049e3d24e49ae78a449880388493fdda948f2133347aeab82479eb2bf4750e8494732c7a14719203d46a00c7e46710d20465f8381465611ed45f21165455186bb454ab35b453a48094518904744fac76444bce07c44474d2343baff4443b590c34319324343007ac442b3a25d429c681a4273a13c426ce242423aaae84210a9cf41dca50e41ce8a67416b83fa
  | 8, 4 => 0x6388f31c6379968f632cf89862fdb38362e4a82462df2e22629d57ab628e8b8f61ea5a3f61cbcfb861ba2ea661acaf40619d587e615fcb7161437d3a611f4c95610435b360e2837260de9ed760b4fdac60800df65fdbcaf95faa0f485f9c88fb5ec4e5225e6fdd7c5df314645d85382e5d2578a05d220a4f5cd9d4965ccd19515b75e7395b642e405b104e755aec5f875abc8ed05aaf22835aa362225a718fc25a2ad2705a10bfd65998ce0d58d9d41758afec95586cdc5d583a9aa157897d185709eed657071c3856f6dacc56e8bb2356dcfc7456d70d6f5679e50d55ca6f1f54faa4b654e7127f54acda40548865cf547a381d546fb41b5464510053a138d5
  | 8, 5 => 0x761042237583527675799391755088bc7432ac4a742490e174202eff73f5bfea73f2d57473c806ee739aba4d737e3fee72b08f16723112c271e3484c71df654071d18b37716e180b7124643070c409cc709f29e0703826c0702538916ffb47d66fc23a426ee24f846ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dbc6b376db13d6a6d7021b16be756ea6be59fe46bdfc9916b6945db6a9ca6ba6a49ed7c69dfb6346990f250698745fb696c7d4d694327da6905f1de686b79bd6820446d67fd978d679d2e7c670c27f966b03c996684927765c297b665a07173658d4dec653f8376650d018564bf7039649c97a164551b28640b0b2163e0daa3638c7ff9
  | 8, 6 => 0x8af104c38a59084f896abc1d89162207890870db8870e3ea8836d176878f7c00878bfb77873e452386ca8c498679d8ee862c0e78855fe1768533b15685096e75848e7339847d64f5847427a684554d618418d0d183f51b85838f11738335bccb8245fc6c8166b8128147473580761e008065600a805cdfa18033a9f38028538a800163fe7fc58d287f3218677ee8f9c37e66cd0b7e3c34dc7e22d36f7e1a41d17e1902957df89e587ddf8e827dd906fd7d7af2fe7cd1c3137c5b23ec7c5139427bf5a68f7ba151157b560a617a73dcc57a4fcabb79f7875079eac4a479e8677d79925e6378bbf1df77d54625771805597703944876f5200b769239d8763fb6b1
  | 8, 7 => 0xa250b03aa22ad984a1f93924a1b7ccb9a12d1aaea0df5038a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f7083209e937c8b9e6b37349d88b8ae9cf9dcd99c2db8489af4a6149a1f04419a1ae87b99e605dd9980045f98a02c33980b978697ac1cb9973ed5bb971b78fa971576b396d0746a96c7ac3d9676bde996598bf095f6170295a94f0e9510fdda9501a08593676f2d928887e5926d21cf92271bc3916cbbed913f15cc90f3b9b090bdf752904481bd8fb8059a8f9deae28ed83cbc8ea617348e9eb3de8dbd45de8dbb17a38d8d8c8c8d7050208d6196138d3fc2168d2ca4e58d217f1f8ca08ee28c564a1f8bd5dd3d8bbd1c568b46ae338b44b64e
  | 8, 8 => 0xb8fca74cb8d96746b89f86c5b89cf869b893fc46b88be143b87c35b6b816bc4ab7304f88b6b87180b68da774b64c94f2b5f3d32ab3f98d29b36f1e86b3491b5db3415c51b2de2e72b2c3d893b2b08fa7b1c03c6db1902a73b1835a13b12b8a76b0ba412eafdf0f0dafb0ccd5af54f230ae13f666adb40031ad2b887fac905a35ac0707d9ac03c689aba80171aba72f48aaab0016aaa5def9aa8f5ebaaa57ed2ba9dcb0daa9167427a8adeb37a8836763a85be6eea854886da8249728a7d6ccb2a7b45779a787170ba7325707a6c36e48a6132c8fa58c2264a50c4a0fa4c972f6a4c18116a46f7ccda46d1040a445f1fca437b696a390573ea34e479da2bcd0bb
  | 8, 9 => 0xcbf52518cbf453a8cb9ed109cb61fcc4cb510693cb4cccc0caff024acad798a1cacc134fc954b4f9c8755623c8056c20c7ac80f8c78ef939c74fc98cc6ff1725c6fce2b0c6961c3bc666052ec541960cc4c3a943c401c7bcc3fbbc62c3c94e1ec31a71ffc2e1d632c28f7a3bc2838668c24a4dcbc23db30dc1e4520dc1c961a3c1c7c6d9c1a17268c1a029c6c188a4c0c0277fcebfa849dfbf932072bf203be4bf043721bee9bc69beaa9bedbea0b357be46a967bda79e73bd803bb0bd29a123bcfa3e40bcb47917bca839f7bca76cc7bc1bf5eebbe65413bb314856bafd5248bad1e529ba9d028bba6412eaba304ae5b95728e1b94a71c2b91bb9acb917cd8f
  | 8, 10 => 0xdfb9ecf3df752a01df632782df333469df14aed6deea97d0ded08536de2301cdddcd5c28dd4e61d9dcdb46dbdccf8335dcae7700dbcd82d2db9cc1d4db1011a3da3e4308da117184d9d7a6ccd9ce1a0cd9572f2ed953f517d92f797bd8a178c2d8a058a1d86244efd85ec19bd7575791d74a8cf3d744e4e4d6d9413cd6d774dfd6324223d5a17579d56ac50dd53e2f9dd4faffb6d4d908add4950c5cd3f402b4d3803890d35e22d2d33a43c5d3360f72d2ef6187d2ef3c3dd2cc32a8d20732cdd12c9509d0a58c92cfe18f39cf7e006acf3c511ccf2bfc21ce791111ce077de0cdf784aecd221a8ccd087d4bccf7257bccb1442eccaea0ebcc5e2bf6cbf8a2e1
  | 8, 11 => 0xf7705476f6b1a46cf60d202bf5fca222f589f083f52ca743f4ea3e47f4063ffcf3f7ad9df3e99500f3b5d1abf3481209f2d80fa1f2d2750bf284aa95f2721ab8f2355aabf1c13b9ff1714c2bf1585dc2f0cb414af02010b5efd70c9eefbf048eefa22a00ee5c5056ee48f08aeda38237ed407379ed11c5d7ecdca221ec02065cebd29a6deb96dffceb937f53eb2abf7beada512aea5ac554ea52f08fe9ece1f0e9c11186e98d012ee92f5526e92c52d1e917f60fe7b46f4be79942e3e7919837e7484ecae646e807e5b9d19ce5439b84e4f1973be4ee52bee48b24f7e42de242e39c45fae2a438f4e27ec387e1daa23be18cd7c5e1424fc0e0ad28e6dfdc66f4
  | 8, 12 => 0xffa1947eff958801ff8781e4ff4ee851ff26a433fea82cddfe1aa226fdf36a02fdcbb131fd7c02acfcfd74c7fc53be82fc481500fbfa4a8afbd7cab9fba4bd59fb7f6cb6fb688e2afb443382faea3f8cfad91c3efa8ae9a3fa3b72c5f9eda84ff9cf5244f80e543ff7e6fda7
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fc56e85b2c2f82f95b2f317faac905a35abfe9dd5aa83b7faa31aba409222e770867a87587be7163e7b9511f56992b6f763e0daa3586cdc5d51755fe3475dbbe83dd5d1c136c21e2330be63352eaf1240227957f719d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4845832015400
  | 5, 0 => 0x810dd4010c40200184320c03037110c265004020000000084104000000008410400000000401010000032080200431c4460814020000000040101810dd4010c402810dd4010c402470c4364404020000000040101431c44608140200000000841040000000040101470c43644040200000000401010000000084104000000008410400000000000010000000040101000c8610c0303000000008410400000000841040000000084104000000008410400000600c82007110c26500402000000004010100000000401010000000084104
  | 5, 1 => 0x841047110c26500402000583201530000000000000010011d1601530000000000841040000000040101781043050c40200184320c0303781043050c402431c4460814020000000084104000000004010100000000841040011d160153000000000040101781043050c402000000004010100000000401010011d160153000000000040101
  | 6, 0 => 0x400000068c8200000d54010c302000000008410400000000000010000a460c1302000000004010100104430163020000000040101001804310d302001814110c302001c43041630200000320c020300000058c8200000000004010100000300c82000000a460c13020011c3050c3020001e4110c302001843548130200000000401010011c36440302000003608120300000000841040010443081302000c4460c5302001c4460813020000000084104001040090c3020010c26500302001c42641430200000300c8200
  | 6, 1 => 0x9810055302001c46050c30200000000000040010c4000a3020000000084104001c4604c9302001c4264143020018443081302001844310930200115460c1302000000000000100000028c820000000000401010000000000004001c4604c930200000000401010001e610c13020018043109302001c436500302001c436500302000000004010100000010c1203001043050c30200000008c8200000000008410400000300c8203001c46041630200000068c8200001c430412302000000000000400000300c82000000000000004
  | 6, 2 => 0xc81000000000084104001c04110c302000000109520300184460c130200104430163020000032016200000000000000400000068c8200000003540420300000300c8200001004110c3020010443014302000000004010100000000841040018404881302000000004010100000000401010001e4110c30200000300c8200000000004010100000000841040011c604c9302001c0310c83030011c364403020000000000004000000100a203000c4460c5302001c44608130200000310c82030000032002200001000690c302
  | 6, 3 => 0x841040010c10104302001804310930200000000401010010c10104302001c436500302000000008410400000000000040000000040101000dd4010c30200000610c0203001043050c3020001c4510c302001000690c302001c42650030200000008c820000000000841040010c4000a30200000000841040011c3040e3020000000000004000000000000400000360812030010443081302000001005520300000320c920000000320c0203001c04110c30200000320c4203001c43641430200000000000040000000084104
  | 6, 4 => 0x1004110c3020010c4100a3020000000000004001c46050c30200000000000040018403881302001c43040a30200000018c820000016460c130200104430813020010c4100a30200000000401010000000084104000000008410400000000841040000000084104001040090c3020000000000001001c46050c302001c436440302001840488130200000320552000000000084104001040090c30200000000000040018443081302000000004010100000000841040011c364143020000032016200001c4604c93020000001016203
  | 6, 5 => 0xc4460c5302000000004010100000010c82030000000084104000001601520000000000801000000000000004000dd4010c302001043050c30200000000000040001c4510c3020000000000004000000008410400000000841040018443109302001c4460c130200184354c130200000320402030011843081302001000190c302000000000000400000000000040000000040101001c43041230200184460c13020000000000004001000190c30200000000401010000032016200000000004010100000320c0203001040690c302
  | 6, 6 => 0x184038813020000001015203000000000000400000320c92000000000000004001d83050430200000350c82000000000040101001004301630200000000401010000000084104000000000000400000000000040019d4010c302000000000000400000000000040000000000001001954110c302001c436440302000000004010100000000c8100001044301630200000000401010000065404203001c420416302001c4604163020011c364143020001e4110c302001154110c30200000000401010010c101043020010c26500302
  | 6, 7 => 0x680420300000300c82000000000040101000000004010100000000000010000000040101000000008410400000000841040000000000001000000004010100000000000040000000000004001c4460c1302000d5460c13020000000000004000000000000400000000841040000000040101001c4460c1302000001601520000000310c8203000000008410400104430163020010c6110d302001000190c3020000000040101001040690c3020000032006200001c46050c30200000000000040000032040203001c43050c302
  | 6, 8 => 0x184430813020000000040101000000008410400000000000010001c4510c3020019d4010c3020000036081203000000000000400000300c820000000000841040000000000001000000008410400000654c82000011c3050c302001c4460813020011c36440302000000004010100000154402030001e460c1302001c420416302000000100e20300000310c82030001e6108130200000300c82030000000084104000000284020300000068c820000000000000010000000040101000000004010100000320062000000000040101
  | 6, 9 => 0x400000300c8200000000000000400000300c82000000000040101000000008410400000058402030011c30504302001804310d30200000000000010010c6110d302001004110c3020000000000004000000008410400000068c82000011c3050c302000003200620000000200c820000184460c1302001c43050c302001814110c302001d83050430200000320802000000000000004001cc4150430200000610c020300000068c8200001d8305043020010043016302001c46041630200000360812030000a460c1302
  | 6, 10 => 0x1e460c13020010c4100a302001c436440302000000000000400000000841040000061081203000000000000400000320c52000001e610813020010c10104302000001544020300000000401010000000084104000000000000400104430143020000061081203000001005520300000000c810000000600c8200000006101420300000360812030001e460c1302000001005520300000300c820000000028402030000000040101001c43040e3020000000040101000000000000400000320c420300000068c82000018043109302
  | 6, 11 => 0x10c26500302001c4265003020011c3050c3020011c604c930200000000841040000005840203001814110c30200000300c82000000000000001001c4304163020000000000004001cc415043020000000084104000c4364403020000000000001000003200a200001c46041630200000320412000000000040101001000690c3020000000084104000000008410400000000000010010c4000a302000000008410400000300c820000184048813020000000084104000000000000400000000841040010c4000a302001040690c302
  | 6, 12 => 0xdc26440303001004311530200000008c82000011c3040e302001004110c30200006460c130200000000000040000000000001001c43040e302000000008410400000000841040001e610c1302001043550c30200006460c1302001c46050c30200000600c820000000300c82030000032015200001804310d3020011c30504302000dd4010c302001804310d302001040690c3020001c4510c30200115610813020010c6110d3020010c4100a30200000350c8200000000000000400000320c02000000032040200000003200a200
  | 6, 13 => 0x10c6110d30200000000000040000000084104000000000000400000000841040000000084104000006108120300000000841040000000084104001844310930200000300c820000188451153020000000000004000000008410400000000c810000000310c82030001e610813020000000084104001006550c302001046050c3020011c36414302000000008410400104430143020000000040101001844308130200000320c020300000000000040000032006200000000000000100000000401010011c364143020000000040101
  | 6, 14 => 0x6460c13020000000040101001c43050c3020000010055203000000008410400000058c820000195610c13020000000000004001c46050c3020000000084104001c4265003020000020404203000000000000400016460c130200000300c82000011c604c9302001c04110c3020001e4110c302001c430416302001c426414302000c436440302001c43050c30200000320c0200000000004010100000000841040000000084104001000690c3020000061081203000dd4010c302001d5460c130200000000000010018404881302
  | 6, 15 => 0x38c8200000981005530200000320c5200000000004010100100430163020000000000004000000000000400000000841040000000000004001040090c302000000004010100000068c82000010c26500302001cc415043020019d4010c30200000610c02030000000040101001c4364143020000000000004000000000000100000350c8200000006101420300000300c82030000000000004001000190c30200000600c820000000310c82030011c3040e3020000003840203000000004010100118430813020001e610c1302
  | 6, 16 => 0x100430163020000000000000000000000000100195460c1302001043050c302001c4604163020000003840203001c430412302000000008410400000300c820000000008c820000000000401010000000000004001814110c302000000008410400016460c1302001c04110c30200000000000040000000000004001c43040a302000003608120300000000000010000000000001000000000000400000000000040000000084104001c43040a30200184038813020009810055302000003608120300000320c92000010443081302
  | 6, 17 => 0x10443014302001c436414302000000004010100184431093020000000000001001c4204163020001e460c13020000000000004001c4305153020000000084104000000008410400000010c82030011843081302000003208020000000000841040000000000001001c46050c302000000000000400118430813020000061081203001c4604163020018043109302000000000000400000300c82030011c30504302001c43040e302
  | 7, 0 => 0x4000000000000400000300c8200000000000a103000000000000000000320c5200000004010c202000006108120200000610d520200000610c120200000610c1202000000690c20200000430812020000000000001000000000000400000410812020000000040101000000480a2020000000000004000004010c20200000000841040000045115202000004300a202000004100a20200000000000010000000000004000000000000400000604162020000000006103000000000000400000000811030000000000004
  | 7, 1 => 0x400000000000040000001816202000003041620200000610c120200000064d42020000000000000000000000000300000000c810000000000021000000001900202000000181420200000000151000000000016100000000490c202000004110c202000000000000400000000000010000003904202000000000000100000160022020000031040202000000000610300000000811030000040104202000004100a2020000000000004000004600e202000000000000100000000841040000016412202
  | 7, 2 => 0x36500202000003050c2020000030504202000004010c20200000000c010300000000c410300000610812020000061081202000000188120200000654c12020000003816202000006110920200000058142020000061081202000006108120300000000801000000000040103000000000000400000000000040000000084104000000000000000000068c12020000046081202000000180a20200000000c0100000000000a1000000003900202000000381420200000000000040000001900202000000490420200000610c1202
  | 7, 3 => 0x80a2020000016412202000003040e20200000000c81030000010104202000004308120200000300c8200000006500220200000415042020000026500202000004010c20200000039042020000000000001000000000a1030000000000001000006011520200000000041030000003881202000004311520200000000c81000000043104202000000080a202000004510c20200000018c1202000000000e10300000000000030000004816202000000090c2020000043040202000000190c20200000611152020000000000004
  | 7, 4 => 0x384020200000604c420200000460c120200000000000010000000000001000000184020200000150552020000003840202000004010c202000006311520200000610c120200000000000040000000084104000006550c2020000000084104000000000610000000000000030000043016202000006050c20200000000000000000036412202000000184020200000000c810000000069042020000000000004000006108120200000018402020000006412202000004111520200000610c120200000000000040000000000001
  | 7, 5 => 0x581420200000000000000000000000004000000080e202000004310420200000000401030000000000004000000001610300000000000020000004881202000000000000400000350c820000000604c920200000310c8203000004010c202000000000000400000000000000000000040100000006310120200000000000040000001802202000004110c2020000063109202000000000000100000000000040000006406202000000000000100000410162020000000000004000000000000100000008122020000000000004
  | 7, 6 => 0xc81000000000000001000000001610300000000000000000016412202000000000000400000320c0200000000000000100000460c1202000000008010000000460c1202000000180a2020000000000004000003040a202000003050c202000000000000400000000c810000000000000000000000000000000000690c2020000000000004000000000e103000006508120200000000c810000000610812020000061081202000000000000000000000000010000000000000000000000000100000000161000000040016202
  | 7, 7 => 0x400000410162020000026440203000000000000400000000000040000000000001000006108120200000000c810000000264402020000000040103000006110d202000000180e20200000460c5202000004310420200000019002020000020416202000000180a202000000380a2020000000000004000003040a202000000490c20200000000000010000000000000000000384020300000460c12020000045115202000000008010000000009152020000061101202000001600220200000354d420200000604c4202
  | 7, 8 => 0x360812030000000002100000003641420200000000000010000001812202000003041220200000460062020000000000004000000000000000000460c12020000000084104000000000000400000039002020000000080100000000380a202000000180a20200000000c410300000000c01030000004904202000000184020300000000000010000030416202000000000000400000460c1202000000000000400000610c12020000045481202000000001610000000460d520200000430162020000000144103000004600e202
  | 7, 9 => 0x10000000000001000000000610000000000000010000000000001000004110c202000006108120200000000c0100000000000e100000006108120300000000000040000036414202000000000000000000000c8100000000381220200000000000040000001812202000000008110300000000000040000000000001000001001620200000264402020000000000001000000004010100000610812020000010016202000000008410400000000c8100000000000000400000650c120200000000041030000000000004
  | 7, 10 => 0x400000000c8100000000000000400000000000010000035414202000000191520200000000000010000030515202000000000000000000000000030000000000000000006050c202000000000000000000000c810000000460c120200000000c01030000001840202000004310920200000008c820000000000c8100000001641220200000354d4202000004310420200000064122020000000000004000000000000100000300c820300000008162020000021040203000000000000000000000c81030000000000004
  | 7, 11 => 0x314c42020000000000004000000490c20200000048812020000003881202000000000000400000610812030000063105202000000008410400000000021030000001816202000000281620200000000c01030000000000001000004301620200000000000040000003915202000003641220200000364402020000006406202000004310d2020000000000004000000000000000000610812020000000812202000000080e202000000384020200000460c120200000460c120200000460d5202000000000000400000000c8103
  | 7, 12 => 0x61101202000000000000400000354d420200000460c1202000004510c20200000000c8100000000000610000000164d4202000000000000100000611152020000046002202000000000000400000620d520200000604c9202000000008010000000000000000000000000001000006310120200000310c820300000000000000000000040103000000381620200000000401030000040016202000000281620200000610c1202000006108120200000000000010000061081202000006050c20200000000000000000000000001
  | 7, 13 => 0x500a202000000000410300000460d520200000000c810300000300c820000000000c810000000000c81000000000040101000000000a100000000000a1000000061081202000006110d20200000064122020000041504202000000000000000000431042020000000000004000004010c20200000000c81000000060416202000000600e2020000040104202000000600e202000000000000100000610c120200000000161000000000040103000000001610000000610c120200000300c820300000048162020000000000001
  | 7, 14 => 0xc81000000043014202000000000000400000000841040000026414202000000000000400000650c12020000000000004000001505520200000631152020000000000004000000000000400000000c4103000006109520200000610c1202000000000000400000100c4203000000181220200000000c0100000003041220200000000c8100000003040e20200000460c520200000000401030000000000001000004110c202000000000000000000460c1202000006041620200000000000040000000000004000000000e100
  | 7, 15 => 0x610c120200000610c1202000000690c202000000000000100000000000040000000000001000000004010000000000c8100000004300a20200000000021000000016412202000000000000400000204162020000036081203000000000000000000000000040000041014202000000000000400000610c1202000000008410400000000000010000000040101000000591520200000000000040000003812202000000000a10000000000c010000000008162020000010016202000002644020200000320162000000004814202
  | 7, 16 => 0xc01000000000000001000000000e10300000000000040000000000000000004310d20200000600d520200000000000010000000000004000000490c2020000000000004000004000a202000004010c202000000014010300000000401030000000000000000000381420200000610c1202000000000000100000000c810000000000c8100000004100a2020000060416202000000000a10000000164122020000000000001000000000000000000000000040000000000001000004304020200000000c81000000010104202
  | 7, 17 => 0x40000000000000000000000e1030000000000004000003041620200000460c1202000004110c2020000006881202000000000000100000064d420200000000000040000000000002000000000000200000610c12020000000000001000000000000000000631152020000036081203000006050c20200000000c8100000000000000400000314c420200000049042020000000006100000004000a2020000000000004000000500a20200000631052020000061115202000004310920200000000000040000000000003
  | 7, 18 => 0x4100a20200000610c1202000000600e20200000000000040000000000001000000000000400000000c01000000000040100000000008410400000064122020000004816202000000000000400000038162020000000000001000002650020200000460c120200000000000040000000000000000000000000300000164d420200000000c0100000000000e1000000004900202000000481420200000000000040000000000001000004511520200000000c010000000000c8100000000000000300000000c81000000000000001
  | 7, 19 => 0x401010000035504202000000000000400000320c42030000000014103000004010c202000000000000100000048812020000000000004000001000a202000004510c20200000000c01030000043040202000000640620200000000000000000000000004000000000000300000431042020000000000003000003650020200000460c1202000000690c202000003040a2020000000000004000003550c202000004110c20200000460c120200000000c8100000004300a2020000060416202000006110d2020000000080100
  | 7, 20 => 0xc01030000000000001000004110c202000006050c20200000000061000000000000004000000000e103000000000000400000000041030000000006103000006508120200000430142020000040115202000000000210000000000841040000040104202000000000000400000460c1202000001000a2020000030412202000003641220200000610812020000065002202000006109520200000000000040000006406202000004510c202000001000a2020000004904202000006109520200000000000040000000000001
  | 7, 21 => 0x400000300c820300000000c4103000001005520200000604c920200000064d4202000004010c202000003644020200000100552020000000000001000000004010000000000000040000001814202000004010c2020000043104202000000008410400000000c8100000001641220200000000c8100000000000000400000000000040000004840202000000000a1030000041014202000000080a2020000000000004000000000000100000000c8103000000000a100000000484020200000000000020000063115202
  | 7, 22 => 0x354022020000043104202000000180a20200000310402020000000000004000000690c202000000000000100000000c8103000004300a2020000000000004000006110120200000354d4202000000000000400000610c12020000000000004000004010c202000000381420200000610c12020000000000001000000181420200000008122020000000040101000006110920200000000c010000000320c9200000006108120300000100552020000000000000000000000000300000000c810000000460c12020000000000004
  | 7, 23 => 0x18122020000000000001000000000000400000610c1202000000000000100000000c810000000000061000000000000004000000480a20200000000c010000000000141030000000000004000000490c202000003548120200000000000040000000002100000000380a2020000000000004000004544020200000000061000000016002202000003650020200000000841040000000014103000004310920200000460d5202000000641220200000610d5202000006110d202000003104020200000000c81000000000000001
  | 7, 24 => 0x410300000000000000000000000001000000000000400000000000000000061081202000000000210000000320c020000000000000010000000084104000000381220200000000061000000000084104000000490020200000039002020000060104202000000480a2020000006904202000000000a100000000000a1000000000000001000004110c20200000300c82000000000002100000000000000000000460c12020000036085203000000688120200000000811030000000000003000004010c2020000000000000
  | 7, 25 => 0x400000000000000000000000004000000000000400000610c120200000000c0100000000000e1000000000000004000004310420200000610c12020000006406202000000000000400000000c8103000000000a100000000090c202000004110c20200000000021000000000000004000000001610300000000c810000000460c120200000000c8100000006108120200000610c120200000610812020000000000000000004010c20200000320c02000000000000000000000600e20200000064122020000000000004
  | 7, 26 => 0x6050c20200000000c810000000000c81030000061081202000004010c2020000000000004000004310d202000004540a202000000641220200000068c82000000000000001000000000000100000058142020000000000001000000080a20200000018d52020000032006200000003641220200000068c120200000354c1202000004608120200000000000000000000000001000004010c20200000000000040000000000004000000000a1000000000000001000000000a100000000000000300000000000040000000000001
  | 7, 27 => 0xc81000000001814202000000000000400000000000010000000000001000000000000400000039002020000000000004000006050c202000000491520200000000401010000002816202000000640620200000000c01000000000000001000000000000000000008122020000004840202000000000a100000000384020200000460c120200000314c4202000000090c20200000000000000000063105202000003540e20200000310c8203000000190020200000000000010000006406202000004110c20200000000c4103
  | 7, 28 => 0x400000000000040000041081202000000000000000000460c1202000000000000100000048162020000000000001000000000000400000000c01000000000000000000003608120300000038142020000040016202000000000a1000000000006103000000000000400000164d42020000000016100000000641220200000000161000000000000001000000488120200000000841040000010055202000000090420200000430812020000000000000000000000000400000364402020000026500202000000000e100
  | 7, 29 => 0x161000000061095202000004010c202000000488120200000000000010000000084104000000000000400000460062020000000080100000003040a2020000036412202000004110c2020000032040203000000000000100000000000030000000000004000000001610000000354d420200000000000000000063109202000000000000200000320c420300000610c12020000000006100000000080e202000000000a10300000000c8100000000000000400000604c420200000000c810000000310402020000006406202
  | 7, 30 => 0x100000000841040000061115202000000000a100000006050c202000003041220200000431042020000000014103000000190c202000003050c20200000000c810000000610812030000000000003000000004010100000000801000000000015100000000000000100000610c1202000006010420200000000c8100000000380a20200000000c81000000065081202000004110c202000000008410400000038c820000000000c8100000000000000300000460d520200000000c810000000000021000000000016100
  | 7, 31 => 0x3904202000004110c202000000000610000000460022020000000000000000004600e20200000460c1202000000000000400000460c120200000000141030000040016202000006108120200000610d5202000000381220200000460c1202000000001510000000650c120200000100162020000026440202000000190c2020000030504202000001641220200000610812020000000000004000000000000000000451152020000000000004000000000000400000460d520200000650c120200000354162020000000000004
  | 7, 32 => 0x90c202000000080e20200000000000000000000000001000000001610300000000c8100000000000e1000000043109202000000000e100000000000000400000000c41030000000000004000000000000400000000000010000000000004000000000000100000460812020000000080100000000000000100000631152020000036414202000000180a2020000000081103000003040e2020000005814202000000000000400000068c1202000000008410400000000c8103000004608120200000000000040000000014103
  | 7, 33 => 0x610812020000002816202000000000000000000018022020000043104202000006050c20200000610c1202000000000000400000000000020000000000004000006310520200000009042020000043081202000000000000400000610c12020000026500202000000000000100000000c01000000000000004000004110c2020000043014202000004101420200000000c81030000000000003000004310d202000001005520300000000000000000061109202000006108120200000300c8200000000000a1030000000000000
  | 7, 34 => 0x1000004301620200000460c12020000000014103000003641220200000631092020000006904202000000000a103000000000410300000000401010000001881202000000080e20200000604c4202000006050c202000000000000300000018022020000000000004000006110120200000000000010000000002100000004110c20200000000000040000000000004000000001610000000610812020000000000002000004010c20200000000000040000041081202000000004010300000610d52020000061081203
  | 7, 35 => 0x63101202000006508120200000000c8100000004010c2020000000000004000000000000400000000000010000041016202000003641220200000000c81000000000000004000000000210300000000c8100000004010c2020000000000004000000001610000000038812020000000000002000000188120200000604162020000000000001000004600620200000000801000000016412202000000000a10000000000c0103000004110c202000000000000100000000c8100000000014410300000000c01000000004816202
  | 7, 36 => 0x4000000000000400000305042020000002840203000000500a20200000000161030000000000004000000481620200000000000000000045115202000004301420200000000000010000026414202000006108120200000000c010000000300c820000000000c010300000000000010000000000001000000000410300000000061000000000000004000004600220200000000c81000000000000000000004010c202000000190c2020000035500202000003050c20200000300c820300000068812020000000000000
  | 7, 37 => 0xc81030000036414202000000180e2020000000000004000003040e20200000000c810000000460c520200000018c12020000000000001000004010c2020000006412202000000000410300000000000040000003904202000000500a202000000000e10300000000c810000000000000010000061081203000000000e100000004600e20200000000000010000000144103000000000000000000018c12020000000000004000000000000400000000401010000000000003000006108120200000610d52020000000000001
  | 7, 38 => 0x1610000000000c8103000000001610300000000401000000035440202000000000000400000611092020000000006103000000008110300000000041030000000000004000000180e20200000650022020000000000001000000081620200000610c1202000000481420200000000c81000000000084104000000000000100000264142020000036081203000000000000100000000000010000000000004000000000000400000000000000000000004103000000000000400000000c8103000000000000100000610c1202
  | 7, 39 => 0xe100000000000e1000000000000004000003608120300000604162020000061081202000000000000000000460c1202000000688120200000000000040000000000004000000180220200000460c120200000000c41030000043104202000000000000400000000021000000000000004000004310d202000000480a202000000000a10300000310c8203000004000a202000004110c2020000000040100000004310920200000000061000000000000003000002041620200000000c810000000000141030000000081103
  | 7, 40 => 0xc810000000064122020000000000004000006041620200000064062020000000000004000000000000100000460c12020000043016202000000000000400000000c410300000100162030000000040103000003641220200000069042020000005115202000000004010300000000c0100000000000000400000000000010000001881202000000080e20200000000000010000000000004000000490020200000600c4203000000000000000000000c8100000004010c2020000043014202000000000a1000000000000000
  | 7, 41 => 0x1000000181620200000304162020000063101202000000000000300000064d42020000000004103000004308120200000000000010000000084104000000014410300000601042020000000000000000004010c20200000410162020000000000004000000000e1000000000000001000000000000000000000c810000000460c120200000038812020000000000004000000000000300000000c010000000401042020000041014202000000600e2020000000006100000000000000400000000000010000000000001
  | 7, 42 => 0x3000004110c2020000000002103000004110c2020000000015100000000000210000000000c810000000164d420200000000000040000003816202000004000a20200000000000040000000000001000000181620200000310c820300000000811030000041081202000001000a2020000062115202000000000000400000364122020000000004103000000000000000000000c010300000601042020000046002202000003050c20200000000c8103000000000e100000000000e100000004110c202000003540a202
  | 7, 43 => 0x41504202000003040e202000001010420200000460c520200000000c810000000000021030000000000001000000008010000000049002020000036081203000000001610300000000c0100000000000a10000000000000010000004840202000004510c20200000000000010000043040202000000000000100000000000020000061115202000000000a100000003650020200000018c1202000004304020200000300c820300000354122020000000004103000000000000100000610812020000030504202000004010c202
  | 7, 44 => 0x4110c20200000460c1202000000000e1000000000040101000000000000100000008162020000004814202000000381420200000000c810000000631092020000000000004000000000000000000000000040000061081202000000090c20200000460c120200000264142020000000000003000000000000100000068c12020000036412202000000000a100000000000000400000101042020000036414202000006500220200000000041030000000000004000000180e202000003644020200000000000010000016002202
  | 7, 45 => 0x604c92020000000904202000004010c202000004300a20200000000000000000000000000000000000000100000000000040000061081202000000000000000000300c82030000000000004000002041620200000000c8100000000000000400000000000030000000000000000000000e103000000000000000000000000040000000904202000001505520200000631152020000000000004000000000000400000000c8103000000008110300000000000010000000000001000000000000400000610c12020000046006202
  | 7, 46 => 0x1610000000000c8100000004010c20200000000000000000000000001000000090c202000000190c20200000000000000000000006100
  | 8, 0 => 0x400000000000030000000104102000000000000000000000000040000000000000000000000e100000000000a1000000000081102000000004110200000000000000000000000003000000000000000000000000040000000000003000000000000300000000811020000000100102000000000210000000000021020000000000000000000000000200000000c81000000000114102000000004010300000000c41020000000000000000000000610000000001051020000000002102000000000a103000000010c102
  | 8, 1 => 0x10110200000000161020000000040102000000000610200000000c1102000000001410200000000000040000000000001000000000000200000000c51020000000041102000000000000000000000000040000000000000000000000e10000000000000040000000081103000000000000100000000000000000000000004000000000000100000000161000000000000000000000005410200000000121020000000000004000000000e10200000000000030000000000002000000000000200000000000020000000000000
  | 8, 2 => 0x400000000000030000000000003000000000000000000000d5102000000010c10200000000c4102000000010c1020000000000002000000010c10200000000d41020000000104102000000000a102000000000000100000000d510200000000000000000000055102000000001610000000000141030000000015102000000010c1020000000109102000000000e102000000010d102000000000e10300000000121020000000040102000000000e10200000000161030000000016102000000000610200000000c1102
  | 8, 3 => 0x30000000000000000000010c10200000000161020000000000000000000004010200000001151020000000054102000000000000400000000161020000000000004000000000e10200000000000000000000114102000000001210200000000121020000000000000000000000000300000000811020000000014102000000000000100000000c4103000000000000000000000141030000000114102000000010410200000000161020000000105102000000010410200000000c8103000000000a102000000000a102
  | 8, 4 => 0xc110200000000000000000000000004000000000210200000001001020000000016103000000000000100000000000000000000000000000000010c1020000000002102000000001210200000000c910200000000c01030000000100102000000000000000000000000000000000081102000000010010200000001041020000000000004000000000000400000000000040000000095102000000005410200000000c510200000001041020000000014102000000000a102000000000210200000000161020000000000000
  | 8, 5 => 0x400000000c11020000000000000000000000000300000000c110200000000c9102000000000e10000000000c010000000001151020000000014102000000000000000000000c810000000000000030000000000004000000000e102000000001210200000000000040000000000001000000000000300000000000000000000000003000000000000000000000c8100000000000000100000000000040000000109102000000008110200000000000030000000000000000000008110200000000021030000000000004
  | 8, 6 => 0x610200000000c1102000000010c102000000000610200000000c110200000000000040000000000003000000010410200000000000040000000000004000000008110200000000000000000000000003000000000e102000000010010200000000000000000000000003000000000000000000000401030000000000000000000004010200000000000000000000000003000000010c10200000000c010000000000021020000000000004000000004010200000000c5102000000000000200000000000040000000006102
  | 8, 7 => 0x3000000000a10200000000851020000000115102000000000000100000000551020000000000003000000000e10000000000951020000000000003000000000a10300000000c410300000000d510200000000000010000000000000000000000000200000000000030000000100102000000010d102000000000e102000000000e10300000000000010000000006100000000000e102000000000610300000000c810300000000811030000000100102000000010c102000000008110200000000141020000000000000
  | 8, 8 => 0xc4103000000000610000000000161020000000081102000000000e1030000000040102000000010c1020000000000000000000001210200000000c9102000000010c102000000000e1020000000012102000000000210200000000c110200000000c81030000000002102000000000000400000000000030000000000000000000009510200000000c4102000000000000000000000000000000000006102000000000000400000000c11020000000000000000000000a100000000000a10200000000d41020000000000000
  | 8, 9 => 0x10410200000000000000000000002100000000000000000000000161020000000000000000000000000100000000000000000000000004000000001410300000000541020000000000000000000000000200000000000040000000016102000000000e10000000000000040000000000000000000010510200000000141020000000000000000000000e1020000000002103000000010c1020000000101102000000000000400000000000010000000104102000000004010200000000161020000000000002000000000e102
  | 8, 10 => 0x4000000000e102000000000000400000000000030000000002103000000000a10200000001041020000000000000000000008010000000000061020000000000003000000000a10000000000c110200000000000020000000000003000000001410200000000000030000000000003000000000a100000000010c102000000000000100000000c51020000000000003000000000210000000000000000000000016103000000000000400000000151000000000000004000000000000300000000000020000000000003
  | 8, 11 => 0xa10300000000000000000000000001000000000000100000000000030000000104102000000001410200000000000040000000002102000000000000300000000121020000000085102000000010d1020000000006103000000008110300000000c010000000000811020000000000004000000001210200000000000000000000006102000000010c10200000001091020000000000002000000000000300000000c8100000000000000200000000161020000000002102000000000a10200000000d41020000000000000
  | 8, 12 => 0x10010200000000161000000000081102000000000610300000001041020000000000001000000000000000000000811030000000000000000000000000000000000161020000000000003000000001610000000000c410200000000000040000000000002000000000000100000000000010000000000003000000010c102000000004010300000000c110200000000d41020000000100102000000000000200000000811020000000055102000000008110200000001041020000000000004000000010c102
  | 8, 13 => 0x41102000000000e102000000004010200000000000010000000000003000000008110200000000c41020000000015102000000000000400000000541020000000000000000000000610200000000c1102000000000e10200000000c01000000000000003000000000210200000000000000000000100102000000000e1020000000006102000000000000400000000c01030000000016102000000000a103000000010010200000000c8100000000000610200000000000000000000000002000000000000100000000c1102
  | 8, 14 => 0xe1020000000109102000000000000000000000000000000000040103000000008110200000000c81030000000000001000000000e1020000000040102000000011510200000000021000000000016102000000000000100000000401020000000000004000000000210200000000000030000000000000000000000000400000000061020000000000002000000000000000000000c110200000000000010000000100102000000000000200000000000000000000016103000000000000000000000c51020000000000004
  | 8, 15 => 0x400000000d5102000000000a1020000000100102000000000610200000000c1102000000000a1020000000000001000000001610200000000000010000000012102000000001510200000000000000000000000003000000000610200000000401020000000000004000000000e10200000000000030000000016102000000000610200000000000000000000101102000000001610300000001041020000000016102000000010d1020000000006102000000000000000000000c1102000000000000000000000c4103
  | 8, 16 => 0x1000000000a1000000000041102000000011410200000001051020000000000003000000000000200000000c0103000000000e1030000000012102000000010410200000000851020000000104102000000001610000000000021000000000000000000000001210200000000000030000000016102000000000210300000000121020000000000000000000000e1020000000014103000000010c102000000010c102000000008110200000000000040000000014102000000000000400000000c81030000000014102
  | 8, 17 => 0x8110300000000000030000000000000000000010010200000000000000000000014102000000000000400000000811020000000000003000000000000300000000c0103000000000000000000000000030000000000000000000001210200000000d51020000000104102000000001610200000000c110200000000000010000000000000000000004010200000000000020000000000003000000001610200000000811020000000000004000000010c1020000000000003000000000a1020000000000000000000000a102
  | 8, 18 => 0x12102000000000e100000000010410200000000851030000000015102000000008110200000000000040000000000000000000000000300000000c010000000000000000000000100102000000000610000000000141020000000054103000000000a103000000008110200000000000010000000081102000000000000200000000000040000000006100000000001410200000000c810000000000161020000000006102000000000000300000000401030000000101102000000000610300000000000040000000002102
  | 8, 19 => 0xc810000000000000040000000006102000000010510200000000c1102000000000610200000000c11020000000000000000000000000000000000c1102000000004010200000000121020000000040102000000000a1020000000000002000000000000400000000000030000000000000000000004010300000000000040000000115102000000000e10000000000000000000000000003000000000000100000000d510200000000c11020000000002102000000000a1020000000000004000000010c1020000000016100
  | 8, 20 => 0x6102000000000000100000000c8103000000000a1020000000000000000000010c102000000000000100000000000040000000000004000000010c1020000000000001000000000000000000000000000000000016103000000000000400000000000000000000000003000000000e10300000000c0100000000000e1020000000100102000000000e1020000000040102000000008510200000000021020000000000000000000000610200000000000000000000104102000000000000300000001141020000000000004
  | 8, 21 => 0xc01000000000000000000000010c102000000000a1020000000040102000000001210200000000c9102000000000000200000000000000000000000002000000000e1030000000000000000000000000100000000c8100000000009510200000001041020000000006100000000000e1020000000000001000000000000000000000c41030000000100102000000000a1020000000000000000000000a1030000000016102000000000000300000001151020000000104102000000008510200000000000000000000000004
  | 8, 22 => 0x10c10200000000811020000000000004000000000000100000000000040000000000002000000000000000000000141020000000002103000000000e1020000000002102000000004010200000000c81000000000002102000000000000000000000000010000000000004000000000a102000000000a1000000000016102000000001610200000000121020000000000003000000000000000000000000010000000000000000000001210200000000021000000000000000000000000000100000000411020000000000002
  | 8, 23 => 0x10d102000000000a100000000000000400000000000030000000012102000000001510200000000121020000000000000000000000210200000000141030000000000000000000000000400000001091020000000002100000000000000000000000000000000000104102000000001410200000000c01030000000000002000000000000300000000141020000000016102000000010410200000000061020000000101102000000010c10200000000000030000000006102000000008110200000000000000000000012102
  | 8, 24 => 0x12102000000000e10200000000c91020000000000004000000000000100000000d4102000000000e10200000000c410300000000061030000000014102000000005510200000000951020000000006103000000008110300000000551020000000000000000000001610000000000c11020000000000000000000001210200000000000040000000000004000000000610200000000c11020000000000004000000011510200000000d5102
  | 9, 0 => 0x30000000000002000000000000200000000000020000000000002000000000000200000000000000000000000003000000000000200000000000020000000000000000000000000000000000000020000000000002000000000000200000000000030000000000002000000000000000000000000020000000000002000000000000200000000000020000000000002000000000000300000000000030000000000002000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 35 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 477 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 477 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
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
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1271 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1264 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1271 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624)))))) (range_split (range_split (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784)))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))))) (range_split (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 (range_split z7_1248 z7_1264)))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 573 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 573 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920929929870366843286407086080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100706__k11_aux

theorem PEqualNP.Outside.V_meta_100706__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929929870366843286407086080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929929870366843286407086080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100706__k11_aux.upper, PEqualNP.Outside.V_meta_100706__k11_aux.lower⟩
