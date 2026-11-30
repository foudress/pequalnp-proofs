import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100574__k11_aux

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

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffccff00ffccff00cc000000cc000000ffccff00ffccff00cc000000cc000000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffaaaa0000aaaa000000000000ffffffffaaaa0000aaaa000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffeeff00ffeeff00cc000000cc000000ffeeff00ffeeff00cc000000cc000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffaaaa0000fafaf0f000000000ffffffffaaaa0000fafaf0f000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffeeee0000aaaa000000000000ffffffffeeee0000aaaa000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaaff00aaaa000000000000ffffffffffaaff00aaaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffccff00cc000000cc000000ffffffffffccff00cc000000cc000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffeeee0000fafaf0f000000000ffffffffeeee0000fafaf0f000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffeeff00eeaa0000cc000000ffffffffffeeff00eeaa0000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffaaff00fafaf0f000000000ffffffffffaaff00fafaf0f000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffccff00fcf0f0f0cc000000ffffffffffccff00fcf0f0f0cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffeeff00fefaf0f0cc000000ffffffffffeeff00fefaf0f0cc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_90
def pairsG : List (Nat × Nat) := [(8, 72), (10, 26), (10, 74), (18, 26), (18, 82), (24, 26), (24, 88), (64, 72), (66, 74), (66, 82), (80, 82), (80, 88)]
def r1sG : List Nat := [8, 10, 10, 18, 18, 24, 24, 64, 66, 66, 80, 80]
def r2sG : List Nat := [72, 26, 74, 26, 82, 26, 88, 72, 74, 82, 82, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72611024476744]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x88f034cb
  | 4, 0 => 0x7723a8c5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505000000000000050500008080808000000000808080940014000000000014001402020000000000000202000050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 91 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_90 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_90 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_90 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_90 roots_90 goal_90 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_90 goal_90 := by
    have h0 : isConstB dom_90 goal_90 = false := by decide +kernel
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

end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 5 := S_90.noCircuit

def isoMv_113 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_113 : Lower dom_113 roots_113 goal_113 5 :=
  lower_iso isoMv_113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90

namespace S_91
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (24, 26), (24, 88), (25, 27), (25, 89), (64, 72), (65, 73), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (80, 81), (80, 82), (80, 88)]
def r1sG : List Nat := [8, 9, 10, 10, 11, 11, 17, 18, 18, 19, 19, 24, 24, 25, 25, 64, 65, 65, 66, 66, 67, 67, 80, 80, 80]
def r2sG : List Nat := [72, 73, 26, 74, 27, 75, 81, 26, 82, 27, 83, 26, 88, 27, 89, 72, 73, 81, 74, 82, 75, 83, 81, 82, 88]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [73714847783496, 27570742642714, 73774839515217, 88042959346258, 20939094968346, 72611037663560]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb7d340
  | 5, 0 => 0xfc00b314f47f0e32c662b21d7e8536526d99fa224abce66939366dbb
  | 6, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0ff0f0000000000000f0f0000a0a0a0a000000000a0a0a0a30303030000000003030303f000f00000000000f000f00e0e0000000000000e0e0000c0c0c0c000000000c0c0c0cf0f0f0f0000000000000000
  | 0, 1 => 0xf0a0f0a000000000f0a0f0ac0c0000000000000c0c0000e0e0e0e000000000e0e0e0e0000f0f0000000000000f0f00f000f00000000000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x6c310563b50563a105315905615805763155635405
  | 6, 0, 0 => 0x631505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffff01ff0066cce5c3f843003c1f8019f00780f79ff8000
  | 0, 1 => 0x337e7f0003c00fd9ff87f007fff87c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x154a7a9ff50e6cce543d0438afd5fba9bf51785f79ffd56b
  | 0, 1 => 0x177feff5417ca3fdbff82b0056ea0540
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfdae4085
  | 5, 0 => 0xdbfcdf458281f2797083f37a314a379c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 7 := S_91.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300030003000300030, 32, 36)] (by decide +kernel) (by decide +kernel) low_113

def isoMv_115 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_115 : Lower dom_115 roots_115 goal_115 7 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91

def isoMv_121 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

def isoMv_122 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 32, 36)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (17, 49), (17, 81), (18, 26), (18, 82), (19, 27), (19, 51), (19, 83), (24, 26), (24, 88), (25, 27), (25, 57), (25, 89), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 49), (48, 112), (50, 51), (50, 58), (50, 114), (56, 57), (56, 58), (56, 120), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (80, 81), (80, 82), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 9, 10, 10, 11, 11, 17, 17, 18, 18, 19, 19, 19, 24, 24, 25, 25, 25, 32, 33, 33, 34, 35, 35, 40, 41, 41, 42, 42, 43, 43, 48, 48, 50, 50, 50, 56, 56, 56, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 80, 80, 80, 80]
def r2sG : List Nat := [72, 73, 26, 74, 27, 75, 49, 81, 26, 82, 27, 51, 83, 26, 88, 27, 57, 89, 96, 49, 97, 98, 51, 99, 104, 57, 105, 58, 106, 59, 107, 49, 112, 51, 58, 114, 57, 58, 120, 72, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 81, 82, 88, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [73852286736968, 55058533277745, 27570742642714, 21076533927985, 73749608089681, 72748476617032, 73852284785248]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 14
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x915b45d
  | 6, 0 => 0xfa492156dd4895a6a500a0ad9662dc6192d30b518c6510fe8922bc2b71a78fe45b96ae20435caf9d3cf7e42b38bbc3041f046dd31506a270
  | 7, 0 => 0xd717d1f4cd1a0691c8bc1351a8c1c4c790717f2f60128e283f074be33a0d165434901c96344d270620203355
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000f0f00000f0f00000f0f00000f0ff0f0f0f0f0f0f0f00000000000000000000000000000000f0f0f0f0f0f0f0ff0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00c0c00000c0c00000c0c00000c0c0000a0a00000a0a00000a0a00000a0a0000
  | 0, 1 => 0xf0f00000f0f00000000000000000000e0e00000e0e00000e0e00000e0e0000505000005050000050500000505000050505050505050505050505050505053030303030303030303030303030303c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f00000f0f00000f0f00000f0f0000
  | 0, 2 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0ae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f00000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4188205
  | 6, 0, 0 => 0x1a041015870128ef618949315883408eb600c410154623acc56189ca3958681016561a04a695883128e661a04c59586812925620d0209d86209cc56
  | 7, 0, 0 => 0x20d0251d803128e62b0e08128e5700d0209cac39a04a395c68149472b8d028a8e571a04a395ee340947315c83409472b806811d656
  | 8, 0, 0 => 0x68128e56
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38019b6e73c83ff807ffc003ffffe00000000000007fffffffff0001fffff00000000707f03e03f00003800007c000000000039cc0
  | 0, 1 => 0xf00000000000000000e00039fc0f001fe00018c03c71ff9924630df03fc61c7f830c3f00e78e01f3c0ffe01fffe73ffc007f8003ffc0
  | 0, 2 => 0xfe39ff9b6fffc83fe0e7efb9ffefffe39e3807cf3fffff8003ffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e384b9b6e73c82db8055b4002bffff2556d94aac00036aa49ad548925fffff42101092f47f03e53f2480b8a102fc5050412a24b9cd0
  | 0, 1 => 0xf4912400094a00d243eaa4bbfd4e081b420018c13871ed1924630dd03f461c7d030cbf02e78e0bf3c1f7e4bdffe73efd247faa4bffd4
  | 0, 2 => 0xfeb9ffbb6fffd8ffe3efefbbffeffffbdf7dbfefffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 16
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdd80ccfcad6778dd73e2cc29
  | 6, 0 => 0xf6b30a33b82792ccae29c769936c464f89d1859f84574ada7a82c5b960d528e860bf5d704819b5bd439962c13abcca7a15e7169a10c68f3a06381e05012ff42d
  | 7, 0 => 0x9c90aff18dcd670d8048d79660d528e84e9cd5044b992bdd41e4e9c039f6e67131d42deb2a4cf9df2748436a17019fdc11d9147d0d8d18330d6fd83d05e26ce301e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100002004020084201
  | 6, 0 => 0xc00121010002840400801010021040400000000000000000000010020040000000030000000c0000002000184080000002000000000006101
  | 7, 0 => 0x1000000000000000000000040000001000000000000001000000040000001000000040000001000000040000002000000040000001000000040000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 32, 36)] (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 36), (6, 38), (8, 72), (10, 26), (10, 74), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (18, 26), (18, 82), (20, 52), (22, 30), (22, 54), (22, 86), (24, 26), (24, 88), (28, 30), (28, 60), (28, 92), (32, 36), (32, 96), (34, 38), (34, 98), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 52), (48, 112), (50, 54), (50, 58), (50, 114), (56, 58), (56, 60), (56, 120), (64, 72), (64, 96), (66, 74), (66, 82), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [4, 6, 8, 10, 10, 12, 12, 14, 14, 14, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 28, 32, 32, 34, 34, 40, 40, 42, 42, 42, 48, 48, 50, 50, 50, 56, 56, 56, 64, 64, 66, 66, 66, 68, 68, 70, 70, 70, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [36, 38, 72, 26, 74, 44, 76, 30, 46, 78, 26, 82, 52, 30, 54, 86, 26, 88, 30, 60, 92, 36, 96, 38, 98, 44, 104, 46, 58, 106, 52, 112, 54, 58, 114, 58, 60, 120, 72, 96, 74, 82, 98, 76, 100, 78, 86, 102, 82, 88, 112, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [92479610296904, 77146442179680, 77180936791136, 72748530802248, 77147043160136, 77060539828306]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc5f5ba4fad02e7699503944013f44d4c
  | 6, 0 => 0xfb022fcee20f5ce8dfd3f7a5d37497c94900c2cb31348069
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a044455554444555544445555444455556aaaaaaaaaaaaaaa800000000000000000000000000000005555555555555555aaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402828282828282828282828282828282844440000444400004444000044440000
  | 0, 1 => 0x2222222222222222222222222222222311111111111111111111111111111112aaa80002aaa80002aaa80002aaa800000550055005500550055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x310855327055321655432105
  | 6, 0, 0 => 0x391a8563927a5603210553921b5643921a63921056
  | 7, 0, 0 => 0x3921a56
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
  | 0, 0 => 0xffff000073cf8fffff8ffff13ffffff00000000000003fffffffff0000ffff800000000383e1f03fce3e0000073cf8c000070000ec00
  | 0, 1 => 0xfc63e319fc41940e7073980ef9afc00ff007ff003fffc7c1e0fc03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffd7bffbefdf6bdf0effa1377ffff92954a29500001b5aad75ab9252ffffa1448d2297a3e1f27fce3e0452af3cf8c9420f1005ec88
  | 0, 1 => 0xd863c319e841949e70f3985ef9afd08ff407ff222dd685c1e0d803
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x350eb423
  | 5, 0 => 0x94d04b526a1b29a242baf86c1fb9fb61
  | 6, 0 => 0xc9dcc0d177c76deb54c670e014e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0x80101000008010080101
  | 6, 0 => 0x1000000000100001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 39), (8, 72), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (17, 49), (17, 81), (18, 26), (18, 82), (19, 27), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (24, 88), (25, 27), (25, 57), (25, 89), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 36), (32, 96), (33, 37), (33, 49), (33, 97), (34, 38), (34, 98), (35, 39), (35, 51), (35, 99), (40, 44), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 49), (48, 52), (48, 112), (50, 51), (50, 54), (50, 58), (50, 114), (56, 57), (56, 58), (56, 60), (56, 120), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 81), (80, 82), (80, 88), (80, 112), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 17, 17, 18, 18, 19, 19, 19, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 50, 50, 50, 50, 56, 56, 56, 56, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 80, 80, 84, 84, 84, 84]
def r2sG : List Nat := [36, 37, 38, 39, 72, 73, 26, 74, 27, 75, 44, 76, 45, 77, 30, 46, 78, 31, 47, 79, 49, 81, 26, 82, 27, 51, 83, 52, 53, 85, 30, 54, 86, 31, 55, 87, 26, 88, 27, 57, 89, 30, 60, 92, 31, 61, 93, 36, 96, 37, 49, 97, 38, 98, 39, 51, 99, 44, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 49, 52, 112, 51, 54, 58, 114, 57, 58, 60, 120, 72, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 76, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 81, 82, 88, 112, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [78130141272648, 55075780240433, 92574666344530, 45204784945713, 31986036527642, 92484473538641, 21076601283633, 78250849755208, 61878085100640, 92458249242706, 27570810014746, 24250581862682, 92458603077713, 55281247215698, 78190133004369, 55280915260512, 25354388523546, 27672727921713, 92458605228369]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 24
  | 7 => 385
  | 8 => 347
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xff57df3bf6dc4931f5d78a13f29c8539ebc22e38c3e4c69dc21e7c98b1c02771a9a59060a964c70aa4eddb9c9a4de64993dff54688412aec789afcba6be3239f68e2aa99672b6edb561d88853701c37129849af9192c10360d2693ac03aa6b8f
  | 7, 0 => 0x2b743f682abb391d2aacedf72a6230c029ffda8d2891e9e227fd4f1127bddf1d279510072763609f267a268c2525f79c24ee0a3e24b2ba81244f18fe23263a2321f97daf216f511920a24590208cfc251f951b0b1ef904a91ee4a5a61ee360721e4bb9171d1043301caf01861cadccc41c1b4f211bf686361bb123a61ab62af8185335d2175e0d3116e688bb165ad6cc150e0c8d1455064214415da4132f3bae12b5d2ba122b430411cf74ed113ef713113932e00eda3acc0c451f2e0c33e2950bb16cc90b4e8696098f4acd08ff05a508b20ca8088a594708860e510854b33405b0d54a05566afd04a42a3504149159034829b802869e5901c1d4af00c27d4b
  | 7, 1 => 0x5b31c2cf5a68e39e5a25d20559ddbbe259b8f2f7572a366257105f8756b5173b55cf124055a24069552079f25462dc1652052695517d032a4dcfdff64daf51624d9dd3c94d9b1f0e4d5727714d2560234cafc42b4c37c6724ba1a81c4a80849f4a77870c49f64f564973d98a493c112548471d164819e61146171ff545b375a54546a41044b8bfaf446036eb4318d7be41d4464440adb8bf4080d43740490b1a3ed3e4373e5784fc3e466f023d306db33d1c2b093b8dcaae3af7f12a3878e26b3862d51737dc43873734ec333652973f36269e4a33153461328181fc327d376f325712c72f4d42ca2f3605002ea2529b2e7661542e31ebd12c6d3bcb2c46766c
  | 7, 2 => 0x82649a2081e2ca167f570ff07e1cc0b37d2b15527c4bf31e7c049b887bce67de7b22469479fb20ad79f31e1879945916795538f8788f0fd977cd98d3775bb92977475998770b5dba76f2570575a999bc757b23f474ffc07c742aaa0b713c407e70ec57cc708c04e0706e71057043eebd6e93a4626e6c0d696d6ce8176c64bf5c6c1d2efc6b7f01cc6b68de716b12ba756af397156ac05b686a40c5b76a2fa88c6937a9b76931d89668f996fa68252d816810395f67c2474e67be2113675cdf6967429e4466c92d046525cd6064e7d4c56403b65763f7f807620cbce16200f118610723525fbbea705f02e4255ea905645e0501665c539b3d5be1c1aa5bc1c96e
  | 7, 3 => 0xac5bd2c7ac124d99abb50135aae116caa92d13a9a8b2df49a830697da7ad766ba7158c16a6f44557a6d67604a4e76e44a4d3afe8a4baddcea48b99c5a401d783a378b4b9a2d4b0bba1d567b1a048c0149f73db939f059b0d9ef5815a9e176ecb9e0b91d79b7673659afabf3e9ab5ef7f9a53094c9a4de6499a383f6a99a42e6b98d1428798018b669736c0d697258909971b8fdd96ec295d94eca32393fd4e349334d6a1926ace639248a4349113a2ba9110daea8f4736618f0e14ce8ef542b48e0bc07a8d44168d8d32f1478d31ab898c0fcc978b1613538ab0e49f8a4cadd0893ffff388c2b6ca88ba372486d5f178860989d78550838c84948c6383273451
  | 7, 4 => 0xd43ee6d4d40d082cd39c51fed3462c4fd28a48fcd275bea4d240b5b8d202a09ccf426a46cf007eb0cdd1fc9ccd2dcdf1cc88d239cbbc089fcb214f4fcad6874bcac3a190ca7772ebca4f3315c91b24fdc8ec387fc77d6521c6e1bd74c6b2796bc67ed741c537b917c3e25d53c3e1446ec33cedbcc30144a4c2e14f3fc2c02331c22a08b0c18604b2c057779fbf6b2baebdef8dbabda6d551bb1884c3ba286b0cb966b376b94cd0e8b89a4bd5b87582eab77241e9b5a174f8b56e394bb55bb435b3dd09e5b3269d65b2050e1db11c225ab0c05a58b091e1daaf95b2a8af7d8e39af78afc3af5c0aa0af476e04aef9a38eae999dc1adf88a58acd84cc7acbd1471
  | 7, 5 => 0xff487173ff3887e2fdd53a3afd9c6aa0fce2295cfc6db308fc5b0708fbcc198dfb9fd784fb694212fb0291e7faa06856fa6d2ca9f9bce6f2f9477ba4f860be5ef84907b6f6be1b59f59009adf494a606f3a93316f0b3f493efeb3a30eede8f1bedb1d2a7eda63b9ded828e9eed4a3ecaecf1a046ec0c0acfebbaf719eba62559eab159a1ea1e3f88e9d2a346e9a35f3de98a8d23e776c717e6d22a40e65905a8e5d3c32de592816be563cd62e500e72fe1c44444e0f8803fe03b31cce01c9ac7df9af509df90994cde50faa1dde397fcdd1950dedc420a23dbef145fdbbbd8b2dac56bb6d8785c40d796074cd74b9fccd7244ef1d71006a7d682427ad44b26c6
  | 7, 6 => 0xffec7571
  | 8, 0 => 0x2b7606152b61d0852b1fd4852adb030f2a4383fa2a23fcd82a134ad9299e18fb28d33cda27b71d74277001772629e4ba25050bbd23d66c0123d4433c22643afd224ab55921fceae321b1134020d44a151f598dcd1cf51ab41cad04911bfa5e071bf02e491b7a5e6c1b5611741afe2ed51a8a871e191da05119056fde18d249fc188644d0182316f1179e92531526407d1519c45213e03d4013b9b2991398ef5013741cbf127e084312034bf411aa665d1134d98b10cf47f7100673930fd78a7a0dcb36fc0d7d6c860bfe0a830b907baf0a944c7d0a7c280e0a6e173a0a39349c07d6e69c072f7f9a06313f6303c5ab7202c61e3b029f3d03021425eb01dbcf08
  | 8, 1 => 0x4f18fda44ef8d9b44ee79c974dc8e0544d4d1ae64c5ed48b4a80849f49c07744488128734875c714485d335648262bfc47aa86504763d5124747e7a84729fcca467d24f3465f838144cc331244a1f9124464ac9d426ce2424210a9cf41f8ce144162137641579f7d4129e34b404bf1993fa2db913f565a033f3c68383ed3e4373ea9d6383e70b6583bef7fd43b772aa23b5e58883ac240543ab90383399a377a3878e26b37839df33740a3f83665029135a915c73532c137351f28e7340a2dc333fa8a6f3380ffa732624d2e326090e2321af59831f62cad31e4c1ee31a90883316461b030ef0df92ecb0af82e8161812de250752dc2dfc42d85324f2d5db3a8
  | 8, 2 => 0x7be06ce07b71e4607b6994847b34b1e67a915ed17a4a86af79eed83c79eac4a4789c2ad67718055976f5200b7656ba3b75a33844756a51b37546e97a75460ab473f2d57473d65445739aba4d72f0848b7168e670712eded36fbcfbd86def1a866db13d6a6c3fb0cc6c2af9786a9ca6ba67c3833566a83bea66a00faf65ac0cb865a3f96a6388f31c61c4ca0960de9ed75f8fb3395ed814615ec4e5225e6fdd7c5e46c38d5e10b92b5d85382e5d2be6265d2251fb5d220a4f5cf92bd15bc117205a85d80d5a7855765a3189ca58afec955843cc145759a0dd56cab36256bc14ea55802c59551bf51d54e7127f53af9a6d5287781551e8ca4850af687a4f3dc68f
  | 8, 3 => 0xb523ad4db4b78cccb2716118b1b9b89cafb0ccd5ac857047abb18747aba938e9aba72f48aaf8f363aaab0016a9167427a8adeb37a87d0737a7325707a6cdad9ba3bc95ada2856c09a22ad984a01ea3699fb759849f7083209c702a6a9c5450049b47a4ef9ae477109a1ae87b99f3538199eba47299e605dd98a02c339856c76d976cea5a973ed5bb971b78fa971a6f75943c37c093ef512a92586433916cbbed9016997d8f7e85b78f0439188d8d8c8c8cf5db518bf9ac1f8af104c38a4cadd088e39233878f7c00869920c386870b918679d8ee84554d618379858d82912c5380f8674380bf2f2980761e008059a2527eb1fcf27cc8d37b7c5139427c35fc25
  | 8, 4 => 0xec02065ceada512ae9699c09e86d6cd7e7b46f4be7484ecae5439b84e4ee52bee43e99c8e3e7eb29e3db6be9e11b01c6dffc3c88dfed4645df7e4a35deea97d0dd32efe1dd2676c2db1011a3d8bf007fd7dd553cd7a8729ed7575791d74a8cf3d7244ef1d66298f4d5489e97d4289873d4029aa7d2e7ae7fd00e7b05cf7e006acdd866edcd75390ecb9ed109cb078035caada87dca6f605dca247a61c8b37184c749d4ecc6ff1725c4fea445c4c3a943c35c2706c2935bcdc267a10bc25b793ec24ca125c217ba22c2054b3fc1c7c6d9bea0b357be388ac1bd0b56b6ba5dd02cb9c254c7b917cd8fb8a6039ab89cf869b7bcff6cb6d8d75bb63c66bbb54ee1f2
  | 8, 5 => 0xff8a339aff59cf87fe1aa226fe02d276fde618fefcfd74c7fbd7cab9faea3f8cfa3b72c5fa0434e2f889789af7705476f65f652af5d284e5f54c801ef52ca743f4d26aa8f4a87c20f2355aabf21c8b79f1551f9cf0ca0198f0c94cbff09436ceee4e9137ee43f5cfed4cb68c
  | 9, 0 => 0xf4ea3e47ebbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eaa83b7faaa179779a11191f490a7af9c904481bd7be7163e6e80cff66aa615614328eb013f2081f13dd5d1c136c21e2330be63352efa42272a92cbe4120d0f3e0a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaa0000aaaa0000aaaa0000aaaa00003333ffff3333ffff3333ffff3333ffff
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ffccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000ffff0000ffffaaaa8888aaaa8888aaaa8888aaaa8888fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0cccc0000cccc0000cccc0000cccc0000
  | 0, 2 => 0xeeee0000eeee0000eeee0000eeee0000ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc3333333333333333ffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0000ffffffffff00ff00f0f0f0f0f000f000cccc3333cccc3333cccc3333cccc333300000000000000000f0f0f0f0f0f0f0f
  | 0, 3 => 0xaaaaffffaaaaffffaaaaffffaaaaffffccccffffccccffffccccffffccccffffcccccccccccc0000cccccccccccc00000000ffff0000ffff0000ffff0000ffffffffffffffffffffccccccccccccccccff00ff00ff00ff00ff000000ff000000cccccccccccccccc88888888888888880000ffff0000ffffffff0000ffff0000
  | 0, 4 => 0x33333333333300003333333333330000ffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000cccc8888cccc8888cccc8888cccc8888ffffffffff00ff00ffffffffff00ff005555000055550000555500005555000033333333333333333333333333333333
  | 0, 5 => 0x33330000333300003333000033330000ffffffffff00ff000000000000000000fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000f0f00000f0f00000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000cccccc00cccccc00cccccc00cccccc00
  | 0, 6 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0cccccccccccccccccc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaa00000000f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffffffffffff000000000000000000000000cccc0000cccc0000cccc0000cccc55555555555555555555555555555555
  | 0, 7 => 0xffffccccffffccccffffccccffffcccccccccccccccccccccccc0000cccc0000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffccccccccffffffffcccccccc55554444555544445555444455554444fffffffffff0fff0f0f0f0f0f0f0f0f0fefefefefefefefef0f0f0f0f0f0f0f01111ffff1111ffff1111ffff1111ffff
  | 0, 8 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffffffffffcccc0000cccc0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffccccccccf0f0f0f0c0c0c0c0ccccccccccccccccccccffffccccffffcccccccccccccccc0000000000000000ccccccccccccccccccc0ccc0ccc0ccc0ffffffffeeeeeeeeaaaaaaaaaaaaaaaa
  | 0, 9 => 0x33333300333333003333330033333300ffee0000ffee0000ffee0000ffee0000eeeecccceeeeccccaaaa0000aaaa0000ffffffffffff0000ffffffffffff0000ffeeffeeffeeffeecccccccccccccccc00003333000033330000333300003333ccccffffccccffffccccccccccccccccffff1111ffff1111ffff1111ffff1111
  | 0, 10 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffff0000eeee0000ffff0000eeee0000ffffffffffaaffaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee000000000000000000000000000000003333333333333333fffff0f0fffff0f0fafaf0f0fafaf0f0ffff0000ffff0000ffff0000cccc0000eeee0000eeee0000aaaa0000aaaa0000
  | 0, 11 => 0x55555555555500005555555555550000aaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 0, 12 => 0xff00ff00ff00ff00ff33ff33ff33ff33ffaa0000ffaa0000ffaa0000ffaa000033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff33332222333322223333222233332222ffffff00ffffff00000000000000000033333333333333333333000033330000ffffffff00000000ffffffffffffffff
  | 0, 13 => 0xffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffaa0000ffaa0000fffffff0fffffff0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffffffffff00ff00ff00ff00
  | 0, 14 => 0xfffffffffcfcfcfcf0f0f0f0f0f0f0f0ccccddddccccddddccccddddccccddddffaaffaaffaaffaaffaaffaaffaaffaaffffffffcccc0000ffffffffcccc00000000eeee0000eeee0000eeee0000eeeeaaaaffffaaaaffffaaaaaaaaaaaaaaaa00000f0f00000f0f0f0f0f0f0f0f0f0ffffffffffffff0f0f0f0f0f0f0f0f0f0
  | 0, 15 => 0xfffffcfcfffffcfcf0f0f0f0f0f0f0f0aaaaaaaaaaaaffffaaaaaaaaaaaaffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ffffff00ffffffffffffffccffccccccccccccccccccaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffff0000ffff0000cccc0000cccc0000
  | 1, 0 => 0xffffffffcccccccc000000000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ccccccccccccccccccccc0c0ccccc0c0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0fffafffafffafffaf0f0f0f0f0f0f0f0
  | 1, 1 => 0xccccccccccccccccfffffafafffffafaf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff00ff00ff00ff00ff00cc00cc00cc00cccccc0000cccc0000ccccccccccccccccffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffffffffffffffffff00ffff0000ffff0000
  | 1, 2 => 0xffff0000cccc0000ffff0000cccc00005555555555555555555500005555000055555500555555005555550055555500aaaa0000aaaa0000aaaaaaaaaaaaaaaaffff0000ffff0000ff000000ff00000000000000000000000000ffff0000ffffffffffffffff0000f0f0f0f0f0f00000ccccccccccccccccffffffffffffffff
  | 1, 3 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffff0000ffff0000aaaa0000aaaa0000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000fffffffffffffffffcfcfcfcfcfcfcfcccccccccccccccccc0c0c0c0c0c0c0c0aaaabbbbaaaabbbbaaaabbbbaaaabbbbffffff00ffffff00ffffff00ffffff00
  | 1, 4 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ff00ffffff00ffffff00ffffff00ffffffffccccffffccccccccccccccccccccffffaaaaffffaaaaffffaaaaffffaaaa00000000000000005555555555555555ffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffcc
  | 1, 5 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa
  | 1, 6 => 0xffffffffffffffffffffffffff00ff00ffffffffaaaaaaaaffffffffaaaaaaaaff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccffff0000ff000000ffff0000ff000000
  | 1, 7 => 0xffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000000000ff000000ff000000ff000000ffffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0fffffffffffffffffafafafafafafafa
  | 1, 8 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ff00005555000055550000555500005555ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaa
  | 1, 9 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee11111111111111111111111111111111000000000000000000ff00ff00ff00ffffffffff0000ffffffffffff0000ffff
  | 1, 10 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x504030908016141303120e0d604030901000660403020100066040908010f06605040302080b6040302110d0660503020801076040308011006603020100070660208010f070660403020e0d0c6040309080b06604030a080106603090801070660504030201006
  | 6, 0, 1 => 0x41a0208010660403021719066041803020e0d605040208010f60302080b070661404030908016040217160d066041303020d156
  | 7, 0, 0 => 0x302080d1c0706700040302280d1c06700041303020d2706700042603020e2524700040302230d1c0670022040302080106700041303090e21067001303020120070670005041303020e1f70003021e0d1c07067000504130309080d700041303021d0106700050403020e011c7000003020801070660004130302080b067000403021b0801067
  | 7, 0, 1 => 0x42603020e0d3270003020e1f1c0706700040302170e2a067000403021e0d310670005041303090e3070004130302302f0670013030a0e0d0706700141303020e0d2e700042d032c0e0d06700041303021e01067000413090d200f067000413032b0e0d06700040302171b0d06700041303020e2a2970004260302080d2470013020e010f07067
  | 7, 0, 2 => 0x51303020e010770004130208300f0670004130237160d067000413020e340f067000403360e0d1c067000413030e01100670000040302080b066001404130309080d700041303023530067000413020e163006700042603020e30247000413030234200670003020e301c070670003020e08010706700041303330e0d06700140413030e0d107
  | 7, 0, 3 => 0x50413090e0d0f7000413020d2f0f06700041303020821067000403021d0d1c06700130302280d07067000413020e0b0f067003c041302160d0671404130302350d0680005041303090d20700130302230d0706700041303020e3b067000413033a0e0d06700041303390e0d06700041303020b20067000403020e0d3806700041303090801067
  | 7, 0, 4 => 0x41303091b0d4270004130309410d067000504130302083070005041303020e34700041303020e40067000426020e0d0f24700020e0d0f1c070670004130302300006700043f0309080d0670014041303090e30700042603020d202470003020d201c0706700041303093e0d0670022041302350d067000302170e0d07067000403020e3d1c067
  | 7, 0, 5 => 0x4030e0d101c067000403024608010670004130230200f067000403091e0d1c0670014041303090d20700041303021b450670005041303020d2f70000040309080106600040302080d1c0670005041303020e0b7001303360e0d07067000403020e451c06700041303440e0d067000403020e251c0670004130302430d067000403021e0d1c067
  | 7, 0, 6 => 0x413030221200670005041302080d0f700041303023e2506700041303024b0d06700040302080d4a06700040302490d1c06700044803020e0d067000403020e1f1c067000504130302350d7000413090e010f06700040309080d1c06700050413020e160d7000503020e0d1c07700041303090e470670004130309012006700140413090e0d0f7
  | 7, 0, 7 => 0x14041303090e34700041303520e0d06700050413030230207000403090e301c067000403090e0801067001303021e0d070670004131a020e2506700045103020e0d06700041303021d4706700041303020e50067000403090e1f1c06700041303020d4f06700044e03020e0d067000413020e210f06700041303020e4d067004c0403020801067
  | 7, 0, 8 => 0x5041303020e2170003020e011c070670004130309230d06700043f0302083006700041303020e550670013030e0d10070670005040302080106700041303020e2a54700041303023e300670005041303090e0170004130302012f0670005041303020d00700050413020e300f700041303021b0d547001303020e450706700041303020d53427
  | 7, 0, 9 => 0x4130208010f06700045903020e0d06700041303330d200670004130302580d06700041303021b304270004131a020e300670004130302084706700040309170e0d06700041303570e0d067001303020e1f070670004130302350106700130309080d0706700045603020e0d0670004130309280d067000413020e160106700042603020e01247
  | 7, 0, 10 => 0x40302081f1c06700042603020e0d62700041303020d61067000403021e301c0670060041303090e0d700041303020e5f067000413030a080d06700041303020e5e067000403021e1f1c06700050413020d200f700041303020e5d0670004090e0d0f1c06700041303020e5c06700041303025b0d06700041303090e5a067000403090d201c067
  | 7, 0, 11 => 0x6a046903020e0d70005041303020801700041368020e0d2e700041367020e0d06700041303020100067001404030208010670004030208301c0670004660302080d067000403020e341c0670014041303090e01700041303020d6506700041303640e0d06700041303020d63067001303090e3007067000403020e01310670004130302283d067
  | 7, 0, 12 => 0x4020e160d1c06700046d03020e0d0670005041303023e0d7000413030247200670004021e0d0f1c067001303090d2007067000413036c0e0d06700041303021e0d0670000040208010f06600041303090e0d6b700041303090e3d06700041303091d0d06700050403090e0d1c7000403020d2f1c067000413030a0e30067000403020e0b1c067
  | 7, 0, 13 => 0x43f0302080b06700041303090e25067003c0403020801067000413030e0d71067000413030a0d20067000504131a020e0d700041303091e0d06700041303700e0d067000403026f0e0d067000402080d0f1c067000413036e0e0d0670005043f0302080d7000413020e470f06700040302350d1c0670004130201200f0670013090e0d0f07067
  | 7, 0, 14 => 0x403020d001c0670004020e300f1c06700050403021e0d1c700140403090e0d1c700042603023e0d247000005040302080160004030230201c0670004020e1f0f1c0670004130302490d067000403020e721c0670004130a0e0d0f067001303020830070670004130302283006700000403020100066000403021f201c06700041303090e45067
  | 7, 0, 15 => 0x2603020e0d07247000403020e211c06700041303023e010670004130302083d0670004261a020e0d24700050413020e010f70005040302080d1c7003c040302170d0670004680302080106700041303090e1f0670005041303020e477000403020e0d730670005041303020120700051303090e0d077000403090e011c067001303020d2f07067
  | 7, 1, 0 => 0x50403020e1f1c7000402170e0d0f067000403020e791c067001302080d0f0706700050413030a0e0d70004030208010624700043f03020801067000403020e780106700041303770e0d0670004130302760d06700040302170d200670004750302170e06700041303360e3006700130302350d07067007404030208010670013020e160d07067
  | 7, 1, 1 => 0x1303020d00070670013020e300f07067000403021e011c0670004032b0e0d1c06700041303090e0d6270013030230200706700047c0302080d0670004130302082506700041303021d300670004137b020e0d06700050403020e301c700050403020e0801700041303027a0d06700041303021b014270004131a020e010670004020d200f1c067
  | 7, 1, 2 => 0x1303020e210706700041303800e0d067000413037f0e0d0670004130302081f0670005040302170e0d700041303021e300670005130302080d0770004030208011c067000504130302280d700041303020e7e067000504130302230d700041303080d10067001303090e0107067000426030a0e0d24700041303097d0e06700041303021e1f067
  | 7, 1, 3 => 0x41303020e0d8a70013020d200f070670089042603020e0d700048803020e0d06700041303021b0d877000413020e0d860670004130302850d067000403023e0d1c067000413030a0e01067000504020e0d0f1c700041303023d2006700041303840e0d06700041303020e830670004130309820d06700050403020d201c700041303090e81067
  | 7, 1, 4 => 0x41303090e0b067000413038e0e0d06700041303020e8d067000413021e0d0f0670004130302252006700042603020801067000403021b0d1c42700041a020e0d1c0670005041303360e0d70004130309083006700041303090e3406700051303020e3007700041303020d2f067000413020e0d8c0670005041303028b0d7000413030e3010067
  | 7, 1, 5 => 0x4130e0d100f06700042603090e0d24700051303020d200770004030201201c0670003090e0d1c070670005041303020e3d7000413030d201006700040393020e01067000403020e0d922470005041303021d0d7001303020801070670004130302280106700041303090d2f067000413020e250f06700041303910e0d0670090041303028f0d7
  | 7, 1, 6 => 0x5041303020e9470005041303020e2570004030a0e0d1c067003f0302080d070670005041303021e0d7001303023e0d07067000413020e1f0f06700041309080d0f067000513020e0d0f077000403021e080d0670004020e010f1c06700041303020e7206700041303120e0d06700041303021f200670004130309350d067000403020e471c067
  | 7, 1, 7 => 0x413090e300f06700040302080d9e0670022141303090e0d7000403020e0d9d9c7000413039b9a0d06700041303020e990670004980302080106700049703020e0106700041303020e960670004130309302006700041303020e95067001303021b0d0742700131a020e0d070670004130302083406700041303360e010670005041303020e457
  | 7, 1, 8 => 0x41303090d00067
  | 8, 0, 0 => 0x4130302370d20068000413750302370e068001303020e0d07064280004130302080d0624800043f130302080d06800041303020e780d068000005041303020e30700041303020e3020068007404130302080d06800000413020d200f067003c04130302370d068004c041303020e0106800041303020e0d4a068003c041303020e30068000413680302080d068000403020e1f0d1c068
  | 8, 0, 1 => 0x413030208010670005041303020e0106800041303020e0d06328003c041303020d200680004261303090e0d068000514041303020e0d800041303020e0da20680014041303020e340680005041303020e080d80004136803020e300680004a11303020e0d06800041302370e0d0f0680090041303020e0d06800041303020e0d920680013a003020e0d07068009f041303020e0d068
  | 8, 0, 2 => 0x41303022a0d200680004137503020e2a0680004130302080d1c0680000050413020e0d0f70004a313020e0d0f068000005041303020d20700000403090e0d1c06700041303020e30062481404136803020e0d0690004a31303020d2006800041303021e0d1c06800043f1303020e3006800041303020e0d0629800041303020e0d9d068003c0413020e0d0f06800047503020e0d1c068
  | 8, 0, 3 => 0x4aa1303020e0d068006a05041303020e0d800041303020e0da90680004a81303020e0d0680004130302a70e0d06800a6041303020e0d068004c0403020e0d1c0680004a503020e0d1c0680004130302a40e0d0680000043f0302080d067000504130302370e0d8000413020e2a0d0f0680004136803020d200680000041303023e0d067000498130302280d0680022041368020e0d068
  | 8, 0, 4 => 0x4261303020e25068000504136903020e0d80014041303020e01068000413020e0d0f0624800041303020e301c06800041303020e08010680004136603020e0d0680004130302ac0e0d06800043f13020e0d0f06800ab041303020e0d06800053c041303020e0d800041303020d20062480060041303020e0d0680000041303021b0d42700043f1303020d2006800041303020e1f1c068
  | 8, 0, 5 => 0x504136803020e0d800050403020e0d1c0680005041303020e2a0d8000004130302012006700001303090e0d07067000413af03020e0d06800041303020e0d06ae800041303091b0e0d06800000403021e0d1c06700137503020e0d07068000426130302080d0680005041303020e0d20800000004030208010660004981303090e0d068000504a31303020e0d800ad05041303020e0d8
  | 8, 0, 6 => 0x4b31303020e0d06800041303020e450d0680004981303020e3d06800041303020d201c06800041303020e0d06b280004130302170e0d06800b1041303020e0d06800041303090e0d100680022041303090e0d0680004130393020e0d06800041303020e0d6b06800041303020d202f068004c042603020e0d06800000413020e010f067000413b003020e0d0680000040302080d1c067
  | 8, 0, 7 => 0x403020e080106700b7041303020e0d06800043f1303020e0b068000413a003090e0d068003c041303020e0106800041303092c0e0d06800000403020e1f1c06700041303090e0d06428000413020e0d0f1c06800b6041303090e0d06800b5041303020e0d0680005041303020e0d2480004261303020e3006800000413030a0e0d06700041303020e0db40680005043f1303020e0d8
  | 8, 0, 8 => 0x4130302230d06700b9041303090e0d0680004261303020d2006800140403020e0d1c068000403020e080d1c068000498130302080d0680004139703020e0d06800041303020e0d062e8004c041303020e47068000005041303020e01700041303020e012006800041303020e1f0d068000413680302350d068000403021e0e0d1c06800041303b8090e0d06800000403020e301c067
  | 8, 0, 9 => 0x4020e0d0f1c067002204130302080d06800000403020d201c06700bc041303020e0d0680000040302170e0d067000413bb03020e0d06800ba041303020e0d0680004130302ac080d0680005041303020e0d1c800042613020e0d0f0680000130302080d070670004136803020e01068000004130302280d06700051303020e0d0706800041303020e0d5306800041303021b080d068
  | 8, 0, 10 => 0x22041303020e30068000504261303020e0d8003c0403020e0d1c06800041303020e460d0680000041303360e0d0670004137c03020e0d0680004130302371b0d06800001303020e300706700041303020e0d0654800040302370e0d1c06800041303021b0e3006800b604130302080d0680004981303020e3006800041303020e010624800041303020e0dbd06800043f1303020e01068
  | 8, 0, 11 => 0x41303020e0dc1068000413a503020e0d0680000050403020e0d1c7000403020e0d201c068009005041303020e0d80004981303020d200680004a303020e0d1c06800c0041303020e0d0680005041303020e8f0d8003c041303021b0d068001303020e080d0706800041303020e0d06628000413bf03020e0d0680004130302370e2a06800041303020e0d06be80004137503090e0d068
  | 8, 0, 12 => 0x413039b090e0d06800c3041303020e0d0680004c21303020e0d068004c041303090e0d0680022041303020d20068000013020e0d0f0706700046803020e0d1c068000413021b0e0d0f068000403020e0d1c31068000403020e2a0d1c06800001303020d2007067000413a003020e3006800041303021b0d2006800041303020e011c06800041303020e30064280000041303021d0d067
  | 8, 0, 13 => 0x413750302080d068006005041303020e0d800c6041303020e0d06800000413030e0d10067004c041303021d0d068000504981303020e0d80004261303020e0106800b60413020e0d0f06800041303020e0dc506800041303020e0dc40680000041303020e4506700b6041303020d20068000403020e0d1c0624800043f03020e0d1c06800130302370e0d070680000041303021e0d067
  | 8, 0, 14 => 0x41303021e0e0d06800042603020e0d0624800136803020e0d07068000522041303020e0d8000413030246080d068001303020e2a0d07068000403020e0d1c069c80000041303020e1f067000004130309080d0670005041303090e0d0680000051303020e0d077000413c703020e0d06800000403020e011c067001303020e0d200706800a31303020e0d070680005041303021b0e0d8
  | 8, 0, 15 => 0x14041303090e0d06800041303090e080d0680004981303020e0106800b505041303020e0d800041303020e0dca06800050413a003020e0d80000041303090e3006700041303020e0dc9068001303020e0d0706248000413021b0e160d068003f1303020e0d0706800c80403020e0d1c068004c04130302080d0680005041303020e0d4280005b6041303020e0d800041303090e9a0d068
  | 8, 1, 0 => 0x413030a0e0d0624800000413090e0d0f067006a041303020e0d068001303020e0d1c070680022041303020e010680000041303090d20067000504130302080d0680004137503020d200680004030237170e0d068004c041303020e3006800042603020e0d1c06800001303020e01070670022041375020e0d06800041303021b0e010680022141303020e0d06800041303020e0d9e068
  | 8, 1, 1 => 0x413030208300670005041303020e30068004c041303020d20068000413a003020e0106800ad041303020e0d0680004261303023e0d0680004136903020e0d0680004130309370e0d068000403020e0d9d1c06800041303020e010642800041303020d2006be800cc041303020e0d0680004cb1303020e0d06800042d1303090e0d0680004a3130302230d0680004261303020e0d248
  | 8, 1, 2 => 0x41303090e2a0d068000403021b0e0d1c0680074041303020e0d06800049803020e0d1c068000005041303090e0d700041303090e0d2006800261303020e0d07068001404130302080d0680000041303020d2f0670004a31303090e0d068000413cd03090e0d068000426131a020e0d068000504137503020e0d80089041303020e0d068003c041303090e0d068004c0413020e0d0f068
  | 8, 1, 3 => 0xb60403020e0d1c068000413030237080d06800041303090e0d0624800043f1303090e0d0680014041303020e3006800041303020e083006800054c041303020e0d800220403020e0d1c0680000041302080d0f06700041303020e0d0687800050413020e0d0f068000004130302350d0670005041303020d200680004136803090e0d0680000042603020e0d247000003020e0d1c07067
  | 8, 1, 4 => 0x981303020e0d070680000041303090e010670004ce1303020e0d0680000041303020d0006700b6041303020e2a068000413a003021b0d06800000413020e300f067003c04130302080d068000014041303090e0d70004a003020e0d1c06800041303021b0d06428000004130302302006700041303020e0d2f0680004982603020e0d06800041303020e0d069c8000403020e0d1c06428
  | 8, 1, 5 => 0x41303090e0d1c0680004130302082a0d06800140413020e0d0f06800041303020ed00d0680000041303020e2106700cf041303020e0d068001303021b0e0d0706800c8041303020e0d0680014041303020d2006800000504130302080d70004a3130302080d068
  | 9, 0, 0 => 0x41303020e080d06800041303020e300670004130302080d06705041303020e0d0684c041303020e0d06800041303090e0d06704137503020e0d0680413a003020e0d068041303020e0d06428b6041303020e0d06822041303020e0d068001303020e0d07067041303021b0e0d06804981303020e0d068000403020e0d1c06704261303020e0d068
  | 9, 0, 1 => 0x41303020e0d1c06800041303020e01067041303020e0d06248043f1303020e0d06804136803020e0d068041303020e2a0d0680005041303020e0d7041303020e0d2006804a31303020e0d0683c041303020e0d06804130302370e0d068000413020e0d0f06700041303020d2006714041303020e0d068
  | 10, 0, 0 => 0x41303020e0d067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 52
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc00000003ffffffffffffffffffe000000000000000000000000000fffffffffffffffffffe00000007fffffff80000000000000000003c07ff003ff80007fff8787ff00000000001f83fe03ff03c000000000000000e39c6e600001ffffffff87ffffffff0383fffff
  | 0, 1 => 0xfffffffc3f800ffc007fff80007807e0fc01e3f07c0003f1f3f0f30038e71c001c739ce39c6e7c6655fe00000000fffff8000000fffff00e01c0000700e038e71b9f01847ffff00000000001f83fe03ff03ffffffff00000000fc1ff01ff81e000000007800000000fc7c00000
  | 0, 2 => 0x3c0000038e7fbf8000000000000003f00000000003f0f0003f07e0f0e07c1fffe070607867fffffffffffffff800000000000ff000003ff800003ffffff800000000000000000001f800003ff000000f81f0f007c1f001f8f80786600000007fffffff81f007f003f0
  | 0, 3 => 0xfffffc007fffff8e71b9fffff807ffffe1e3ffffe003f1f3ffffc00000000f1f83e0001f8f80000001fffff800fffff8000000ffffffffffffc3c7e0f80007e3e7e1e600000001e0000001ffc00000000003f07e0001c0380001c0e1c061001ffffffff000007ffffff00000
  | 0, 4 => 0xff000003c381f07fff81c1800007fffffffffc00001ffffffc00000038e71c00000000e39c6e600001fe000000000000000000000000000e01c003c700e00007e3e7018400000001ffffffffffc0003fffc3fc00000ffe000001c6391800001fe07c0ff8703e0ffff038303c33
  | 0, 5 => 0xff000003c3800003ff81c1800000000000000000000000000000003fffffffffe00000fffffffff81ffe00000000000007e0ff8000000f0fffffc00000003f07fc07fe07fffffffe0038e739c738dcf8cca8038e71c000000000000000000000000000078fc000000fc7cfc3c0
  | 0, 6 => 0xff9ff03c7fcff38e7fbfff9f7787fffc000000001f83fe03ff03c03f07e0001f80000000001f878001c738e000e39ce000000000000ffffe07c00000003f07fc07fe07ff8000000000000000000000000003f07e0001f83e00000001f8799fe38c71fff1c6318e31c8c1ccd5
  | 0, 7 => 0xfffc1f83fffe0f83fffffffe1e6007e0fc01e000000003f1f0000000000000001c7000e39c6e7c664001f83f07fffffff800fc7cfc3ccff1c0383ff8e0180718e460e062787ff00000000001f83fe03ff03fc3ffffc00000000fc1ff01ff81fffffffff87fffff8e30080fffff
  | 0, 8 => 0x71ce738e71b9800007ffffffe1e000000003f1f00000003fe7fc001c739ce39c6e7c665401f83f000000000000fc00fc00c00fc1f803c7ffffc007e3e7ffff807e0fc00000000000000000000003f07e0001f8000001f801f879801ff3fe000e39ce71ce373e332a
  | 0, 9 => 0xff000003c381f003ff81c181e1800000001fe000001ffffdfc0000003f07e000000000e39c6e600001fe000007ffffffffffffff0000000ff9ff03c7e0f80007e3e7e1e60001f03e0000f83e00000000f0cc03fffff0f1f83e0001f8f9f8799fe00c01fff00601fffffff00c11
  | 0, 10 => 0xffffe07c00000003ffffc1ffe1f80000001ffc00001c73fdfc00000038e71c001c739ce39c6e7c665401ff3fe0000000000000000000000000003c381f07fff81c181e19fffff00000000001ff3ffcfff03ffc00000ffe00000001f8f80000000000000000000071ce37300000
  | 0, 11 => 0xff000003ff8e318c718e4600000007ffffe0038e7ffc738dcf8ccbffc01803ffe38c631c63918399aa01c738e000ffffff1ce373fffff00fffffc3c7e0ffc007e3e7e1e78071ce3800000001c738dcf8c02bfc00000ffe00000ffe00000000001f83f007ffc1ff800fffffc3cf
  | 0, 12 => 0x3c3fff07fff81c1ffff980000001e0000001fff8dcc00003fc0f81ff0007c00ffe000007861fffffff800000007e0ffffffc0fff038073c381c073ff81c1818117f80000000000000000000000003fc0f81ff0e00000ffe07060000000000007fffffffffffffffffff
  | 0, 13 => 0xff0000003c0000038e7fbf80000787ffffe00000001f83fe03ffffffc00000f0000000fffc6e600001ffffc00000000007e0ff80ffc0f0000000000000003fffffffffffff800001fffffffffffffffffffc0000000ffe00000ffffffe00001ffffffff80ffe007ff0000ffff0
  | 0, 14 => 0xf0ffff8000000003f07fc07fe07807e3fc61e3f1fc6003f1f3f3f74038e71cf01fff9cfffc6e7ffff400000007fffffff800fc7c0000000ff9ff0007fcff00000007f9f7007ffffe0038e739c738dcf8cca800007ffffffffff03e00fe007e1ffffc00000000007e0ff80ffc0f
  | 0, 15 => 0xffffff8000000003f07fc07fe07807ffffe0038e739c738dcfffffc03fe7fc001c739ce39fee7fe65dfe000007ff0000000000000000000000003c07fffffff80007ffff807e0fc01e3f07c0003f1f3f0f3003fe7fc001ff3fce39c6e7fe7ddfe0000007800000000fc7c00000
  | 1, 0 => 0xfc1f8000000000000000000007ffffffe1fc00000003fffc0000003fffff0f1f83e0001f8f9fffffe1ffc00000000007fffffffffffff1c638fff8e318c00000000000007e0fc01e000000003f1f3f0030038e71c001c739ce01c601c6015e1fff8e000000007e0ff80ffc0f
  | 1, 1 => 0x3c7e0f80007e3e7e1e67ffffe3800000001f83fe03ff03c038e71c001c739cfffffffffffffffffff878001f0000fc7c0000c000000003c7e0f80007e3e7e1e67f8000000000000000000000000003ffffffffffffffffffffffffffe000007ff000007ffffff00000
  | 1, 2 => 0x3ff800000007e3e000007f8e31c7ffc0000038c723000003fc00000ffe38c001c63918399a00000000000e39ce71ce373e332aff000003c0000003ff80000000000000000003ffffe0000003ffffffc0000000000000fc1ff000000001f83f07fffffffffffffffffff
  | 1, 3 => 0xff9ff3ffffffff8e7fbfff9f77f80000000000001c738dcc00003fffffff001fffff0000001ffffe01fffff80000000000000000000fffffffc3c7e0f83f07ffe7ffe7807e0fc000000000003f003f0030038ff1f001c7f9fe39c6e7c7e77fe000007ffffe007ffffffffff0
  | 1, 4 => 0xfffffffc3c7fcff38e7fbfff9f77f800001fffffffe00000000000003ffffff01fffffffe0001ffffffff83f0078fc1f0000fc7cfc3ccffe39c73fff1ce73fffffff199500000001ffc718c638c723073357fff07e0ffffffe0fffffffffff801f83f07f8ffff07fffc7cffffc
  | 1, 5 => 0xff9ff3fc7ffff3ffffbffffff7ffe0fc000000000000000000000038e71cfffffffffffffffffffe01c738e078e39ce71cff7fe332a00fc1f83fffffffc000000000007ff1ce39ffffff39ffffffffffebfc0f81f00000000ffe070607867ffffffffffe39ce7ffffffe332a
  | 1, 6 => 0xffffffffffffffffff80007fff80071ce39ffffffffc738dcf8cca80000000fffffffffffffffffffe01fffff800000000000000ffffffffc1f83ff800003ffffff800007ff1ce380000000000000000000003f07e0ffffffffffff8f9ffff800000007ff000007ff000000000
  | 1, 7 => 0xffffffffc07ffe73fff1b9ffffd7f81f03e0000000000000000000003fffff000003ff00000000001ffff83f07fffffffffffffffc3ccff000003c07ff003ff80007fff87ff1ce39fffffffffffffff8ccabffffffffffffffffc1ff01ff81ffffffff800e39ce7fcfff3fff2f
  | 1, 8 => 0xfffffffffc7fff83fffe3e7fffe7f800001ffffffffffffffffffc3fffffff00000000001fffe0001e0038c718001c63180000001ccd5ffffffffffffffff8e71b9f19957fffffffffff07c1ffffffff0f33fc718e30fe0006300039180000a01c738e7ffffffffffe373ffffa
  | 1, 9 => 0xfffffffffffffffc007e3e7e1e67ffffffffffff801ffffffffffc3ffffffff01ffc00fffff01fffffffffffffffffffffffffff00000ffff9ff3ffffcff3ffffffff9f77f803007e1c0180638c02000304400000000fe003ff001fffe0001e01fffffffffffff8000000fffff
  | 1, 10 => 0x1ffc738e000e39ce71ce373e332a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x776dadb400000002dbdb2f5b5f87fffffff112494a524a492a4aac00000000776db5ad6dadb6adaa9f1124a497fffffffa4849a14940f4424a497d07ff003ff920a7fff8787ff0008489294bf83fe03ff03c450420811282108e39c6e640201bb6fedfe87b7f7feda0383dbebf
  | 0, 1 => 0xbbdb5b682f800ffc006df580007917e0fc05e3f07c0497f1f3f0f30478e71c113c739ce39c6e7c6655fe9212444424a52c92924a4940f11e11c2044f08e238e71b9f01847ffff4919589294bfcbff2bff03ffffffffcad6def7fe5ff95ffd7e449012017848080125fc7c24140
  | 0, 2 => 0x33490920fca484239effbf920a02212524b483f90016dc9053fafc08bf07e05872364d491239322d07fffffffffffffffedadbebdbebfff490923ffa48423ffffff920a0665b7b6f95adbdeffc9b603ffafc892ba572f095d1724bf8f84fae600000001a94908400d003500140
  | 0, 3 => 0x11f7fefc44fbffff8e71b9fdfdf917f7fee5e3fbfee497f1f3ffffc8b606c02f1f83e024bf8f8d8298016dedb800b6f7b8000000dbebffffffffebe7f2fcadbff3f7f5fe2212524be836d001ffc9052dafc08bf07e0091e03c0209e0f1e0710016dedbbbbdb5ad36d6db5b6bf0
  | 0, 4 => 0xdd03406b4381f07f6d01c180a01fffffffffff6d6b5ffffffedafc0478e71c11386318e39c6e744641fe9212444400000492924a0000022e81d00bc740e0092fe3e721a4665b7b6fffffffffffdb6d7fffffb820040eec100001c6391808081ba07c0fe8703e0feda038303c33
  | 0, 5 => 0xdd010023438080236d01c180000665b7b6f112494a524800024aac3ffffffffffffffffffffffffffffe92124656000007f2ffca24000f0fff6dd095b7bdff07fc07ff5fffffffff337cf7bde7bcdefceee9579ef3d80124a1092504852556044d81b0178fc080125fc7cfc3c0
  | 0, 6 => 0x33ff9ff0fcffcff39effbfff9f7797fffc094ad2dcbf83ff23ffa3c8bf07e02c1f824024b68b9f878023c738e089e39ce618c363c322afdffe07f0b1372dff97fc17fe1fffedadb5112494a524a49280000002d05a0001682e00000001b0519dc38c71f761c6318e31c8c1ccd5
  | 0, 7 => 0xfffd1fa3fffe8fa3fffffffe1e6117e0fc05e360680497f1f2d0f00458630c113c7108e39c6e7c664155fcbf97fffffffb6dfdfdfd7cfee1c0383bb0e0180718e460e0627e7ffb6f95adbdeffcbfe03ffaffcfffffc4a56d6f5fe1ff95ffd5f996dedbe06b6f7b8c20080dbebf
  | 0, 8 => 0x11c3186044f1ce738e71b9b08857fffffff5f3696a56dff9fadafc0cffe7fc193e73dce39e6f7e675555fcbf9656b6f7bb60fdc8fd68f22fc1f80bc7e5f9492fe3e7ebe7917e0fc010240480002412240a008bf07e02e1f82e024bf8b9f879977ffbff4cdf3def71cf37bf33aa
  | 0, 9 => 0xdd01a0374381f0236d01c181e183ba48491fe524211ffffdfc90500cff47e8193a2348e39e6f760701ffb6b6d7ffffffffffffff6d54f77ffbff6bc7f2fc2dbff3f7f5fe0001702e0000b82e00000000f0cc8bfbff72f1fcbf224bf8f9fd7f9fe92d25fff49685fffffff24d51
  | 0, 10 => 0xf5ffe03509125297f97fc17fe1fdda48491ffd24211df7fffc9050377dffbf99be7bdef3dc6e7e777467ff3fe04092128410924a922a0000000014180d0352400c080a01fffff491b7d96b5bffbffefff43ffd24248ffe92108ffffffe4828066921240c94108471cf37b20100
  | 0, 11 => 0xee18430bbb0e318c718e460622288f9ef3c2278e7ffc738dcf8ccbf3001803e6c18c231c61908198aa23c738e089e7bdef1ce373eb72f22fe5fc8bc7e0fdc92fe3e7e1e788f1ce382278e739c738dcf8ccabfd24248ffe92108ffffffe4828045f83f017bfc1f6925fdfdfc3cf
  | 0, 12 => 0x4424a497d1fff037ff92caffff9aaa08411ea524211fff9ddc90503740f81fd0807c12db4040407861e7ffd2421224a52fe0ffcaffc0fdd0380734381c0736d01c1818117fb6d6db1124900124a492a4aac3740f81fd0e0681adb40706050611124a497fffffffb6d6db56d54f
  | 0, 13 => 0xff490922fea48423dfffbf920a0787ff24a8489294bf83fe03ffafffd24248fda92108fffeefe48281ffffdb6e56b6e52ff2ffcaffebf000000000000000092920a120a07fa48491ffdb6b5bffffffdb553c0000000776921086dadb6a48281ffffffffe4fff297ffb65effff0
  | 0, 14 => 0xfaffffcb2b5b7bdff07fe47ff47917e3fc65e3f1fc6497f1f3f3f75579ef3df53fff9cfffceefffff555b4b697fffffffb6dfdfd6d54f00b696d0005b4bd00000006d95708fbff7e227cf7bdc738dcfceee800005b7353b6b5a01a006a007e1fffff6d656b6f7bff2ffcaffc0f
  | 0, 15 => 0xffffffa32b5a5b97f97fe57ff4788f3de7a2278e739c738dcfceee8cffe7fc1b3ef3fce79fef7fe75dfe921247ff490846dadbeb000004424a497d07ff297ff920a7fffff77f7fef5f3f97e56dff1f3faff047de7bc113ef3fce39c6e7f675dfe9212457c480805b7fe7e24140
  | 1, 0 => 0xaafe5fca22492948004824481405dedadb417c006b40036fac000008bf2fe52f1f83e024bf8f9fd7f9e1ffc0021224a52fe5ff94ffd4fee1c638fbb0e318c610c440c64a917e0fc05e3f07c0497f1f3f0f30478e71c113c739ce31c6c7c6455ebfff9ee12b6f5aff2ffc2ffebf
  | 1, 1 => 0x9c36068092b61a360a67ffffeb995a9ad6bfcbff2bff8bc478e71c113c739ce7bceefce6d577b6b6d05c001f9000da6a0000c22480900bc36068092fe3e360a67fffffff112494a524a492a4aac002dbdb7777fffff6dadb6bfffffffffffffffdb5ad7ffffffb6bf0
  | 1, 2 => 0xaa480903ffa48421b6fefe920a0770e31c7dd86108438c723052343b830861eec38c001c63918399a02282104089618c671ce3736110aff490923f2248003ffdb2f120a0000000000009294a00000012503fff6d6dacad6def7fe5ff94da81e45f83f03fbfdbf6b6dfdfdfd7cf
  | 1, 3 => 0xbbffdffbffffffffbeffffffbf7ffa4849133504211e7bcdec80403fffffff8896def79252495b7d7e016dedb80092529000000092ab0ffffffffbf7f7fdffbffff7ffff917e0fc0142d05c0483f123f0a30478ff1f113c7f9fe39c6e7c7e77fedb5b6fffffe847ffffffffff0
  | 1, 4 => 0xfffffffefeffeffbdfffbfffdff7fedadb5ffffffffb6b6fad2503d12dbdb7f41ffef7ffe4829ffffffffa3f457cfc1f05b7fe7efc3ccffeb9d73fff5ce73fffffff39b500000000cc830842184321031117fff6fedffffffe8fffffffffff8cdf97f2ff8ffff07fffc7cffffc
  | 1, 5 => 0x77ffbff7fcfffff3ffffbffffff7ffe8fd11124048124a492a40a00478e71c777df7bdefbdfefdeede67d73ae1f9eb9ce73dff7fe736aaafe5fcbfffffffd246cf4ecb47fff7defbffffff39ffffffffffe9540680d00000000924040405061fffffffffffbdef7fffffff7bfa
  | 1, 6 => 0xfffffffffffffffffffffffffffccf9ef3dffffffffd73afcfadcbd1092925f77ffdadffedb6bffffe004949280000000000000092ab0fffd1fa3ffec8d23ffffffda1e07ff5ceb91120842124a492a08883bbfbff7ffffffffffffbfbfffff98000007ff490847ff6db524140
  | 1, 7 => 0xfffffffff6ffff7bfffbbfffffd6e81f03f0100902524808080a0c00249492000002f700000000001ffffebfd7fffffffffffffffd7cfff6dadb7f27ff003ffdb2f7fff87ffdefbdfffffffffffffffbddbffffffffffffffffff5ffd7ffd7ffffffffedff7fffffefffbfffbf
  | 1, 8 => 0xfffffffffe7fffcbffff3f7fffe7ffffffffffffffffffffffffffccd24248000000000012494000000028c5180014631800000018c95ffffffffffffffffef7dfdfdfdfffffffffffffd7f5ffffffffaff2a8610c20ac0006300031100000bbbeffdffffffffffffeff7fffff
  | 1, 9 => 0xffffffffffffffffffffffffffffffffffffffffeb5ffffffffffc3ffffffffedffef7fffffbdffffffffffffffffffffffffffffffffffff9ff3ffffcff3ffffffff9f766003007818018063080200030440000000036001ad00093420001f116dedbffffffffa4849a1dbebf
  | 1, 10 => 0x1ffd73ae4cde39ce79ef37be332a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 209 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 209 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 209 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 209 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 75
  | 7 => 531
  | 8 => 574
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4f9a511a37dd9312
  | 6, 0 => 0xd8ceede8d6e8eeb3d1690022d0f02f3bcf2a8f44cd89d0c1cc7e77eccc64c6cac755bbecbb02cd47b9ac421ab5cd12b9b55aab0db1a7c703aaf7b49faab446dcaa98eaefa814996da3460f3fa296240fa1c0cea7a16d06819f8be6599e731fde97b985e693272a5692dc2ce78389762882ea9898820cdccf72d70444727b8fd27154b370701fac836d4bc77568e3c37e6794f809634b91c962231d9f5cf97a5b568c11c851d9a7c14fcf62524d21f2fd4cad93404776b153473343904331219442befc8f3dce6b9b3c140ca735a915c731b11639316da876301c204c2c2dda752bfe4a911f69954c1ab1e0881478414714418c890a27338b09a3fa3205b0ab2a
  | 6, 1 => 0xfe3872c3f31d17cef1930277f0ff1188edf3ed22ede4d075e87d227be876b39de6e74d4ce2441306dd8c5e42
  | 7, 0 => 0x193f3be61931313f1925f70c16e0cb6b16d9da46167c5173166030cc14f5d95e14f126251447746a14351d6613b0aa69137d159a130fd46b1264e6ce12344f22120d0f3e11a581a21164664f1116dee61116a9fd10f3b68d10e8bd150f9e0ce50f0a59680e150fb00cd582ae0ca660d80c3bfefa0a91bd830a35e04f0975d7d20956815309380fd40891d3ec0800c97f07f001d107b3f6a5079ebdd6076ca8b50703f3cf06ce89bb06059bde05f64e74059368410508f76c04bc7839046c56c703ccfee40392df6f037143a70313334202f837d302f6ee5302dd727602c3ed500285c8da025be68501ed0a5801dfc60501701e9d00ddacaa00774d640076f4bb
  | 7, 1 => 0x390150a33900f2a8388af817382f996a38095fd837e6f41937754f5e36c648113575812334b1ebf2348bc674347febe23407c4b833cd87bd32bdc41631e7888830c1874830be63352f9746aa2f2ce4cc2df7d7e62cc663a72cb9b1a42c70379f2beec9102b6264c42b03ffa72aff62512abb74782a9d14172a52b62929e3487529689b07293a71f9291c79c229118cb728e7344628b0749528a985ec27b70218277d11c1274327e326bde4b6263606932604191424a7126b245979bf23f4142323daaaca23d66c0123bd4c1023622185233bb58922bcc22e227764612086e9f01f83d1e61f5c86281f53c7001dab52191c9b82401bcad3701a62c6ea1a4f9eb1
  | 7, 2 => 0x5ca815a85bc4bcc95b5bdba75a9d9cf05a85d80d5a5679105a3f1ea559370c9858e63e3957b1f5d257836091577cac4656be6d8f5660e576564b795255e266ec5560122953f4d42851a930b2512b010a508cb8124f794c924edfaee24dac8f334cbfb1264c83a5fa4bd466e34af7ca634a6df79349dd75b7494dc8ea493d8466491384b748eba98648e36a4a48d1af4746fa7c9546aed44445f0d75244faaab544c5664a449cab7f44376a1543f8f180428bfec1425cbab842158be14128b858412490f740d937ca409b4a5c4062af313f61959f3da1925e3d6d90453d42acdb3c6e50853c58ab683b989cbb3b5af21b3b4aeb913a7ddcbe399419c3395d73d2
  | 7, 3 => 0x8159c9f080b06233808e49ac803e2e71800721cb7f9565377f16c98d7eeb25197eb5a29b7e5895597e36f1407dd215f67dd0fff87d475ee27c35fc257c27f26a7bb75a647b63ff1f7b4e07a07b2ffd0679fe75a078e78dc078819ebb776d562d7746b30e76497d337431651f7332ee9472962d1971b92228710157bd7063380a6f8b23cd6f4873c36e80cff66e295eb96d25bd346cf2dada6cf2899a6bdbbe3f6b71051d6b3c4b4b6af5956d6a5d6d8d69d17f0b69a0eef06884795d6770f194676907366714e3fa661557ee650594a46412c20e63e67dd563e0daa362aa4577610e0eaf603392ad5f8fb3395ed797795e2af37d5dbf7c615d8b50955d2738d7
  | 7, 4 => 0x9ed0b86f9e937c8b9e2fbb699dc450069dbfc3e49dbd96649d8adec59d56dcac9d1992669cc06a8a9c5450049b0f7f179a8f70539a552cae99eba472993a630598ea3f0f98cd057098b731ef985a6d1697b68f5e979656a295d1348a95ccbce5956f33f7953208b394c06ab9946084ed93e0da41927c3e889257759d90a7af9c9066cae390402200901edd428ff1716e8fdbb7558f0439188ef38f198eec82708ee547f88eb24bdd8e9fe9448dbefc988da15e9c8cafb00e8c5bedf68c5688328ac96ee18aa6c8a88a6c67b389a81592898c180c87ef607b875bae16872c744a8706894b85325e86851d46a4848f9194847892e48447fd4b8294d1fc82125c30
  | 7, 5 => 0xb9e1e8c2b8d73c9cb8160f6db7f81430b7ae08a2b777c4cfb745e89db7103733b6e288a1b678c9cab60d1006b5f12616b532e75fb44eccd3b3bdce26b398956eb33107d2b2df2d80b2ab3aa7b17be717b0b93c27b044a1abaff01394afe2b6a0afa095e0ae5f719fae532b4aae1cc239adcc983aadc0bf04ad5428b2ace75973acb83545ac9d4b7eac93430fac5b9d1fac52b293ab965530aacc2962aa69b3e6aa1d5a1ca9c19100a93de178a93371dea8e27163a7ac2d15a7156b98a6b6a45ca6572f44a5b7b460a5b70c88a5034202a45b35b2a2f4d02da2ce2b32a2afe7d0a2754b28a1d88848a1af4b50a11191f4a0d8e4b1a0a2db3ba060c9f49f22ad40
  | 7, 6 => 0xda208f12d9ec8cf9d79fc674d70b250fd6aa6eaed63ff00fd633f60ad5f04245d5e7c505d57fef5cd4a27a0dd3fe8630d3e96be5d2fd7436d242b111d1172375d02833bacff89383cfd87c68cfcce651cf7cf7e3ce7fff8fce7c4248ce5dcd96ce143b7dcdd59e19cd8b25c9cd78b763cd3d5fe9ccd5d24dcc478247cb5a5184cb505e02cb1e4658ca9d12e7ca4f05faca3f3f93c9af3318c945605bc861f688c8395986c715877cc6bcdc0bc56630fac4ffd09cc45af3f8c37c0453c29391dec22e55eac120a13bc0f75b16c0b3ed53c07bc497c047c27ebfe8a022bfba5442bf74741ebefa140bbebb03bdbea80c7dbbdb24e1bbcb0e11bace1b3bbab069cc
  | 7, 7 => 0xf7aedcd5f7a45583f78a13eaf78595cbf746a627f72cb833f54c801ef48dc47df441931bf2f19ae5f22a66b7f1ee5b8bf0af8180eefdf988ee573222ee4b3756ee25c42bee0f2c2aed853575ebbf6fd7eba172a9eab87239ea86bbddea7f8132ea151f54e963a711e87d227be7f9ecdfe7c77049e772088ce76e486de744fa7de62ddff3e58477b0e485ba91e44dda14e441dd62e3e840e8e3d9d697e3bb37c8e2e25028e29b2344e2646d41e2443485e1a61f3ee0ec539ce0e9f8b1e0877466e084a31fe02ea024df92c7fddefaa3cadebbf3e3de1a2c0dddd6be4adda7b50cdd8dea65dd2a1c6bdd0b76a4db8828b0db57c61adb126aabdae8fa02da9c6c3a
  | 7, 8 => 0xff873e38fe8fa683fde618fefd8d0b63fd3d5f87fcbf687cfc792c06fc6ba056fc5978d2fc29c4fafba9e25dfb86f4e9fb7b65c8fa009b7ef9ff19d6f9b12052f94dc031f8b10098f86e9ce7
  | 8, 0 => 0x1d6cc1251d2594431cca14431c4f9d401b23c1681a69146e19cec22119adf713188bc8eb17beeb92168f19c115ecdf7b15d1728715c9f8f413d5d67113172ba712afea6011f56dd811a74fbc10fb98ac107bd7e21046f5440fe2df3e0fc3b1df0f3fa5900f0eb80d0f011b9a0ebc67fb0dd52f760dc84fe20c773f860c61d3620c5d09e50c0d30c80b0609310ab35a530a7b81a90a1fa6d609d68ccf09b19a35090539cd08f35af208acfdab0833f08107db97c807c4f17b074f616d0706b2c4069910f8068a02260674480d05dedabf053879fc0428183103b7b653039fa6b50335e21d02aad2c50286ed4702364b0c0151f42a011ae94c0028e6e600274461
  | 8, 1 => 0x3d6e44253d5b38783d4653de3d421e443c6a999e3c5a87423b860e3b3b833cf43a5d6d8d3958a0f3394fb8b43918c5e238e1339038b598033828b640378e462f375cae6736b8da2f36a4a3bc36703f89360b263135d682b235758c3a3517af45346eef693415ef493209bee43157935130f8a7682efde7d02efd20052ee480802e4d59812dbc729b2d8fa4172c70379f2c54b4db2c15bd4a2b6edaf12a709c1529c14690292cd5a028e43b1e28775138281f5435264ef7d72603f20d254a64ef24ebbc0224adcced24792cd824582c842337f35b22a83ace22081eaf210bef7d20e76f1520d53b2f209f6777207588741f233dd11e7a9e281e6c691a1e153320
  | 8, 2 => 0x5b104e755abc8ed05a718fc25a659f5158d3deb9586cdc5d5709eed657071c3855ca6f1f554b873754faa4b6547a381d53a138d5536d36bc52f4ce4052d9dbb352c743405288adbf5259d3f65146eedb4fd860234fb656414f47666b4f402cf04f23b3f54db846f84d1f0d0a4ca88dbe4c976bcf4c197ce34beff0934b7de2204b68370a4ad6c4c94982a83a493fdda948c49ed047e21397479eb2bf4732c7a146a00c7e46710d20460f732745f21165455186bb454ab35b4518904744fac76444bce07c429c681a4273a13c41a5e610416b83fa4127055141063c8740bb7374404f1c0b403c12c63f4c73e93ef803273edd560d3eb9d19d3e95daab3d79f0be
  | 8, 3 => 0x716e180b7124643070c409cc709f29e0709007b36ff842d26fefbffa6fe334a96efb5b9c6e9f6f316ddf9bf86dd143dd6d7021b16ce1db266ccba2d86c3d4dd16c236a166be756ea6bdfc9916ba28d866aad1ab56a43e0666a08f33d69a020e96990f2506905f1de67fd978d670c27f9668492776633c4bb65a9e554658d4dec653f8376650d018564551b2863e0daa363794d07632cf898630cd1b062fdb38362e4a824629d57ab6256236e623d59bb61ea5a3f61acaf4061aab76f615fcb7161437d3a611f4c95610435b360e2837260800df65fe8db155faa0f485f9c88fb5f09e6af5f0070025e9179445e76f40d5cd9d4965ccd19515c09abb45b75e739
  | 8, 4 => 0x866762fa863e8dca863507488533b15684a4eb09848e7339847d64f5847427a684515c6283f51b85838f11738335bccb82b4986e825ef9ea81a96b4a81825f168166b81281544ac5811449ba8065600a805cdfa17fd0a08c7fc58d287f4e6f717f3218677ee8f9c37e66cd0b7e439ce07e29b6107e1a41d17df89e587dbe67387cd1c3137c5b23ec7bf5a68f7be224367b4f81ea7b0689127b0410d47ae5581c7a7d51517a72d5957a5260d57a00961c79925e63796de2c778bbf1df781bbe887761408c775fe21d77039448769239d87610422375ae762f757993917506df3b75001a6b744b2fc67433b9e7742490e173f5bfea7238ba20723112c271df6540
  | 8, 5 => 0xa7451c10a6c36e48a69ea38aa6132c8fa54897d8a390573ea2dc573ea1b7ccb9a1227608a0cdf1f59fdffdca9f665d639e937c8b9e6b37349e57715f9e2ebeaa9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79b2729919af4a6149a6fb1559a64342499d191d89953801d980b9786971576b396d0746a96bfd52d969dce7696598bf095ccbce595a5e4029510fdda9430861d93ed392e92e0a5cc92b76c1d925af4c5924c0e4492251e7690bdf752904481bd8ed83cbc8e6174548dbb17a38d6196138d217f1f8cf9d90f8c564a1f8bfe1f158bd5dd3d8b313f378abc432d8a59084f8a31c075891d8b7389162207887fc317873abcfc86ca8c49
  | 8, 6 => 0xcaa8a944c88e04d1c8056c20c7b2b977c74fc98cc5b466f5c5abd254c567de5cc520b378c401c7bcc397ce49c31a71ffc2838668c23db30dc1c961a3c1a17268c15eef32c0b1d38bc01f313fbf932072bf258e37bf203be4bf043721bee9bc69be3cff8dbd930d4dbd29a123bceb6dddbca76cc7bc61b383bc1bf5eebb73ec4eba7e2584b9a9397fb94a71c2b91526ddb87c35b6b7f3667ab6e81122b68da774b3a73663b36f1e86b359fd8cb2eae545b2b08fa7b1c03c6db1835a13b0ba412eafe6373aae13f666ade48d5aadbaaf93ad2b887fac0707d9ac03c689abb93d63aa8f5ebaaa57ed2ba9dcb0daa85be6eea854886da8249728a7d6ccb2a7b45779
  | 8, 7 => 0xe45009ede2b31bb3e2699555e1daa23be1b418c1e052c65fe02ff8c6dff6d8e6dfdf8bdfdfb9ecf3df752a01df632782df333469ded08536de2301cdddcd5c28dd4e61d9dcdb46dbdc73032bdb9cc1d4db22e5a3d9ce1a0cd980a4dad9572f2ed92f797bd8a058a1d85ec19bd76b586dd744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd56a2110d4faffb6d3e62795d382f9b6d3803890d303e22ad2ef6187d2ef3c3dd2cc32a8d2093797d136118ed12c9509d0a58c92cfe18f39cfa4cb5dcf3c511ccf2bfc21cee4c0d7ce077de0cdfdc547cd9824e8cd94c6eecd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cb4cccc0caff024acacc134f
  | 8, 8 => 0xff4ee851ff27f417ff26a433fea82cddfdf36a02fdcbb131fdae81a5fc481500fbb7c077fb8c9ad2fb7f6cb6fb443382fab63cc8fa8ae9a3fa15893bf9cf5244f9305a69f8213c27f7e6f7f4f6d70d67f6b1a46cf65a6128f60d202bf589f083f50052a3f4ea3e47f4d53b27f3f7ad9df3b5d1abf3481209f2d80fa1f2d2750bf284aa95f2721ab8f1714c2bf1585dc2f110d2ecf0cb414aefbf048eef56e089ef463ff4edc22ff3ed560f72ed407379ed046030ecdca221ec49cb77eb9a0147eb6e52dfe9c11186e9b0e5b2e98d012ee955a311e90c618ae7ab06f8e7a23e5ee7919837e682d354e646e807e5b9d19ce4fa4eb6e4f1973b
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fc2f82f95b2f317faac905a35a71f529ca31aba409222e77085e9baae7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe83d421e44343d60ba31caa44b2eaf1240227957f719d9378515d5932113753dcd12859ef011f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x60188400c0454c4301
  | 6, 0 => 0x40081b10c0454c04008a98040400300162020b1806218080000400403806298860200300c4205000008008000016300808008098040400068c02028298062180858c0310c04006002c40400000c0104600346218080000300410000518040400130c02000518062180800c0028808000a98040400300c4205000000708000016300808000d18040400000121000001c8a900800c0154808000518040400000c0100
  | 6, 1 => 0x18062100000003004100000014200c0424c4301003008a90080000018400146018860200048c0202e018a6218080000008400000522a402000191520100024601010000020040d800918860200300122020000062080000c4300800000122a40200068c02026023262180b010d310c04000018020800304c02020000060082000c0310800008a98840200000c010400024601010000020040c00001002060000080103
  | 6, 2 => 0x310c0058c04002a9804040000000003000aa60101000c0454804000010020600038c0202000aa60101000004004002c60188602c0068c4301
  | 7, 0 => 0x1806210280000048408000001c20a0036041201000000b0810011505880400601884020060115201000000000000000000004006018840a00048c4201003086490080000000010000000000400000000030000060081000c0310814000018020400000c4100000000000280184304804000000000800414c02010000000002000003004000000180204000000000100000000000000000000800601884020000016101
  | 7, 1 => 0x3020b10080000000004006018840200000c01020000000002000d81048140001024402000000a1000000040081800000000040000180204000000000000000010800000030041400000aa204000000000200014071008000e404804000000000a00008c4201000000308000000000004000018020800000c010200180621028000a038804000121a4020000000003000006008100000300400000700c4020000000001
  | 7, 2 => 0x800005104140000000002004140e201000240310080000000000000001c20000000c01020001462100800000484140000004204003011520100000030800018443480400c212a40200000000010002c0710080000000010000000000000000000020001486900800d5350804000001c20a0000000005000000000000006434804006018840200058c0201000000000200000000014006c00c402000000e102
  | 7, 3 => 0x2c8690080000048408000d1884020000000007000006008100002028804000c8a840200300c42010000000000800005104140000180204000000e102000040310080000310400002c81c4020000000004000000b082800120388040000000006000000210200000010810001202880400000000040000000001002126210080000058408000000000200000000050000009080000000284080000000004000000a100
  | 7, 4 => 0x620800000005840800000000060000016102000002a88100000000004000c8a840a00000000000003207100800000000080000004200000580e201000240b1008000e30080400001802040000012105001b0011008000000000000051804040000016102000008008000000048408000002420a00058c4201000006008100002424804000000000000300c42010000000002000000000100000000000000000e105
  | 7, 5 => 0x2800c03108040000014204000000a10000000600810000000000c000000000c00058c42010000000002000c0310804006021a402000000210200000030800001630080800601884020000000006000000000200000000008000d18040400000551020000000002000000000100003212402000081620100000070810000e45480400000000020000000006000140310080000038400000018820000000c0100
  | 7, 6 => 0x70800000005840400000000020000002100000000000200000000014000002420000000000010000009081001850588040062988402000000e105000006208280002058804000b212402000000000400000600810018435480400000000020000095105000140b10080000000010000000000200048162010002460100800160188040000180204000000000100000600800000031040000000000080000000002
  | 7, 7 => 0x18000001840000001802040000000008000140b100800d8018804000000000800000951050018003100800c0310804000000000200000000000001c869008000000000c00000000080001816201000b20710080000154408000000000600000951050000000002800c03108040000180208000000000300000000000000231080400000000020000105105000004008180000000010002a8a84020000012100
  | 7, 8 => 0x2000c44048040000000008000000a1020000060081000000000100000000000000000000200000600800000020040c0000000004000640e20100000070810000a310804000000000800000c010200000600828000000000000000000040000000002003084a900800d5350804000901c40200000c41050018084900800000384080000000000000000a10000000070800000000001c000518040200038c4201
  | 7, 9 => 0x6008200000000008000000000800610c120100000000028001a310804000018020400000c4105000040510080000300408000c81c4020000000000000000000100000048400000001c2040000806201000006008100000000010000000000800058c0201000006008100000008414000012a20a000001610100000000010000030040800601884000063416201000000000080002038804006018840200048c4201
  | 7, 10 => 0x8a8808000003841400000000080000000000000000908100000300408000718040400000c010200000030828000000000c00c021a402000005510200014071008010531080400000aa2040000000005001b00110080000000014000002c20400038062010000060081000c0310804006c08240200000801030002c6210080000000018000000000600008062010000000002000d810480400c21924020000000004
  | 7, 11 => 0x246010100000300400000120a40200000c410500000010800000a038804000000000a00029012010000060081000000384080000180204000000e1020000007080000c0058804000018020800048062010000c8090080002058804000000000800000021050000062082800000000140000180204000000000100014031008000000001400000000040000000003000000000000000008414000721240200000c0102
  | 7, 12 => 0x6008200115310804000320a40200000c01020000000000000c0310800000502c402000000210500000600820000000000000000000000005806201000000000180000028408006018840200058c4201000000000380000000010006018840200000c01020000001081000000184140000180204000000a1020030886900800000000000000000002000580e201000000108100000000010000002c20a0000000002
  | 7, 13 => 0xb08100000058414000028820a00300c42050000060081000c1300808002a8a84020000000002000004008300000058408000002420400000c0104000000000280002058804000c8a840200000c01040018a621008000000000400000000080000000003000006008100000000008000520a40200000c0102000000508000000000010002c81c40200300c4201000040b1008001640480400c21aa40200000c0102
  | 7, 14 => 0x16018804000002420a00300c42050002c82900800c0018804000002420000300c420100000000008000000000c000018020400000c0105000002a88100000000000002c81c40200300c4201000006008200000018400000c81c40200000c01020000000002000c031080400001802040000016105003220b1008000e30080400000000060000915201000000000280000000008000000c20a0003816201
  | 7, 15 => 0x407100800553008080060188402000000000600000600810000000001000000000080000016105001806210080019038804000001420400029152010000005081000000000040000000000000000210200000620800000645480400000000060000000002001806210000000000010000001c2040000000007000002a8810000a0588040000180204006110d201000146010080000000010000018020400038c4201
  | 7, 16 => 0x300408000000420000000000020002c6010080189058804008c98840200000121000021a6210080000038400000018020a00000c0102000004a88280000000004008c81c4020000000001000000000000012058804000001c20400000c0105
  | 8, 0 => 0x4288080000000010000001c200000000000000000070808000004841400000000020000000000000000000000000000008000020a2020000000004000000000080000000008000000000800000000000000007081000000284080000180204000000000100000000010000000000000000000020000000000000000000300000008408000000000000000000040000020880800000484140000004200000000a101
  | 8, 1 => 0x28000025441400000000040000016102000000000080000048404000001c2020000000006000004a8808000003840400000142000000016101000000a8808000000000c0000000000000008110100000030800000000001000000a82020000000005000000b08080000018404000012a20a000000000200000000020000003840800001822020000000004000000000100000300404000002c20400000c0101
  | 8, 2 => 0x100000008404000000000a0000000001000000908000000000010000000000a0000012102000000708100000048404000000000a00000c4101000000000100000000010000002420000000121020000000001000003104000000000000000010d10100000000020000000000400001a820200000c51010000000000000000584040000000006000005510200000000028000031040400000000040000055102
  | 8, 3 => 0x80880800000000040000000008000000a101000004a8828000000000800001882020000000004000000000080000000014000000000000000c4101000000108080000058404000001c202000000000500000000010000000840000000000040000012101000000b0808000031040400000000040000002100000006008080000038404000018820a000000000500000000000000030040400000000080000002101
  | 8, 4 => 0x30808000030040000000042020000000004000000000000000254414000000c2000000000004000006208000000000010000002a202000000000200000000008000002840400000000040000000001000000000100000300408000000420a000000000000000030808000000001000000000040000109101000000708080000300408000018820a0000000002000004a8828000031040400000000020000000002
  | 8, 5 => 0xb0808000003840400000000040000000005000000b0808000000840400000042000000000004000000000100000038404000000c20a000000a102000000000100000000014000022a2020000000005000000908080000310404000000000a000000e102000008a88080000008414000001420200000c4101000000108080000354404000001420000000000040000007080800001044040000004202000000a100
  | 8, 6 => 0x100000058404000018820a000000000100000000008000000840800000aa204000000000200000090800000031040400000142020000006105000000000200000000008000000c2020000000005000000908000000038408000018820a000000000200000000010000002840400000042020000000005000008488080000048404000018820a0000006101000000000000000000014000000c20200000c4101
  | 8, 7 => 0x1082800000384000000000004000000610000000000028000004840800000000060000000001000000108280000058414000020a20200000c9101000000508000000028404000000000600000000000000000001000000000100000004202000000e101000006288080000000010000018820a000000e1050000003080000000000000000000002000000a102000002088080000000000000000000a0000002102
  | 8, 8 => 0xb0810000041441400000000000000016105000000b08080000000008000002a2020000000001000000000000000008414000018820200001091010000060080800000484040000000000000001610100000000000000000001400002022020000000004000000508080000058404000000c2020000000005000002088280000000014000018220200000c4101000000000200000154404000000c20200000c0102
  | 8, 9 => 0x428808000031440400000aa20400000c01020000000001800000084040000000004000000000200000000010000001841400001802020000012100000008688080000150404000000000a00000061050000060080000000000140000202202000000000200000000000000004840800001802000000000000000000b08100000404404000000c202000005510100000000028000000000800000000040000095101
  | 8, 10 => 0x6008080000310404000002c2020000000004000000000100000300404000000000800000000030000000001800004544040000000000000000000500000010810000005840400000000080000000002000000000280000000008000018020a0000006105000000000100000000018000002c2020000000005000000108080000000014000002c20200000c110100000620808000005841400001a82020000000002
  | 8, 11 => 0x908080000008404000002c20a000000e100000000000280000018404000019220200000c010000000050808000000000c000001c202000000000100000000010000000000400000000020000000002000000b0828000000001000000242020000000000000000708080000018404000002c20a000000a10100000000028000030041400001802020000000000000000b0808000001840400000000040000000005
  | 8, 12 => 0x708080000300414000000c2020000000005000000000200000354404000002c20200000c0101000000000000000038414000000000a00000d5101000006208080000000008000000000000000161010000005080800000000040000102202000005510200000000010000001840400000142040000081101000000000000000300404000001c20200000c0102000000b081000000084080000000004000000e100
  | 8, 13 => 0x4a88080000048404000001c2000000000004000000000000000000008000002c2020000095105000006008280000038408000002420a0000002101000000000100000000010000002c204000000e102000000000000000038414000001c2020000000005000008688080000000008000000000200000c41010000000002800001544080000014202000000e101000000000000000000014000018020a0000000005
  | 8, 14 => 0x30808000000000000001802020000000002000006208080000058404000000000800000c910100000000010000005840400000000080000109101000002a88100000000004000001c20200000c010200000000008000030040400000142040000000000000008288080000000000000000000000000000030000003080800000000080000000004000000000100000000020000000840800000000040000000002
  | 8, 15 => 0x108080000048408000001c20a0000006101000000000280000048408000000000a000000e1050000000002800003004080000000004000001210500000848808000004840400000000000000000002000000000200000038404000020a2020000012101000000000280000000008000001420200000c41010000009080800000284040000000002000005510100000828808000000000800000042020000000000
  | 8, 16 => 0x86880800000084080000000004000000000200000600808000000000000000000040000000001000006208000000048404000002c2020000115101000006208080000000010000018020400000c0101000000000000000214404000001c20a00000021010000000001800000000140000102202000000000500000868808000035040400000a82020000000004000008088080000028404000022a2020000016102
  | 8, 17 => 0x8000000000100000208808000004841400001882020000006101000000000180000018404000001c2020000012101000000b0808000000000800000142020000000004000000000280000000010000000000a000000000000000090808000001840400000142040000000005000002a08280000038404000000c20a000000e10100000000010000000000800000000040000006101
  | 9, 0 => 0x40000000000000000000000000000008000000000000000000040000000001000000000080000000008000000000200000000010000000001000000000040000000002000000000100000000010000000000400000000020000000005000000000280000000014000000000200000000010000000000000000000080000000004000000000500000000008000000000400000000020000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 6 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 7 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 8 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 385 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 385 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 347 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 347 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920917907020447938412969721856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100574__k11_aux

theorem PEqualNP.Outside.V_meta_100574__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917907020447938412969721856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917907020447938412969721856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100574__k11_aux.upper, PEqualNP.Outside.V_meta_100574__k11_aux.lower⟩
