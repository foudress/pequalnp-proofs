import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100966__k11_aux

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

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfcfcececf8f800000000000000000000fcfcececf8f800000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffcccccc88880000ff00000000000000ffcccccc88880000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccf0f00000ff00000000000000fffcccccf0f00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0a0a0f0f00000ff00000000000000fff0a0a0f0f00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcececf8f80000ff00000000000000fffcececf8f80000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_119
def pairsG : List (Nat × Nat) := [(19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 84), (81, 83), (81, 85), (82, 83), (82, 86), (82, 114), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (100, 116), (112, 114), (112, 116), (113, 115), (113, 117)]
def r1sG : List Nat := [19, 20, 21, 22, 23, 34, 35, 37, 38, 39, 50, 51, 52, 53, 54, 55, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 80, 81, 81, 82, 82, 82, 96, 97, 97, 100, 100, 100, 112, 112, 113, 113]
def r2sG : List Nat := [83, 84, 85, 86, 87, 98, 99, 101, 102, 103, 114, 115, 116, 117, 118, 119, 98, 83, 99, 84, 85, 101, 86, 102, 87, 103, 84, 83, 85, 83, 86, 114, 98, 99, 101, 101, 102, 116, 114, 116, 115, 117]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [124551440782419]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0003ff83c0fc00fc1f0e00fe3ce7800e3c7cf79c186cdaab57ffffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0a97ff83e0fd5afc1faf15fe3ce7953ebc7cf79c38ecdaab57ffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 83), (24, 56), (25, 57), (26, 58), (27, 59), (27, 91), (34, 98), (35, 99), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (66, 98), (67, 83), (67, 99), (74, 106), (75, 91), (75, 107), (81, 83), (82, 83), (82, 114), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122), (96, 98), (97, 99), (104, 106), (104, 120), (105, 107), (105, 121), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [19, 24, 25, 26, 27, 27, 34, 35, 40, 41, 42, 42, 43, 43, 48, 49, 50, 50, 51, 51, 66, 67, 67, 74, 75, 75, 81, 82, 82, 88, 89, 89, 90, 90, 96, 97, 104, 104, 105, 105, 112, 112, 113, 113]
def r2sG : List Nat := [83, 56, 57, 58, 59, 91, 98, 99, 56, 57, 58, 106, 59, 107, 56, 57, 58, 114, 59, 115, 98, 83, 99, 106, 91, 107, 83, 83, 114, 120, 91, 121, 91, 122, 98, 99, 106, 120, 107, 121, 114, 120, 115, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [82648514115682, 47396227867192, 82580064057427]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x69e792c2
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ac0c0c0c0c0c0c0c0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2358d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31bff3cf9ffffff00000ffc000fffc0f03fc0fc03f0f3e3803f3ecc8c76cb2b50031bf00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55f5fff3cf9ffffffa28e1ffeb2dfffdefa3fd2fd73faf3e385ff3ecc9cf6cb2b555f5ffa28e1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 86), (70, 102), (74, 106), (76, 92), (78, 94), (78, 110), (80, 84), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 22, 24, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 74, 76, 78, 78, 80, 82, 82, 88, 88, 90, 90, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [84, 86, 56, 58, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 62, 110, 56, 58, 114, 60, 116, 62, 118, 98, 84, 86, 102, 106, 92, 94, 110, 84, 86, 114, 92, 120, 94, 122, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [50707698963512, 85891534174292, 85959984298082]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007fff00e03f807f00ff1e3c7800fcfc19807778e2f300336ee6dbcaffffff800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea4cffff5cf53fb37f6cff9e3c782bfcfc5995f778e2f32af36ee6dbcaffffffd493a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

def isoMv_125 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (74, 106), (75, 91), (75, 107), (76, 92), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 83), (81, 85), (82, 83), (82, 86), (82, 114), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (100, 116), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 37, 38, 39, 40, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 82, 88, 88, 89, 89, 89, 90, 90, 90, 96, 97, 97, 100, 100, 100, 104, 104, 105, 105, 105, 108, 108, 108, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [83, 84, 85, 86, 87, 56, 57, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 101, 102, 103, 56, 57, 58, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 56, 57, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 83, 99, 84, 85, 101, 86, 102, 87, 103, 106, 91, 107, 92, 93, 109, 94, 110, 95, 111, 84, 83, 85, 83, 86, 114, 92, 120, 91, 93, 121, 91, 94, 122, 98, 99, 101, 101, 102, 116, 106, 120, 107, 109, 121, 109, 110, 124, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [119199742776421, 51811521882680, 98197656196179, 98197605529684, 124632859621474, 99279987627091, 87063807670373, 110438262847572, 86995357546579, 115789539726437, 99340117172819, 124551255767138, 124551575526483, 118881194752092, 119088073619557, 87063807670370, 60711130784312, 46567367332920, 60710861427768, 31251512910392]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 22
  | 6 => 190
  | 7 => 933
  | 8 => 632
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x669579e1112afe04
  | 5, 0 => 0xffb9aa52c851b8f4c11d31abb9f79661b2441aa8a578df4f9061b19d8e5bf86b81f862086660ac35645d6f475005db654fa9471c4cb901cd2ac82a391f65992d1f54e0f714d31e79148ce0d0110480140647adee05c39fe7
  | 6, 0 => 0x3342ed6b3132229e30d6b87e2ff42acb2e5366872e460b0f2cdff24c2c0753bf2bd703092967ce092896356628177ae7269feace2540b77c24d2b392246fedda246de0af245b5985232f8d6f21fe232b2103560a20e5586c1f8dc9211e6f0eae1dbbf69e1d633a601c9472461bb3d57419b10e891826aeb817f6bf5a1723ad1b1616c109144640b813ecee3513c12e6e12760eb211c2b8341142d6d41063bff30fc94a810f16fb550db140450b94a7530b46f0ce0a2f024c09d210e409adeeda09a901a9097a6dec08edc28e080fd02b067e7969054da29904becb9e047c4d1003eb20ac0396e73302b7c89102180f8301e21a6a01c6b55201b1e652003fdc58
  | 6, 1 => 0x81daf974805a86237f54d1e87b7054d57995f4ac78c10bcb778e6eb976f8ecdb765d190576491fe37376e2777009635a6f1c74b16ec8257d6e8238a46dc6e6656d9fed136d63196a6b8b622967981278671b459e6660ac3565c52a706415a84f625ad8f06110f6d75e0cd01e5d3febd55b0e5f9959e39b905960bc74594311d459028a6358e48cc553b4238a5378966b522f30925109be3b4e96d5f94e048c774d2e24f94ccecd2b4b25d52b4b06844d4a219f00473c8087472531d34713d6794710d86c46d9b8fa441901a143b13aa6434625274326a87540c1d77240a780963e7dadc23e36f30b3b423a9039232b6c37ee16aa3701c37136ab4954357901d1
  | 6, 2 => 0xf74b0d6af32562efeed7dafae7e853bce43d74a3e3b4a11be34217c4e21b9f27dbedb9dcdbcd15b3daf6f65dd6079093d5b20becd4cc1858d24928c9c9e00a0fc81ceb48c18e893ec0560409c025cff1bf191d62bbdce0baba1a5619b96108cfb7c44c28b3d276a7b379d734b2c5d611b2536edab1c02771b1347b21af4bde1dae7540e0adf4fb33a618b5b3a50a592aa1b601639f23fa5f9f238abb9e0dccab9ddb6f969d0b7e099a5de6f59912f8319846e5fc974be66f9534b80d91e0d5b68f122ead8ead95518cf978fa8cdb9e198c9852738c7a232e8b72df238b6f35bd89f4fb238902f32a88e8b0f688698c4087738ece82e3f6ce
  | 7, 0 => 0xa6e173a0a673dfd0a61ec200a5779500a4627ff0a35e04f0a16031a0a15f3e70a03363809f56c9e09c7034909a901a909928d3a098f4acd0963dc6e0959526e0947328e09380fd408ff05a508f8750808c240fe0891d3ec0858b50d0802870e07c502a807b3f6a5076ca8b50758499e0756cae5072f7f9a06eb86ba06e6a5af06e007f306cb4f90068504fc06702c4b061fa53005f27b27058b0cfc056ba037054da29904efe59204de04dd04d4c40c04cba9b504c274a2048b09aa045ad592044817e304359a7403ac647f037b898703652a7203550b8502ff5ee202d6b59702c3a51a021850cc0209e45301d9bbc6010c7b6f0104198300e3454100bd3370
  | 7, 1 => 0x179f56e01776e90c175808f01752ad2f174e236c16f4d72516b96edf1687892f16672ff0166030cc165ad6cc160187df15e1007b15c96317159bd4741557faf4152e33751524509814e9bf2214a27132147ae8ee13db80c413cca60e13b644a2137d159a135ca78113525e141335302c12cdc20112373fbc1217d218120d0f3e11b81b0611af082f118dea88114521371129b4bb110d86001100ace410c2f5051092fa65101d8e9e0ffd77280facef040f4dab8f0ec829ed0ebfc89f0e9ae28d0e25d8790e204cb00e18e35e0e150fb00d3044cc0d1cb5990cde70a10cd582ae0c6102920b5267ab0b37ca880ad222a80ab1d04f0a91bd830a8e0b530a7ddde2
  | 7, 2 => 0x22cbbd5722776461224f8cd6221cbacf21b89a8621af3d442192358f20d7c66920d44a1520ae5540209f5c86208e2214208cfc25204a2fe5203127332022bf7d2014f6c6200418631ff036351fdd55ed1fb56d7a1f5c86281ebd8a761ebb6f221e54eed61e4bb9171df8bd821df416091df2033f1de9b2d51ddda8481dcbd4a91db97ebd1cfffb461cf51ab41ceb37d71cadccc41c748d341c71e4881c355ec21c1b4f211c0f84c21bf5e1041bd7173a1bbca6341bb3d5741b688d7e1b56186d1ae187861abab8251a8af6b419a4fbc219a3b797193520121910df2a190d62d6190c087619011df918e4ea4e1815c0da17fc2e0c17f3691517bf34b417b81d93
  | 7, 3 => 0x2ca68d6a2c8aaf842c76e7bc2c6d3d172c680b9e2c0bc31d2bdcebf62b8c9e672b895bc02b6264c42b57f9062b41ce8e2b2ee6b12ae9ebb22ae907422adb17f52ad287a52a9d14172a6230c02a5c92ff2a30658a2a06d64b29e3487529aa9657296ceded2931c02929018c1128f4c9af28b48a2f28a985ec28727a44283e128927e9a6bc278b7ca52773b8db2734403a27240e7a26668a43265d76572650a4c8261dc40d2605cd0d2604191425fbf88525ddddd225c8bcd825a9658c259602d1256ffd4a254d36b0252a219f251ff9a024dfa62b24c6e285249ed592246cacb8245b598523daaaca235ca74e233bb589231151c222fe1ce922ee679722e70757
  | 7, 4 => 0x3538dd263535c065352c5bc1352a87163523bd5134f5a8ff34b1ebf234a3be49347febe2347ab70e3441319e3422af8e33a2557d33a0c5fd332092d732d8423c32b0d2f13293c93d329222e1328c050d32865e7f328181fc327dfa0532698501325fc724322ea59131980a4b318250eb311bb38730f8a76830f777aa30ea050630c1874830773b9f305d900f3029bc5c3018180a300855542ffeb4462fe7fe902fbed9f72fa77c282fa1bc442f996bda2f60310a2f5f6fd42f4f3ae72f3605002f2ce4cc2eea13e72ee22eff2ec3067e2ea2529b2e5aef112e30869a2e2d98992e17c79a2dfeff862da4c5112d6bd8602d6574822d25a05b2d0e656c2cc663a7
  | 7, 5 => 0x42669154421a610e4209882941e6734e41dca50e41d1236f41484fe7412a71bb4128b85840f555e2406732c94062af314043898640383abf3faf4df33f6e21d43f66c3a93ef440913e7ea2cb3e64f3fa3e43a00d3df1af803dcb41623dab0aa53da1925e3d8a41553d4e2d983d3953f53cabcc2d3c763adf3c6f7c3c3c1464d73c0b48e53be1c4953bbfd1513b8dcaae3af7f12a3ae77a163a6dfa2b3a5a8dcf3a15bdcf39f0b0df39896197398168a83960c47f395d73d2395041b73927368d39260b2a390150a338d11d01388cd087386169bc38153caa37e2abb7378e1405377e35a036cf0b3336c96b7d36c2c61036b4cd4d36ae23583652973f3582d567
  | 7, 6 => 0x507963dd50495e424fce385c4fc6a8b04f3dc68f4ebea1d94ea78b9d4e8f5bf94e8b04ec4e6d26c04e4888c44e062f8e4e04f6154daf738d4d745a754d00fea84cf86a7c4cd089404cb0d6d94cafc42b4ca055284c905d3b4c83a5fa4c5d378e4c5cf5284b96cca04b5bdbda4ad8304c4a77870c4a39303b4a2528ee49b231414982a83a495a9597494dc8ea494aa0a1493bd0c7491384b748eba98648e1b98148d1af4748a074f0485aadf0484b38dc48471d1646c41dad46250cd245cf858c4598f8e7455f45b645553f88453b952144f1bd3d44e89d09446036eb445e0ad843f9addb43d5c85c434ed347434e2aa4432d4a3a4305b75b428bfec142671da6
  | 7, 7 => 0x5e087dba5e0501665dfd2e695ddd122b5dd98a345d745ae15d095db55c45c1fc5c4423e25c09abb45beec3b25beaa7ec5bc1c96e5b8b3dc95b70dd165b5bdba75b2f385c5b1afdf35af9d14a5ae63bb05adb56825acaf7bb5a3f1ea55a25d2055a1bef2859fde2ca59b96e7759a76ea1595a8fb5593190ac59264eec5911a69158990b0c5876c3c1586e969a5835900e5821f3d657f23d15577cac4656b5173b56b3e7e0569d4a9c55eca32755cf1240556ef3b35539e7a654aff8ce5497707f549072755442c4755422d80d5410e65d53fe502253b74a9a536a91e25336fdd752e892b3529eb8125250a4395249aa2d51a82dc25141d9ee5104b3865091884c
  | 7, 8 => 0x6ec677196e93a4626e295eb96d5cf94d6d3864836cf2899a6cec92016ce793366c8448876b47c2456b34f9f16b12ba756af397156ad57c626ac05b686ab70fe66a5d6d8d6a246d9a69837526697efa90691b674b68cf74db68c9207468c8a28a67cdcc3e6781331566e948406688032766028f3c65a3f96a6566451d6524d4b464e7d4c5645d12ab644e049c64010962630a18df62e9a1cf62d1bbfe62c37339627c9cab6248593a6236c44d61f799d661c4ca09615284dd6150bc8e6145a553612176f46107235261031a1960b4ef9f60946d55602730d05fe289695fd6473d5fa68f6e5f57bf115f086dfd5f0410315ef789045ef28c9d5e21f32a5e20bb49
  | 7, 9 => 0x7dd76e347d996a0c7d2177ed7caee35a7c79d1c67c5e48357c4de4f57bd4fcb57ba4ee717b6994847b4e07a07b3f20127af6e92c7a18cae87a11a3c67929a61478cfeaa478c5d11c78af36c178975718788830f1786ac26e783dceec7818316777f5cd5477b1a93777b14e7277a1618777808246776d562d77015d90768628ac76491fe3762f0d4975eb62dc75c726ff7567283f754a76b374ffc07c746f14e6746eb095743ee0ce73a2ad457372886073528da17318b35072fb49e772b66a1272562a0c720a9f8c71ee1d66715faa2e715f0c5470b1481870abd6ca708c04e0703d20ac702f26526feafa706fe18a426fc74e8e6fb99b076f0d31046ed685a0
  | 7, 10 => 0x9110daea907799548f156fc48eef412e8ecedc898ec5d16a8e8f31768e7adc4b8e6aeefe8e51afca8e2367cb8df9a34c8db185918da15e9c8d87d9978d44168d8d391bff8d31ab898c5bbf9f8b7186288b240d1c8a9f34e18a344baf89fc1541898c180c8959ec9e8951777288dc4f8287c5dd0987bc1b0786cc72ee86c2390086a6bff6868e9052868ac88b8687d549867f203586543c5d8647bd1d8645f25585d9911b85ad787d848f9194847892e483bdb7d7836bd5b0835d25dd83134f6282c7909582af60f182649a208218446382039ca68142ead88138274680b062338096d1e380761e007fa2c0f47f7740317f0d5c5f7eb5b3787e09bf007e091308
  | 7, 11 => 0xa443ff5ca3d3bf86a3a801bda357bc29a2feb719a2ed63c6a2d4b0bba2d128c4a1f52c42a1cdfa4aa1c4a359a17e2ee9a13bc272a0801229a03607f49f7e5b969e55863e9dede79d9d94ea5e9d8b78239d68ba619d487c209cf576d99ca4ddc49c6c5b109c542b6c9c39a28a9c0dd3d39c0cd8479b9919d19b8ef1369aff38ec9a9a9c9d9a5d01ff9a552cae999e74a499774455993a6305991a769d98d5e95c988348d2987606ad9846992d97cdb1f8979be6c2979656a2973b71e697014a57966c1a709631d63d961507249606b4f095738f3a94b35c5a94b2bf2992cbdb9a9248a434921a00729217c6c491c827d0919a97cf91748ace9135bf6c9113a2ba
  | 7, 12 => 0xc0d6131ac0560409c05413ebbff84702bfee87bcbfd40b25bfba1f23bf0c4115be455becbe001364bda6d551bd816734bca947c7bca8ed02bace1b3bba1a5619b94cd0e8b9113bbdb89a4bd5b84b57f0b7ae08a2b7a1f54db63c00ebb5f12616b54488cab47ea17ab4098ec8b350a29bb2b65ccfb1dab064b1c98c10b1abf6c4b17be717b0f0de3ab08c44deafc067caafb0dd90afa095e0aeb1f0d4ae322b3fae31beeaadede56aadc0bf04ac9d4b7eac65e7a8ac2a84c5abc3169aab983b43ab392a54ab2b35feaa5056b2aa0b4670a95088d8a8f94be6a82e5aaba6d67604a6bbc2efa668c145a53e5d47a51066fda4de9bc7a4d55030a4d02f53a44f2b4a
  | 7, 13 => 0xdebaf748dc3e8f5edc185a64dbbe72bfdabc7c5bdaa84752d9ec8cf9d8d973fcd8b3a6c1d7f715ffd786c149d723b091d6e6c563d66a4724d654ba97d64c5e49d600ba5dd5669d3bd43ee6d4d3bbcba1d3984e2ad2c617f7d275bea4d26f38afd24a3b68d17678aed130158dd0d19668d045cd86cf9b1b1bcf06dcc6cf007eb0cee22606ce85770ace4d9d2bce143b7dcd96c8f0cd679067cd3d5fe9cd1e72efccb0237dcc88d239cc478247cb48f4f9c91f10f5c854c46dc825cba5c81ceb48c800b15fc5f8d7a5c57678aac56630fac55a2346c5464492c537b917c53154c8c47e3942c4198dc8c3a503cdc3246cf4c31dbbbfc285137dc17e92afc14a74a5
  | 7, 14 => 0xffdf9f6afc5978d2fb160008f8d54773f7e64020f708bf65f4a87c20f4809262f3667e36f3643e79f270447af254c6eff0af8180efaf3afbef34c5afed4b5bdbea86bbddea25cb53e95de944e8d515bce8aaa14ae7f9ecdfe7759e87e73c13c8e668c321e603d098e4d7559fe3fe676ce3d9d697e3b4a11be356e414e2a5312be1ed1569e13c0a65e10e2e7de02326e3deea97d0
  | 8, 0 => 0xf3ad1d20f0eb80d0ebf39420dadfa5a0d3268a60cd5cba30c773f860c5d09e50c51f0e90c3965cf0bfe0a830b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109b19a3509362f25092d7b59090539cd08f35af2088e2d48084ce464082f42f207c4f17b07a4118e078c2302074f5184072f7f9a06f8520306a7e25c069910f8068a0226068504fc04f8aa7204c06354048b09aa0455b239039fa6b5034fb32f0335e21d030b9f2e02c61e3b02b2e7c0029f3d0302211b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1f1de2f31f150aab1e1f0c7f1de9b2d51d6cc1251d29cf891cf51ab41ceb37d71cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1afe2ed51ac0a6871ab270b81a8e34071a8a871e1a69146e1a3c9bce19d9378519cec22119adf713190c087619056fde18f6971718d249fc18668b02179e925317483212168f19c115ecdf7b15c9f8f41526407d151fd8b114a557e0143b447a13e03d4013d5d67113b9b2991398ef50137eadc713741cbf136e7e0313525e1413172ba712afea60127e084312125046120d0f3e12034bf411f2fca411aa665d11a74fbc118dea881134d98b10cf47f71081f41a100673930ff72b020fd78a7a0fc3b1df0f5b4b4d
  | 8, 2 => 0x2e5ad0f42e4d59812de250752dc2dfc42da4c5112d9c2f0a2d8fa4172d8ab2772d85324f2ca68d6a2c75d4d22c54b4db2c07c3d52be60a062b7606152b6276682b61d0852b1fd4852adb030f2a92cbe42a56ef152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb292cd5a028e43b1e28d33cda28c93b4a286ba29d283e128927e9a6bc27b71d742770017726e82b0126b24756263c19f42629e4ba2617efd5261184d22603f20d25b8ea7e25b09a142592bbe825050bbd24c6e28524582c84242898c82406283b23d66c0122cbe4a522628db6224ab559211ed87820e76f1520d7c66920d44a152073dbac1f6c42e51f598dcd
  | 8, 3 => 0x42b3a25d4273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41484fe7404f1c0b404bf1993fb6052e3f96d4a93f6bf1183f3c68383ea9d6383e8e344a3e70b6583dd5d1c13db6d5af3d79f0be3bef7fd43ae77a163acd677c3ac240543ac0c3fa3ab9038339a231d338e1339038b5980338066d963799a41a37599ab23758d8c136b8da2f36703f893621d650360eea82360b263135d682b2357b3705352c5bc1351f28e7342ef2dd3415ef49340a2dc33396ca93335439d7330fd5ca32f7a62632b0d2f1327bf053326090e2321af59831e4c1ee316461b0313616a930f8a76830ef0df92fa0f73f2f0cf3a02ecb0af82ecb07db2e816181
  | 8, 4 => 0x5c09abb45be9bf4c5b642e405b03cc9f5abc8ed05ab837c45a659f515a5db14f596d879458afec9557273c3756cab36256bc14ea55802c5954faa4b654c402305497707f548865cf547a381d53a138d552f4ce405288adbf528778155259d3f65214412e51e8ca4851b693ab4fd860234f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984e8b04ec4d8b8bdc4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864a3e124249f943504982a83a4881287348729a87485d335648262bfc47b97a1f47aa8650479eb2bf4747e7a84729fcca4719203d467d24f34674aa7a465f8381462e36a1462a81b745f2116545c4a49d44a1f912443d19be4340ea8c431145a4
  | 8, 5 => 0x6ddf9bf86ddf391b6db13d6a6d4e497e6c9dac1a6c6fb5386c53776b6bdfc9916ab65cf36aad1ab56aa6156169a020e96990f250698745fb692341af6905f1de685b54946820446d67faecc967c38335679d2e7c670c27f966b03c9966a00faf668492776633c4bb65a3f96a65a07173658d4dec6589e6d0650d018564ea79b1648b31c7640b0b2163edca6b63e0daa363c0dad36379968f632cf89862f571bb62e4a82462df2e226256236e623d59bb61c4ca0961aab76f612176f46119ebcc60de9ed75ffebdc45f0070025efb95e65ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645d5a6afc5cd9d4965ccd19515c99a7b05c4f4d0e5c19f364
  | 8, 6 => 0x7fe33ba27f7890767f4caa8d7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e22d36f7ddf8e827cd1c3137caee35a7c5139427c35fc257c0430ef7bf5a68f7be7163e7be06ce07b71e4607b6994847b4f81ea7b4906297a915ed17a7d51517a72d5957a4a86af796de2c778e8b0d578684b4e781bbe8877f911f877e702e177b1a937778082467761408c7703944876f5200b7665f6b4763302ef75a33844757993917546e97a744b2fc67433b9e77432ac4a74202eff7404923073effae7737e3fee72f0848b7261ed79723112c2712eded37124643070c409cc709f29e0709007b3703826c06ffb47d66fe72bac6f08a1796efb5b9c6e9f6f31
  | 8, 7 => 0x9fe86e8d9fdffdca9e3da5289d74f3089c35912b9b2729919af4a6149ac5a49b99f3538199b0d3c29980045f99563c299953801d98a02c33980b9786977ecc11973e1753972cc7c8971b78fa9676bde99631d63d946db52f943c37c093ef512a936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e7690f3b9b090bdf75290bb5efa904481bd90063eec8e51afca8d9263128d7d2b808d6196138cf9d90f8cf5db518bf9ac1f8b240d1c887fc317887d9a7e873e452386b0ee8f8679d8ee863dcb3485e9baae8529b7e6848e733984833e2e8379858d836bd5b082bdd06b81cb3c7181825f1680f8674380bf2f298096d1e380761e00805cdfa1800163fe
  | 8, 8 => 0xc6ac745fc665ab70c57678aac4c3a943c401c7bcc31a71ffc2f82f95c1c961a3c1a17268c0b1d38bc05ae385be3cff8dbceb6dddbca947c7bca76cc7bb314856bafd5248b9a197a3b94a71c2b917cd8fb893fc46b7f3667ab777c4cfb54ee1f2b5416367b38bd90ab36f1e86b3491b5db3294770b2eae545b2840b19b1b9b89cafb0dd90adba9d43ad3efc7bac040c56ac03c689abdc3790aba938e9aba72f48ab623f55aa913bfaaa8f5ebaa9dcb0daa9167427a89c5e09a87d0737a854886da7d6ccb2a7b45779a69ea38aa6132c8fa5b90342a5979a20a53e5d47a4c972f6a4bc5e18a46f7ccda3d3bf86a3bc95ada2b5914ca1817081a11191f4a0cdf1f5
  | 8, 9 => 0xff26a433f4ea3e47f4a87c20f3e99500f2721ab8f16dda4df0e506c5ef463ff4ef3c85c6ee5c5056ee2ab061ed235708e8d515bce6c9add1e5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e2699555dff6d8e6df995cf2df752a01deea97d0ded08536de8fe568ddcd7784db9cc1d4d980a4dad8a058a1d64c5e49d6069045d56ac50dd54d50f2d4950c5cd4289873d4029aa7d3261dd9d2ef6187d292fa8ed1bae1c4cf7e006acf2bfc21cf1e1ca8cd8669b3cd75390ecd3d5fe9cb0bf4d2cacc134fcaada87dca6f605dc8281008c81ceb48c7bf2e41c79af264c749d4ec
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784d54d50f2d292fa8ecd3d5fe9c2f82f95b777c4cfac905a35a11191f49222e770904481bd85e9baae7f7890767be7163e7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c13d421e4431caa44b2eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303fffffffffffffffffffc0000fffc0000ff000000ff000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafcfcfcfcfcfcfcfc0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fcfcececf8f8a8a80000000000000000
  | 0, 1 => 0xcccccccccccccccc0000000000000000fffcfffc00000000ff00ff0000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000fffff8f8f8f8f8f8f8f88888888888888888f8f8f8f8f8f8f8f80000000000000000eeeeeeeeeeeeeeee0000000000000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffffffff00000000000000000000fffcfffcfffcfffcff00ff00ff00ff00eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0fcfcececf8f8a8a8fcfcececf8f8a8a8ffffffffffffffff0000000000000000fff0f0f0f0f0f0f0ff00000000000000
  | 0, 3 => 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8ff00ff0000000000ff00ff0000000000ffff000000000000ffff000000000000f0f0f0f0f0f000000000000000000000cccccccccccc00000000000000000000fafaeaeafafaeaeafafaeaeafafaeaeaffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00000000000000ff00000000000000
  | 0, 4 => 0xe8e8e8e8e8e8e8e80000000000000000f0f0f0f0f0f0f0f000000000000000001515151515151515151515151515151500ff00ff00ff00ff00ff00ff00ff00ffeaeaeaeaeaeaeaea0000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8eeeeeeee00000000eeeeeeee00000000e8e8e8e8e8e8e8e8c0c0c0c0c0c0c0c0
  | 0, 5 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf8f8a8a8f8f8a8a8f8f8a8a8f8f8a8a8aaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ff00ff00ff000000ff00ff00ff00000000000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000
  | 0, 6 => 0x3333333333333333ffffffffffffffff55555555555555555555555555555555ff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000cccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33ff000000ff000000ff000000ff000000
  | 0, 7 => 0xff000000ff000000ff00000000000000ffffffff00000000ffff000000000000ccccccccc0c0c0c0ccccccccc0c0c0c000000000ffffffff0000ffffffffffffffff0000ffff0000000000000000000033333333333333333333333333333333a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff00ffffff00ffffff00ffffff00ffff
  | 0, 8 => 0xff00ff0000ff00ffff00ff0000ff00ffffccccccccccccccff00000000000000fff0fff0fff0fff0ff00ff00ff00ff00fafaaaaafafaaaaa0000000000000000fafafafafafafafafafafafafafafafaecececececececececececececececec00000000ffffffff00000000ffffffffffccffccffccffccff00ff00ff00ff00
  | 0, 9 => 0x3300330033003300ff00ff00ff00ffaaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc0000fcfcfcfcf0f0f0f00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c00f0f0f0f0f0f0f0fffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f
  | 0, 10 => 0x5050505050505050505050505050505ffff0000ffff00000000ffff0000fffffff0fff000000000ff00ff0000000000ffccccccffccccccff000000ff000000aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cccccccccccccccc8888888888888888
  | 0, 11 => 0xffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00cccccccc00000000cccccccc00000000aaaaaaaa88888888aaaaaaaa88888888ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ff00f000ff00f000ff00f000ff00f000
  | 0, 12 => 0xff00ff00aa00aa00ff00ff00aa00aa00ffff0000ffff0000ff00000000000000f0fff0fff0fff0ff00ff00ff00ff00ffff00ff00f000f000ff00ff0000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f00ff000000ff000000ff000000ff0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fafaaaaafafaaaaafafaaaaafafaaaaa
  | 0, 13 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fafafafafafafafa0000000000000000a8a8a8a8a8a8a8a80000000000000000a8a8a8a8a8a8a8a88888888888888888aaaaaaaa55555555aaaaaaaa5555555500000000ffffffffffffffff00000000ffffaaaa00000000ffffaaaa00000000cccccccc88888888cccccccc88888888
  | 0, 14 => 0xcccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaffffffffffffffffffffffffffff0000ffffffffffff0000aaaaaaaa88888888aaaaaaaa00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a00000ffffffff00000000ffffffff0000ffccffccccccccccff00ff0000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 0, 15 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaa0000000000000000000055555555555555550000000000000000aaaaaaaaaaaaaaaa5555555555555555ff00ff00f000f000ff00ff00f000f000f0f0a0a0f0f0a0a00000000000000000aaaaaaaaaaaaaaaa8888888888888888
  | 1, 0 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffff00000000ff00ff000000000013131313131313131313131313131313aaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f00000f0f0f0f0f0f0000000ffffff00ffffff00ffffff00fffffffafa0000fafa0000fafa0000fafa00005555555555555555ffffffffffffffff
  | 1, 1 => 0xff00ff00ff00ff0000000000000000000000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00fff0f00000f0f00000f0f00000f0f0000003030303030303030303030303030303cccccccccccccccc3333333333333333ffccffcc00000000ff00ff0000000000
  | 1, 2 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00cc00cc00ff00ff0000000000ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ff000000ff000000
  | 1, 3 => 0xececececececececa0a0a0a0a0a0a0a0ff000000ffffffffff000000ffffffff333333333333333300000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff00fcfcfcfcfcfcfcfccccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 1, 4 => 0xffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f000000000eeeeeeeeaaaaaaaa0000000000000000ffffffff00000000ffffffff0000ffffff00ff00ffffffffff00ff00fffffffffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 5 => 0xccccccccccccccccffffffffcccccccccccccccccccccccccc00cc00cc00cc00ccccccccccccccccffffffffffffffff3333333333330000333333333333000088888888888888888888888888888888aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffff0000ffff0000
  | 1, 6 => 0xffffffffffffffff000000000000fffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff00ff00cc00cc00ff00ff00cc00cc00ccccccccccccccccccccccccfffffffffcfcccccfcfccccc000000000000000000ff00ffffffffff00ff00fffffffffffafafafafafafafaaaaaaaaaaaaaaaaa8888aaaa8888aaaa8888aaaa8888aaaa
  | 1, 7 => 0xffffffffffffffffccccccccccccccccff00ffffff00ffffff00ff00ff00ff00ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0000000f0000000
  | 1, 8 => 0xff00cc00ff00cc00ff00cc00ff00cc00bbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000ffffffff00000000ff000000000000000f0f0f0f0f0f0f0f00000000000000000000ffff0000ffffffffffffffffffffffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 9 => 0xffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccffff0000fafa0000ffff0000fafa0000ff00ff00ffffff00ff00ff00ffffff00fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000
  | 1, 10 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffccccccccffffaaaaaaaaaaaa0000000000000000ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00
  | 1, 11 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000030303030f0f0f0f030303030f0f0f0f0000000000000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff000000ff000000ffffffffaaaa0000ffffffffaaaa0000
  | 1, 12 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff0000000000000000fcfcfcfcfcfcfcfcfffffffffafafafa000000000000000033333333333333333030303030303030ff00ffccff00ffccff00ffccff00ffccfffff0f0fffff0f0fffff0f0fffff0f000ff00ff0000000000ff00ff00000000
  | 1, 13 => 0x55555555555555555500550055005500000055550000555500005555000055550000ffff0000ffff0000000000000000f0f0f0f0f0f0f0f0fafafafafafafafaffffffffff00ff00ffffffffff00ff00cccccccccccccccccc000000cc000000ffffffff00000000aaaaaaaa00000000fafaaaaafafaaaaaf0f00000f0f00000
  | 1, 14 => 0xffccffccffccffcc0000000000000000fffffcfc00000000fffffcfc00000000ecececececececec000000000000000000ff00f000ff00f000ff00f000ff00f0fff0fff0f0f0f0f0ff00ff0000000000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa0000aaaa0000aaaa
  | 1, 15 => 0xffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaa0000000000000000aaaaaaaaaaaaaaaaaa00aa0000000000ff000000ff00ff00ff000000ff00ff00fefefefefefefefe000000000000000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff
  | 2, 0 => 0xf0f0a0a0f0f0a0a0f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000ffff0000f0f0000000003333000033330000333300003333fcfcccccfcfcccccf0f00000f0f0000000000000000000005555555555555555ffff0000ffff0000ffff0000aaaa0000ffff0000ffffffffffff0000ffffffff
  | 2, 1 => 0xfffffffff0f0f0f0ffffffff00000000ff00ff00ffccffccff00ff00ffccffccffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc0000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ffff0000ffffff00ffff0000ffff
  | 2, 2 => 0xff00ff0000000000ff0000000000000000ffffff0000000000ffffff00000000fffff0f0fffff0f0ffff0000ffff000000000000000000003333333333333333000f000f000f000f00ff00ff00ff00ffffeeffee00000000ffeeffee00000000ffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 2, 3 => 0xcccccccccccccccc00000000ccccccccff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff0ff00ffaaff00ffaaff00ffaaff00ffaa55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaa
  | 2, 4 => 0xffffaaaaaaaaaaaaffff0000000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc000000000000000000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00fcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffff
  | 2, 5 => 0xffffffffffffaaaa00000000000000000000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaccccccccfcfcfcfcccccccccfcfcfcfcff00ffff00000000ff00ffff00000000111111115555555511111111555555555555555555550000555555555555000000000f0f00000f0f00000f0f00000f0f
  | 2, 6 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffff00ffffff00ff00ff00ffffff00ff00ffff0000ffff0000ffaa0000ffaa0000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffffff0000ffff0000f0f00000f0f00000ffffffffcccccccc0000000000000000ffffffffffff0000ffff0000ffff0000
  | 2, 7 => 0xff00ff00f000f000ff00ff00f000f000330033003300330033003300330033fff0fff0fff0fff00000000000000000ff00ff00aa00aa00ff00ff0000000000aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaaff00ffffffffffffff00fffffffffffff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5
  | 2, 8 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ccccccccccccccccaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000ffffff00ffffff00ff00ff00ff00ff00
  | 2, 9 => 0x5555555555550000555555555555ff00ff33ff00ff33ff00ff33ff00ff33fff0f0f0fff0f0f0ff000000ff000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccc
  | 2, 10 => 0xff00ff00ff00ff00ff000000ff0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000fffffffffcfcfcfc000000000000000055555555555555555555555500000000fffffffff0f0f0f00000000000000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 11 => 0xffff0000ffff00ffffff00ffffff5454545454545454545454545454545400ff00ff00ff000000ff00ff00ff0000ff00ff0000000000ff00ff00ff00ff0033333333222222223333333322222222fffcfffcfffcfffc0000000000000000ffffffffffffff00000000000000000055555555444444445555555544444444
  | 2, 12 => 0xffff000000000000ffff00ff00000000000000ff0000000000000000000000000000ffffffffffff0000ff00aa00aa00aa00ff00aa00aa00aa0000550055005500550055005500550055fffffffff0f00000fffffffff0f00000ffffffffffffffff0303030303030303abababababababababababababababab
  | 2, 13 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeecceecceecceecceecceecceecceeccffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaccccccccffffffffccccccccffffffffaaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00
  | 2, 14 => 0xffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfcccffffccccffffccccffff0000ffff0000
  | 2, 15 => 0xf000f000f000f000f000f000f000ffaaafaaafaaafaaafaaafaaafaaafaaaffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa000000000000000000000000555555550000000055555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000ffff
  | 3, 0 => 0xffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000ffffffffff000000ffffffffff00000033333333000000003333333300000000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000
  | 3, 1 => 0x44444444444444444444444444444444ffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccc
  | 3, 2 => 0x33330000333300003333000033330000ffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffeeffeeffeeffeeffeeffeeffeeffee00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaa0000ffaa0000ffaa0000ffaa0000ffffffffccccccccffffffff00000000
  | 3, 3 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfff0f0f0fff0f0f0fff0f0f0fff0f0f0eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcc
  | 3, 4 => 0xfffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffff0000cccc0000ffff0000cccc0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffff00ff0000000000
  | 3, 5 => 0xffccffcc00000000ffccffcc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffff00000000
  | 3, 6 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c022222222222222222222222222222222fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfc
  | 3, 7 => 0xffffffff0000ffffffffffff0000ffffffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff00ffccffccffccffcccccccccccccccccc
  | 3, 8 => 0xffff0000ffff0000aaaa0000aaaa000055550000555500005555000055550000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffff0000000000000000000000000000
  | 3, 9 => 0xf000f000f000f000f000f000f000f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa55005500550055005500550055005500ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff0000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0
  | 3, 10 => 0xf000f000f000f000f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18180a0440180802004
  | 5, 0, 0 => 0x1808022002280c04010f811406020f01408a03010040a0450e804181c0da80c04010d011432180b8582aa03010500a04501808021302280c04010904540602080301ea020703418045018040a0b02280c040105021406020082410a070180802055
  | 5, 0, 1 => 0x602008104ea03030304c0f501808022502280c040512011406020081046a020f08842115
  | 6, 0, 0 => 0xe8042e160605580619010044c0f6010782c2b130b5806380602c4c0f61b80c041e0609980602008d84c0f6018d4681619845850010b8c8182b6018082e310604580602180bc0a11601808022f0f84580602008b82c1160e8042e160a8b58502c0b858182b60e8a82e1606055852280085c2c0c6
  | 6, 0, 1 => 0x18088a26078b5806020085c880f6018084826078b586e03010c01826601004864220845806060b8581804601900180b1303d8503f0b858182b601808580c1303d87c010b830743b61405c2c0c120ad80602008f418046018083c0d06011802170b030783b6140042e0c1d0ad806020083472046
  | 6, 0, 2 => 0x18080249050458940301004180f6140042e16270ad83a010b93418156018083c2224845806020f0d84c0f6140042c0c158998060200858982d601808020506011806020092c4c2d62500c0401078b580602060904c0f6018080249088258060200830900f60111c2e1606045806022305c18116
  | 6, 0, 3 => 0x1808a80c1303d80602009384c0f6018082e162984580440061044c0f6018085e051204580602180889211601808020d1b0118060200858a411601808300c1303d806020081422046018080251280b586e03010046c26601808022f0888d83a1e0b858181561f0042c0c1d899806020613c4c0f6
  | 6, 0, 4 => 0x180802600b01183a010b8586c1562f80c040117815806022f1744c0f6018081a0c120118020c059044c0f6018083c4b0609986e0301114182661b80c040c120998041e0b970b61162d00802591303d806022c0304c0f60180802422b845806010b8581856601808aa0c1303d80602008bc4a116
  | 6, 0, 5 => 0x1808444912045806021b0904c0f63480802173404580602338304c0f6009982e16060ad806020088842116010f8020c1303d806021812c18266018080250130b580602061944c0f601808c80c1303d8321d0085c2c15601004c6160604580602061884c0f61b9280602008318060130830160f6
  | 6, 0, 6 => 0x1808e20c1303d83a180b858181560180802701303d80602009bcdc0f6018080226079b580003010040a04501004c20c2083d806060b8581811601808024b1b09980602009b04c0f6010042e163584583a170b03048156018088a361303d806021c0304c0f60e8042e0c1d0558d4020085c2c0c6
  | 6, 0, 7 => 0x10782e682c84583a010b0302a1c61f0042e77060ed8060200908226e6018080234340458060225830482663b00c04011303d8ea190c05c2c1160180802741303d806010602c4c0f60180802731303d802170b030e41160e8042c0c0a8998be030100444496018041626078b583c660b858182b6
  | 6, 0, 8 => 0x3a874020c1303d8061e0602c4c0f60380c0401068318060200834086d601804fe16060458fc010b858181160e8042e160a9f580602008981e7c60180802170b1ed830170b030563b601808f40c1303d80630060ec4c0f6018045e050584580602008bc0a04601808020c3c83d8060200984f00f6
  | 6, 0, 9 => 0x1809100c1303d8060200830381b601808280c1303d8060200a1c18116010050c0c1303d806020090d0a1160180802841303d80602008bc26116018c0180b1303d80602008304c1b6018041a0c0581183a0141934181160180818821303d86e030083016266018c102163784590003010044c0f6
  | 6, 0, 10 => 0x10044449208458060c1202c4c0f601808020c1303d90c900b858188f6018080226078b580602150304c0f60085c2c0c4705591a1d0085c2c0c6140042e16060ad806020b858188c61b808020c208998065845858e0116018046c0b1303d806020081514116140042e16158b5806020085c18896
  | 6, 0, 11 => 0x140042e161b0ad806020090c92046018080294060118060200834082d60180802931303d806020f0304c0f60e8042e164205580602008e44c0f6018083c26078b580602490304c0f61f0782e16060ed806020a03418046140782e16060ad80691180304c0f6
  | 7, 0, 0 => 0xc040106264229d70000c04010b8310a1170000802860b830220f70017c060200858c20c70000c04010b031381170000c04400b8304c0f7000082e1606208821170000c049b0b031328f70000c02170b030161570000c04014d0304c0f700008601606264821170000c041719030481170000802980b030821170000c02174b858161170000c04014b030742670025450010b858182b7
  | 7, 0, 1 => 0x9461e0b858181170023406020085c2c0c70000c04010b0d8222670000c04a250830741170000c04170614048117000087c1e0b8581811700280be03010782c0c70000006020088892116000000602008d84c0f60000c04011a0586c1170000c04010b8313e1170000c049e0b858181170000c04180b8586c1170000c04960b030482670000c04010b264222d70000c042a0b03132117
  | 7, 0, 2 => 0xc70160602c2226700008021724aac821170000d50010b859543b70000c32020c05c2c1170000d52350b858661170000d36170b030168f70000d50300b858183b70029c06300b85818117000c02e160602c821170017c060200a982c0c70000c0401530589c1170000c04010b85822a570000c0401060cc4c0f70000c0417060e8481170000c02900b031321170029004010b85818117
  | 7, 0, 3 => 0x17c06020085c2c3670000c04300b0304c0f70000c02170b2c0161170000802170b210821170000c02170b02c222d70000c020c1d26416117002bc06020085c181170000c54170b030161170000c02170602c229d70000c04300bab8181170000c04010b858082d7000003a010b85818156002b4be0301004189970000c04010b831581170000c04710b858181170000c04450b83074117
  | 7, 0, 4 => 0x83c1706104220f70017c06020085c840c70017c060200858185170000c2c0c4c890161170017c06380b858180b70000c04015b058181170000c04b50b858222d70000c0401418586c1170000c041e0b8d8741170000c04011b264220f70000c04010bad0181170000c04010b83022b370000c32020085822267001d43a010b859081170000c0417062c8220f70000c0401588304c0f7
  | 7, 0, 5 => 0xc040117834180470000c04305c058181170000c04010b858180470000c04011d0444c2d70000c04010b85818b770000c02171b02c220f70000c042c0b0302226700254040153058182b7002b4ec5f01808021770000c04010b0304c087002b406020085c180f70000c04010b9e0220f7002b4be030085c180b70000c04880b830220f7002540602008304c0f70017c0619010042e167
  | 7, 0, 6 => 0x17c06020085c742d70000c0416120444c2d70017c06021605c2c0c70000c042c0b8589c117002815a030100418117000087c010b859541170000c02b90b030161170000c040119030222670025404010b8586c2b7002b406020f05c18117001d806020085c2c117000087c300b8581811700280be03010c02c0c70000c022f06830161170000c04580b8586c1170000c02170b03016117
  | 7, 0, 7 => 0x17c06020085c640c70000c04011a030741170000c04010b8c89c1170000c04180b830741170000c04450b0444c2d70000d7c170b03016117000083c1606264222b70000c02170602c4c0f70000c04010b8302a0f70000802161b264821170000c02175e831781170000c04010b16d321170000c04010b031761170000c02ba0b03016117000082e16062c882117000dc04010b83082117
  | 7, 0, 8 => 0xc04010b8598c1170000802170b1e0821170000c04010b85818c570000860c40b858181170000c04300b8d8741170000d52010b0cd321170000c04010b0445ac370017c06020b858482d70000c0401060e8222670000d22300b031321170030806300b858181170000d82010b858183b70000c040106140222670000c04c00b858181170000c04010bafcf00f70000c60170b030563b7
  | 7, 0, 9 => 0xc042a0b830220f70000c60170b044762d70017c06020085c183a70000c041606090222670000c04010b93874117000782e160602c222b7000a52a020085c2c0c70000c049b0b8311e0f7000042e161b02c821170000c04010b9dc222d70032402c80b030161170000c04c70b031321170000c02170b16c16117000000602060904c0f600008601706104220f70000c04340b03048117
  | 7, 0, 10 => 0x17c0602512842c0c70033c04010b858181170000d9c010bb34222d70000802cc0b830821170000802174b858821170000c040141830741170000c04010b0d84c0f70000d96010b858181170000c04b50b858b61170000c04010bab86c11700254042c0b858182b70000c04ca0b858181170000c047a0b858222d70000c04010b8441e2d7000000602228304c0f600128060200858222d7
  | 7, 0, 11 => 0xc04010b85822d270000da21768030161170000c0401248304c0f70000c041e0b0d8222670000c040c4c890220f7001d43a010b858181570000d8e170b030161170000c04010b03022c370017c06020b858182470025404010b8c8182b7002b406021805c181170000c021702858161170000c04170b138481170000c02900b830220f70000c04170b0d8c41170000c041e0b264222d7
  | 7, 0, 12 => 0x6c00c04300b858181180000c04010b1bcae1170000006020092c18266001d8be03010042c9970000c04a30b858222d70000c60170b030223b70000c04580b830741170035c06020085c2c11700000940301004180f60017c06010b031320b70000c041e0b859ac2d70000c04830b030481170000c02d50b031a81170017c06022285c2c0c70034c04012e031321170000c041e0b858e0117
  | 7, 0, 13 => 0xc041e0b03132117000087c010b8586c1170000c2e0c1202c220f70000c041d008304c0f700280be03010042c3670000c02660b8581811700280060200b682c0c70000c04010b0e5321170000c0440060444c0f70017c06020f05c2c3670025404010b830742b70000c04010bafc1e2d70000c3c170b02c222d70000c04d90b858222d70000c040145858e01170000c04015c9dc18117
  | 7, 0, 14 => 0xc041e0b858e61170016804170b164481170000c021726830161170000c02dc0b858183b70000c02220b030161170017c06022005c180f70025404170b030482b70034c0602008304c0f70000c04015d030220f7001d43a010b858222d7001d43a2a0b858181170000c04010b031b611700008021706104229d70034c02172e030161170000c04010b24d321170000c04010b858227c7
  | 7, 0, 15 => 0xc04a30b858181170000d5202008882c1170000dc20145858e01170000c04670b8586c1170000c04014c058222d70000c02170b0e4161170000c041606265c01170000c04010b858720470000c04010b031be117001d806020085c2cde70000520170b030821170034c04b50b970181170000c040125831321170017c0602008584c2d70000dba010b85818117001d8be030085c2c0b7
  | 7, 1, 0 => 0xc045e0b97474117001d806020f05c2c1170000dc4170b030161170028006010b03016117000042e0c1d02c821170000c04170b208222d70000c04010b859081570000c02170b24c161170000c04010b92ce6117002b4be020085c184170000c3c170b030161170000c04010b9a0b21170000c04300b264222d70000c041e0b858180470000c04180b03022267000082c0c4c89082117
  | 7, 1, 1 => 0xc04170b031cc8f70000c04017285c2c0c70000c04010b85818e470000c04300b858e0117000083c1706044560f700280ec03010042c1170000d5202008304c0f70000c040145858180470000802171b104220f70000c04010b831c611700324047a640581811700324040164030220f70000c04010b96c220f70000c04300b0d8222670000c04d95c858181170000d50010b830743b7
  | 7, 1, 2 => 0x17c060200858182670000d52010b8cc220f7000083c170b031d211701808601710858181180000c040134030222670005c2c0c1202c821170000802b90b030821170000c04010b138222670000d22300b830220f70000c04010bba02c1170000c2e1606380161170017c06e7010042e0c70017c0602008d02c0c7001d43a010b858181170017c06020c05c2c0c70000c02172583016117
  | 7, 1, 3 => 0x80217061044c0f70000c04c70b830220f70000c04300b031321170000802170b030781170000c0416060904c0f7002b406020085c6c1170000c041757030481170000c041e060e8222670000c02170b0cddc1170000802ba0b030821170000c60170b03022ed70017c060200bb02c0c7003ac041e0b031321170000c04300bba8181170000c60170b02c222d70000c04380b8586c117
  | 7, 1, 4 => 0xc04010b984180f70017c060200a0c2c0c70000c0401060104c0f70017c06020f05c183a70000936860b858188f70000c04300b858e61170000c04550b03022267000082e16062c8222b70017c060200831320f70000c04016b0304c0f70000c04010b858261170000c50010b031321170000946170b0d8821170000c04010b859de1170017c06020085c2c4e70000c042a0b85908117
  | 7, 1, 5 => 0xc04400b8586c1170000c04f30b030222670025404010b030562670000c02170b2a8161170000c04010bbc8181170000c60170b030161170000802170b16c821170000c04580b030222670000802860b858222d70017c060200bc42e0c70000c049b008304c0f70000c041e0b8441e2d70000c04920b830220f7003ac3c170b030161170000c020c058444c0f70000c02170b02de0117
  | 7, 1, 6 => 0xc04f80b858181170000c04670b83074117001d8be03010042e0f70000c049b0b85818f770017c06022c05c2c0c7000087c170b0304811700128060200858180f7003d804010b85818117002a402170b0cc8211700280be0301058182470000c04010b83022f570017c06010b830160f70000c04170b031e8117000050c900b858181170000c041e0b03022c370000c04010683114117
  | 7, 1, 7 => 0x280060200830220f700009f6170b030821170000d9c02008304c0f70000c0430060e8222670000802860b858181170000c04010ba4c220f70000c041e0b830220f70012806020f0581811700009a21768030821170000c04010b85818fa70000802170b031f21170017cb4020085c2c597000098e170b030821170016804010b9a0b21170000c04010b8e4220f70000c041e0b9dc18117
  | 7, 1, 8 => 0x802865d058181170000c04380b830741170040002170b031fe1170000c041706380220f70000d50010b030762670000c045e0b174222670000c04171b0e848117000042c0c05904222670000c04010b9a0de1170000c041e0b858227c70000d9c1e0bb34181170000c04010b859fc1170000c04010b831fa0f70000c0401060ec4c0f70017c04010b031324170000c041e0b859f8117
  | 7, 1, 9 => 0xc04010b0d9321170000c041e0bafc180f7001d43a010b934181170000d52014085c2c117000094617060e88211700008021726830821170000c04010b85a042d70000802220b030821170017c06022f05c2c5d70000c04010b358a22d70000e02010b858181170000c021630830161170017c02170b030164170000c04300b8441e2d7000082e0c12104220f70017c06021805c183a7
  | 7, 1, 10 => 0xc04880b858181170000c04010b8582a2d70000c04300b9dc181170000c021766832081170000c042a0b85818157001d43a1e0b858181170000c02a60b030161170000c04640b030222670017c06020b858186270000c04350b83074117002b406020b830481170000dc20145830220f70017c06020085d5c0c70000c04140b858181170000c04010bc0c181170000c04300b03022c37
  | 7, 1, 11 => 0xc60170b41818117000082e160638082117000087c010b030222670000c041e4c058181170000c02170b0d8161170000c04010b8586c0470020006020f05c2c1170000c041e21858de1170000c04300b830220f700128060218058181170017c06020f058182670000c041606194222670000e0a010b858181170000c320200859321170028004010b03082117003ac041e0b830220f7
  | 7, 1, 12 => 0xe14010b858181170000c04011d264222d70000c042a0b858222d70017c06020085e121670000c042c0b031321170017c043e0085c2c0c70000c32010b858161170000db8300b858183b70000c021606144161170000c049b0b8591e2d70000c04010b924180470000c040140858de1170000e10170b030161170000c040183858222d700360041e0b858181170000d9c300bb3418117
  | 7, 1, 13 => 0x17c06023385c2c0c70043c0602008304c0f70000c04670b9a0181170000a1c170b030821170000c04164c890222d70000c041e0b925561170000c04010bb58742d70000e1a010b858181170000c040119031321170000c04300bafc180f70043004010b858182b70000c04010b935081170000c04010b85a161170000c041e3005c2c1170000c04670b030222670000c04010b85818157
  | 7, 1, 14 => 0xa002170b030821170000c04380b030222670000c040106141321170000c04170b1c0481170000c04170b032261170000a24010b858181170000802170b2a8821170017c06020085c6c3a70000c04161b090222670000c02171d02c222d70000c58170b030161170000d53110085c2c117002b4be03010042e2d70017c0710010042e1670000c04010602c4c0f70000c041e0b85908117
  | 7, 1, 15 => 0xc04010b0d822c370017c06020b8586c2470000802860b859261170000c2e161202c222d70000c04015c858222d7000090c1e0b858181170000c04304c058181170000c04450b0d8222670000c040117834222d70000c0401060e9321170000c040130830220f70017c04010b830820f70000c04010b832280f70017c060218058182670000c04011785d2e1170000c04170b358482d7
  | 7, 2, 0 => 0x2b4be03010042e0c70000c04010b9dc6c1170000c04170b0322c1170000c021706140161170000c04010b8981e2d70000c040153030220f70000e2a02008304c0f70000c04015d058222d70000c30170b030223b70000c02960b030162670000c0401219082c1170017c06021c05c2c0c700009461606104222670000c04010b9cc741170000c049b5d058188f7000083c171085818117
  | 7, 2, 1 => 0xd9c010bb346c1170000c04b50b830741170000c04400b030222670000c04015f984180f7001d806020085c741170000c047a0b8586c1170000c04170b1cc48117001280602008586c1170000c04303005c2c1170000c04010b1b0222670000c02905d058181170000c60170b0d8223b70000c0217060e8161170000c04350b03022267000087d170b858181170000c04010b83074047
  | 7, 2, 2 => 0xc70170b032381170000944860b858181170017c06028d8042c0c70000c04010f0304c0f70000c044006264220f70000c04010b1bc226e70000d22300b858222d70000c04be0b858181170000c8a170b030161170000c04011790c92117001d806020b858481170000e34170b030161170000c04010b85a321170000c2e1606090161170000c04010b461321170000c04170b03048047
  | 7, 2, 3 => 0xc61220b858181170000c04010b85a42117001d43a010b8586c1170000c042c0b830220f70000c04010b3584c2d70000802170b032402b70000c04010b93418157000080217061063e1170000c04d10bb40222d70000c051e0b858181170000802a60b030821170000c04010bc74181170000c04010bafc6c0f70000c3c170b0d8161170000c04d90b8586c117000090c300b85818117
  | 7, 2, 4 => 0x1d4321d0085c2c1170000d9c020085c180470000c05270085c2c1170000c04014c0586c1170029cbe031805c2c0c7000e02e160602c821170017c06020085c2c7070017c06020b830742470000c04010b0324c1170000c041e0b858181570000c04010b85a4a2d70017c0602008586c2670000c04170b032481170000c0216058444c2d70000c02170b032461170000c80170602c220f7
  | 7, 2, 5 => 0x6010602c4c0f60000c04a2008304c0f70000c02340b030161170000c30170b030161170000c04010b1393211700128060200830741170000c04010b85a521170000c04010b934222d70000c04160609022c370000c042a0b934181170017c06010b858162d70017d5e03010042e0c70000c04170b0d9041170000c028b0b032501170000c04014b0304c0f70034c04010b970222d7
  | 7, 2, 6 => 0x280060200858222d7001d8060200858222670000802171d104222d70017c06020085c2c7370000c04a250830220f70000858170b030821170000c04010b85a541170000c60170b0d8161170000c04010b8e8227c70000c041e0b858222d70000c0401060981e2d70000c041e060e9321170000c02160602c222670000c04173b830481170000c04010b030082670000c049b0b859268f7
  | 7, 2, 7 => 0x2815a5f01808020c70000d52020085cd0117000a002170b030222b7001d8be03010042e1670000e56170b030161170000c04a30b830741170000c020c4c82c220f70000c04170b090227c70000c04170b380222d70017c06010b858180b70000d9c1766830481170000c021734030161170000c04010b92c222d70000c04b50b030222670000c0401061744c0f70012806020b03048117
  | 7, 2, 8 => 0x20006020085c741170000c0401219bc741170029c072e0085c2c0c70000e5a020085c2c1170000c04170613c220f70000c50010b858182b70000c041e5c85818117001d43a010b830741170028006020085818117000080217060e8821170000c041e17834181170016804010b165321170000802860b8586c11700008021796030821170000c040117834721170000802960b03082267
  | 7, 2, 9 => 0x20006020b858481170000c04430b1bc481170000c50010b858222d70000c7c010b858183b7000088a170b030821170000c04010b032622670017c06020b03048267004c03a010b858181170000c0417060e9041170000c04010b858192f7001d43a170b030481170025402170b030162b70000c04015d059261170000c04170b031c01170000c0401088981e2d70000cb0170b03016117
  | 7, 2, 10 => 0xc04600b858481170000c04010ba10741170000d521e0b858661170000c041606264c41170000c0401060444c0f70000c6017060e8161170017c06020085818c37000090c170b030228f70000c040157031321170000c04013005c741170000c04019a058181170000e66010b858181170000c04980b030481170000c601799058181170007402170b030563b70000d44900b85818117
  | 7, 2, 11 => 0xc04170b210481170000c04305d058181170017c06023d05c2c0c700128be03010042c0c70000d2202008304c0f70000c04010b938220f70000e6c170b030161170000c04305c85818117000080216208444c2d70000c50010b858181170017c06300b858183b70000c041e0b8142c1170000c04010b0444c7c70000cbc170b1741611700008801706104220f70000e6a010b85818117
  | 7, 2, 12 => 0x1d43a010b0302226700008021606104222670034c041e0b970181170000c04010623c4c0f7000090c170b030481170000c04019c05818117001d43a180b85818117000087c010b031321170000c04019b858181170000c04a30b030222670000c040117814181170000c04010b8586c1570017c06020085c2c7c70000c040141830220f70000c04300b8304c0f70017c06ce0085d9a0c7
  | 7, 2, 13 => 0x802170b4ee741170000858170b030222b70017cea1d0085c2c0c70000d52300b858661170000c041e0b858721170000c04011b0e9321170000c042a0b8586c1170016804010b964220f700200060200858222670000c0417060e964117001d8be03010782e1670000c041e0b934181170000c041e11058181170000c049b0b8586c8f70000c05390b858181170017c061e0b858180b7
  | 7, 2, 14 => 0xc041e0b92c181170000c0417680327c1170000c04010b9e0741170017c060200a602c0c70000cce170b030161170000c04010b8327a0f70000c04010b144222d70000c04010ba68180f700200be03010042e1670017c06020090c2c6f70000c04014585872117000083c17060e8821170000c70170b02c222d70000c041e0b859261170000c053c0b858222d700008020c4c904220f7
  | 7, 2, 15 => 0x17c06300b858180b70000c70170b030161170000c0445008304c0f70034c04300b970181170017c0602009802e1670000c04010b210222670000c2e161b090161170000c04015c8586c11700009461606264821170000c040124aac2226700008b0170b030821170000c0401060904c0f70000c0401178346c1170000c04170b0327e117002b4060200831321170017c06020b85818827
  | 7, 3, 0 => 0x17c04014305c2c0c7000083c170b03023417000087c010b9dc181170000c6a170b03016117000086017060e8821170000c041e0b859541170000c04170b030481570017c06020085c2c8470000c041e060444c0f70000d9c019105c181170000c32020085c2c1170000c04300b934181170000c043011058181170000e80300b858181170000c041706188220f70000c04010b83074157
  | 7, 3, 1 => 0xc04d10bb406c1170001c06020085c2c0c70000c04010b858086d70000c04010b1c1321170000c04170b090222d70000c040c1d264481170000802170b514821170000c02900b830741170000c0416062c822267000dc060200830222670000d22300b8586c1170000c60170b032881170000802170b03287427000087c010b830220f700280be0301004180f70000c04300b92c18117
  | 7, 3, 2 => 0xc05490b858181170000c02170602e901170017c06010b8586c0b70000c04014b858222670034c04010b9706c1170000c042f06830481170000c04300b859541170000c02170b358162d70017c0602a38042e1670000c04010b0ac4c2d7000087cd90b858181170000c04010b1e0222670000c040106830220470000c04450b858222d7000083c1606104222670000c04010b51818267
  | 7, 3, 3 => 0xc32020f05c2c117000000602008981e2d60000c041e0b030a21170000c04011a058222d70000c04010b92c6c1170000c04180b858222d70000c02170b0301604700008601606104222670000c04010b85822237000083c17060e8222b70000802171b0e88211700324040164030741170000c041e0b8586c1170000c0401060d84c0f70052c0602a505c2c0c70000050010b858182b6
  | 7, 3, 4 => 0xc04010b832a60f70000c041702858481170017c06020085c2c2d70017c060200830749970000aa4010b858181170017c06021505c2c0c70000c04010b85aa21170000c04010b85aa01170000c04010b85a9e1170000c054e0b858181170000c054d0b030222670000c04010b85a981170000c04c70b830741170000870170b03082117001d806010b858161170000c0401060444c9d7
  | 7, 3, 5 => 0xc045e008304c0f70025404010b858562d70000c052b0b858181170034c04172e030481170000c04300b030a21170017c0602008bc1a0c70017c06020085c2c0c70000c04010b8584a1170007402170b030221570000c04010b85aa81170000c04013b831321170000c04010b0302a1c70000c04010b9c0220f70000c04011b0444c0f70000dce020085c18117000000602008304c0f6
  | 7, 3, 6 => 0xc04d90b031321170000c04010b858195a70000c04010b85819597000083c1606044562670000c04170b24c481170000c04010b85ab01170000c04170b032ae1170000c04550b858181170000c04010b558222670000c04170b0e4481170000c04010b858195570000c3a010b85818157001d8be030105c2c2470000c04220b030481170000c04540b858181170017c06170b030480b7
  | 7, 3, 7 => 0xc040c120444c0f70000c04010b85abc1170000802170b1cc821170017c06020085c0a167000000602008bc0a1160000c04170b032ba1170017c06911805c2c0c70000c04c70b030222670000c50010b8c8181170017c0602ae05c2c0c70000c04010b8582a7d7000042e1605904222d70000c04010b832b61170000c02170b02c227c70000c041725830481170025404010b858182b7
  | 7, 3, 8 => 0xc040141934181170000c04670b858222d70017c06020085c2c397001d402170b0311c1170000c042c53058181170000c04015d2b8181170000c04010b85ac01170017da6020085cb80c70000006020f0304c0f60000c041e1a058181170000c02170b032be1170000c04010b1446c1170020006010b858161170017c06020f05c2c2d7001d40602008304c0f7000042e160602c82117
  | 7, 3, 9 => 0xc04170b032cc1170000c04170b0d8481170017c0602008304c0f70059406020085c2c0c70000c040106144a01170012804010b030821170000c3202b205c2c1170000c04170b176c6117000000602008341804600588041e0b858181170000c04010b858196170000c021724aac161170000c0401178304c0f70017c06020085c2c9370017c06020f05c2c0c70000c041e0b9a018117
  | 7, 3, 10 => 0x1d806020085c2c2d70007402170b032ce1170000d501e0b858183b70000c32020b858481170000c04140b85818047
  | 8, 0, 0 => 0x1808029a0b030222680180802170b030236d80180ad8010b858181180180802170b0320811801aa004010b858222d86980c04010b8586c11801808022f0b97018118018080217b585818118018042e16b5030161180180803690b858181180180802170b03286118010042e166803082118018080216060d93211801da004010b85818118018083a010b8586c118018082e160626448118
  | 8, 0, 1 => 0x18080217b7830220f80000c04010b859ac2d70180860170b030223b8018080217b7058181180000c04010b858e01170000c0417060e8481170180802960b858222d801b3804300b85818118018042e16060d816118018082e16062ac481180000c04010b0d82226701809a2010b830220f80180802430b031321180000c04010b264222d701864041d0085c2c1187580802170b03082118
  | 8, 0, 2 => 0x180486170b0301611801aa004010b858181180017c06020085c2c3670000c02170b02c222d70180802170b0d8741180180802174b858181180180944010b858222d8010042e1606090821180180803710b8581811801808021710858181180180802170b031c011801808021764030220f80180802860b8581811801aa404010b8586c118018080216060cc2226801dc004010b830220f8
  | 8, 0, 3 => 0xc04010b858e6117018042e160602eec1180180802960b858181180180802170b5d418118018080217ba0581811801aa404012185c2c1182f80c04010b858183380180ae6010b858181180000c04010b0313211701aa004015c85818118010042e1606104220f8018042e160602ee41180180802300b858222d82d00802170b0308211801b3804010bb34181180180802170b41818118
  | 8, 0, 4 => 0x180936010b8586c1180180802170b044562d80000c02170b0301611701de804010b858181180180944010b85818118018082e490b030481180180803790b858181180000c04010b858180475680c04010b858181180180802170b032f0118018083c170b030161180134402170b030821184a80c04010b03022268bb80c04010b858181180180802170b3586c11801b8404010b830220f8
  | 8, 0, 5 => 0x2f80c04010b858189980180802170b03022f786980c04010b83074118018083c170b170181180000c04b50b85818117010042ec80b030821182fa5406020085c2c0c83a8083a010b858181180180802170b032041184a80c04010b8589c118018083c170b030821182f80c04010b8599a0c80180802166b030a2118001d806020085c2c11701808bc010b03132118018083a010b83074118
  | 8, 0, 6 => 0x1808021745858222d86480c04300b858181180180802170b030237c87080802170b03082118018080217060d8220f80180802170b030222b801805aa170b030161180180802170b032f61180000c0401060e8222676980c04170b030481180180802175f858f01180197802170b03016118018080216062ac222680180802170b03022158018083c170b03418118018083a170b03048118
  | 8, 0, 7 => 0x180802170b033001180000c04450b030222670180802430b830220f80000c04010b8441e2d70180936170b030228f80180802170b032fe1180017c06020085c183a70000c041606090222670180802170b0d8227c801808037e0b858181182f80c04010b85818ab80180802220b858181180180802170b0d8223b801aa404010b8307411801b3804010b8586c1180180afa010b85818118
  | 8, 0, 8 => 0x180936010b830741180000c60170b030223b73a80c04010b031321185697c06020085c1811801808021606165321180000c04010b9dc1811701a4404010b858222d80180860170b170181180180802176b03074118c180c04010b858181180180802170b033041180000c04010b03022c370017c06020b85818247018080217c0858181180180802170b4ec1811801aa404170b03048118
  | 8, 0, 9 => 0x180803220b85818118018083a010b030222680000c04010b858227c70000c041e0b031321170000d9c010bb34181172f80c04010b9242c0c801808021750858222d8018083a180b8581811801e1804010b85818118018082e166b030481180180802170b6141811801aa0041e0b858181182f80f08020085c2c0c80000c047a0b858181170000c04010b830220f70012806020085818117
  | 8, 0, 10 => 0x5397c06020085c2c0c80180802170b0331611801e2804010b8581811801a4404010b85818118018083c960b85818118018080217c4858181188600c04010b858181183a80c02170b030161180180802170b0451e2d801e2004010b85818118018042e1606164161180180802170285818118018e002170b030161180100486170b030821180180936170b03048118018080217c385818118
  | 8, 0, 11 => 0x1808022f0b031321180180802170b0db1e118c700c04010b858181180000c04010bafc180f70000c3c170b030161170180802960b92c181180000c04d90b8581811701809441e0b8581811801b3804010b830741180000c04a30b8581811701808bc010b830220f82f80c041d0085c2c0c80180b1a010b858181180180ad8300b8581811801e3004010b85818118018080217060444c0f8
  | 8, 0, 12 => 0x20006020085c2c1170000c040121858de1170017c06020085818267018080216060e822268018082e1606090223b80180802170b0d8161180180b22010b8581811801b3804170b0304811801aa404010b03022268001d43a010b85818117c800c04010b8581811801aa404011a05818118018083c170b030222d82fb4c06020085c2c0c801809a29b0b85818118018080217060e8223b8
  | 8, 0, 13 => 0x180802170b0441e2d80180802170b033261180180802170b1706c118010042e1606104222680000c04170b031041172d00c04010b858222d82f80c04010bb682c0c80180803920b858181180180802170b090222d80000c04300b031321172f80d52020085c2c0c80000c04014c05818117018045e170b030161183b17c06020085c2c0c801808022f0b8581804801aa004300b85818118
  | 8, 0, 14 => 0x180802170b030239582f80c02170b030161182d00c04010b858181183a80c04010b830220f80000c04010b859081172f80c04010b859ac0c80000c60170b030161170180944300b858181180180b28010b858181180180936010b030222680180802170b030232580000c04013005c2c1170180802170b0346c1182f80c04010b031321180180802166b030222680180860960b85818118
  | 8, 0, 15 => 0x180860170b030222b801808021e0b8586c118018080217cc85818118cc00c04010b858181180000802860b8581811701808021799058181186980c04010b970181186480c04010b830741180000c041e0b830220f7018042e16061bc16118018080217060eb2e1183b17c06020085c2c11801808021764058222d8018088a010b858181180180b2c010b858181182f80c049b0085c2c0c8
  | 8, 1, 0 => 0x1aa004010b8586c118018080217060e8821180180802170b032ce1182f80d9c020085c2c0c8018080216062673611801dc004010b858181180180880010b830220f80180802170b5bc181180180b34010b8581811801a44041e0b85818118018080217248586611801b8404010b858222d8018080217060e816118018080216060447626801b3804010b030222680180982010b85818118
  | 8, 1, 1 => 0x180802170b030ae1180000c04300b830220f701b8404010b85818118018082e162e03048118018042e160602da811801808039d0b858181180180802960b8586c118018080216060cd321180180b38010b85818118c180c04300b858181180000c04010b0d932117018082e160609016118010042e160616482118a580c04010b858181182f80c04010b858183b801808022f0b830220f8
  | 8, 1, 2 => 0xc04010b858181570180802430b858222d8018082e16060934211801aa404010b858661184a80c04010b0313211801808021666831321180180936010bab8181187580c041e0b858181182f80c04010b830220f8018042ebd0b030161180180803a00b85818118cf80c04010b85818118018082e1606830481180000c02170b0d8161170180944010b8586c118cf00c04010b85818118
  | 8, 1, 3 => 0xc0401060e9321170000c042a0b85818117018080216062ad321180187402170b030223b8018042e160626416118018083c170b030220f80000c049b0b858188f70180802160602c222682d00c041e0b858181184a80c02170b030161186480c04010b030222680180b46010b858181180180802170b030234183a80c04010b8590811801808021e0b830741180180b441e0b85818118
  | 8, 1, 4 => 0xd280c04010b858181181480c04010b85818118010042e16061bc821180180802162e030222680180a80010b85818118d200c04010b858181180180802960b830741182f80c04010b858180b801aa004170b030481180180802170b0311411801808021606104222680180802170b032e4118018082e1606091c01180186404010b858181180180802430b858181180000c04010b858222d7
  | 8, 1, 5 => 0x1e9c04010b858181180000c040117834181170180b4c010b858181180000c04010b8581811701aa404350b8581811801aa404010b85956118018080217060e8222d8018083c1764058181182f80c04010b858b80c801808bc010b858222d8018092c170b030481180180802300b830741180000c0217060e8161170180944010b83074118002b4be03010042e0c701c5404010b03022268
  | 8, 1, 6 => 0xc04010b8304c0f7d400c04010b858222d80180860170b030220f801a4404010b8586c1180000c04015d05818117018082e1606090222d82d00c04300b858181180180802170b032881180180802490b03132118010042e1606104234280000c2e1606090161170000c04015c8581811701808021706174741180180944170b030481182f80c04010b8581a0c8018080217060cc220f8
  | 8, 1, 7 => 0x6980c04010b03132118d500c04010b858181180180802170b030220880180b401e0b858181183a80c04010b858181580180802cc0b858181184a80c04010b830220f8018080217508586c11801808021e0b0302226801ea404010b8581811801808bc010b85818118018042e160602e38118018080217060e8222b80180802160626422c3801b84041e0b85818118019a404010b85818118
  | 8, 1, 8 => 0x3a80c042a0b858181186480c040117858181180180802170b6b0181180000c04010b8142c11701808021745830741180180850010b858181180187402170b030161180000d52010b85866117018080217060eb041180000d22300b8581811701808601764058181180180b56010b85818118d400c04010b858181180180b34300b858181180180802170b0d8228f82f80c04010f05c2c0c8
  | 8, 1, 9 => 0x18083c430b858181180000c041e0b858222d70000c02160602c222674a80802170b03082118d700c04010b85818118010042e16668308211801b8404300b858181186980c04b50b858181180180b5a010b85818118018080216060e9321180180802170b030229d80000c04d10bb401811701aa404010b031321180180802960b030222683a80c04010b858222d8018083c170b0306c118
  | 8, 1, 10 => 0x180b5e010b858181183a80c04010b858181180180802170b032c61180180870010b858181180017c06010b858180b72f80c04a20085c2c0c801808021606174222685697c06020085c2c0c80034c04010b970181170180802170b0d84811801a4404010b83074118010042e160626482118018080216060444c2d80180802170b0311c1182f80c04014b05c2c0c80180802300b03022268
  | 8, 1, 11 => 0x1808021724830220f80000c041e0b8581811701808021606044562682f80c04010b858185d8d880c04010b858181180180802175f8307411801808021750830741180180803b00b8581811801a4404170b0304811801808022f0b858222d80000c04010b858721172f80c04010b858182d8001d8be03010042e1670180802170b0d8220f80000c04010b934181170000c04011105818117
  | 8, 1, 12 => 0x1808bc1e0b8581811801808022f0b858181180180860430b85818118018080217640586c1180180803b30b8581811801a6c02170b030161180000c04170b031c01170000c04010b92c181170180802170b0304c0f8018080217060e8228f8018042e160602d78118018042e166b030161180028006020085818117000080217060e88211701ec804010b858181180000c04010b85926117
  | 8, 1, 13 => 0xda80c04010b858181182f80c04010b8581811801a4404010b030222680000c50010b8581811701aa404010b830220f801ed004010b858181180000c04010b85954117018080217060e848118018042e160602c223b801b3802170b030161180000c0401060444c0f72f80c0401a505c2c0c82f80c04010b858222d86980c04010b830220f80180870170b030161187580c04010b83074118
  | 8, 1, 14 => 0x18080216060451e268018083c170b030b2118dd00c04010b858181180180b72010b858222d800008021606104222670180802bf0b030222683a80c04010b934181182f80d22020085c2c0c8018080217dc0581811801809a2010b83074118018082e1606090220f801edc04010b858181186980802170b03082118018082e160609023958540087c010b85818118018080217060eb6c118
  | 8, 1, 15 => 0x1808022f0b858721186480c02170b030161180180b72010b858181184a80c04010b858182b87580c04010b030222682f80c04010b858188f8018082ec80b03048118b100c04010b858181180180b76010b8581811801808021668030222680180802430b8586c1180180802170b030234284a80802170b030222b85480802170b030821182f80c04010ba842c0c83a80c041e0b85818118
  | 8, 2, 0 => 0x1808bc010b8586c118018042e162e030161182f80c04010b85818248018042e160602c821180180802170b0337c1180180802170b6f4181180000c32020085c2c1170180802170b264222d80000c04010b030a21170180860170b030b21180000c70170b030161170180802175e858181180180802160609022268018083c2f0b858181180000c04010b8586c1170180b78010b85818118
  | 8, 2, 1 => 0xc04170b090222d7018083c170b030de1180180802170b0338611801f0804010b85818118018082e16060d8481182f80c041e0b858181180180802170b031cc118010042e1606104223b80180802170b033821180180460170b030223b80180802170b03023c08018042e160683016118df80c02170b0301611801809a2010b030222682f80c04010b858180f82f80c04010b85818de8
  | 8, 2, 2 => 0x180860170b030de1180000c04450b85818117018080217060e8222683a80c04010b8586c1180180803c90b858222d801f2004010b858181180000c04170b030481170180802170b0338e1180180802170b0338c1186480c047a0b85818118018043c170b030161180126c02860b8581811801f1404010b8581811801aa004010b031321180180b88010b85818118a597c06020085c2c0c8
  | 8, 2, 3 => 0x1808022f0b92418118010042e162e030821180017c06020085c2c2d7e500c04010b85818118018042e16061741611801808022f0b8586c118018083a010b858181182f80c04010b85818368018042e160602c222d80180460170b030161180180803c90b8581811801808bc170b03048118018052c170b030161180000c041e0b8586c11701e1004010b85818118018083a010b858222d8
  | 8, 2, 4 => 0x180802170b030563b83a80c04170b03048118018082e1606164481186980c04010b858b61180180936010b858222d82f80c04010b8586c1180017c06020085c2c0c70180802170b730181180180802170b358222d83b00c04010b8581811801aa004010b9dc18118018083c170b03132118000000602008304c0f60000c04011a058181170000c04180b85818117018042e160672c16118
  | 8, 2, 5 => 0x128802170b03082118018083a1e0b8581811801b3804010b85818118010052c170b03082118018085e170b03048118018082e16060939e1180025404010b858182b701b3804010b858222d80180860170b031321180180936010b858181180180802170b0302204801aa004d90b858181182f80c045e0085c2c0c80180802170b738181180180802170b0db9a1180180802170b35818118
  | 8, 2, 6 => 0xc04670b858181172d00d52020085c2c118018083c170b358181180180802170b02c222d80017c06020f05c2c0c701c0004010b858181182f9d406020085c2c0c87580c02170b0301611801808021606267a01180180802170b030233182f80c04170b03048118018042e166803016118018042e160602c228f80180802170b030227c80000c045e0b858ba117000042e160602c82117
  | 8, 2, 7 => 0x180802430b9242c1180180802170b030161180000c04170b0d8481170180802170b034222d80180802170b0db8c1180180936010b8592611801809361e0b858181182f80c04011785c2c0c8
  | 9, 0, 0 => 0x2d00c04010b858181180180802170b030481180180802170b030228f8018080217508581811801a4404010b858181180000c04010b830220f701808021745858181180180802170b030222b80180802170b030ba1180180802170b030222d80000c02170b030161170180944010b858181180180802960b858181180000c04010b0313211701aa004010b8581811801808021e0b85818118
  | 9, 0, 1 => 0x180802170b031321180000c04010b8586c1170180802170b030de1182f80c04010b8581811801808022f0b858181180000c041e0b858181173a80c04010b858181180180802170b030b211801808bc010b858181180000c04010b858181170180802430b858181180000c04010b858222d70180802170b0306c11801b8404010b8581811801808021764058181180180802170b030220f8
  | 9, 0, 2 => 0x180802170b034181180180802170b0301611801b3804010b858181180180936010b858181180180802170b358181180017c06020085c2c0c7018083a010b858181180000c04170b03048117
  | 10, 0, 0 => 0xc04010b85818117
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 76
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
  | 0, 0 => 0xfc7c71f1c00003ffffffffffff00000ffe00000000000003ffe0e07061c1bf6fdbf32fd97bf35d03838e0e3ffffc000000000000fffff000000003fffffffc0000fc000fffc00003fff00003ffff03fc0ff03ff000000fff83ffe000000000336cd8000000000000
  | 0, 1 => 0xe0e3c7f1c00000000000003ff8000000000000fff800000000000003c0f03c00f0063c018e07061c1b36cdb332cd95b335503fff0003ffffc000ffffc0000038380003feffb030c184b0311038380003feff8000000000000e0706fcfbf7fdc000000000000
  | 0, 2 => 0x38380003f8fe3fc0fe073fc1e00000e0e3c7f1fc3cf1e6fc399ffffffffc0000000000000000003ff8ffe3ffffc000fff83ffe0e07061c1bf6fdbc00f0063c01800000000336cdbffcfde7fff1ffffffffffffffc000000000000038380003f8fe0000000000000
  | 0, 3 => 0x3f6fdbf30fd87bf31d03fc0000000000000fff800000fc000000000003fff0000000000383800000000000000000000000000e0e000000000000000000e07061c1bf6fdbff2fd97bff5ffc7061c1b36cdbfffcd95b335500000000000000000000000000
  | 0, 4 => 0x3f6fd8000000000000038380003f8fe00000000000001f8f9e3e4090240cd026840ca2fc03f00fc00ffffff0007c001fe07061c1bf6fd8000000000000038380003feffbff0ff87bff1fe0706000000003f3efdf7c0000000000003f6fdbc00f0063c018
  | 0, 5 => 0x3838e0e3fffffffcffe7fff9f00000000336cdbff0cd85bff1fe07061c1b36cd800000000000003fc0ff03ff000000fff800000fffff00000000000000000000003fc0ff0000000000fff83ffe000000ffffffffffffffffffffffc000fffc00003fff000000000
  | 0, 6 => 0xfffff1f1c380e3ffffffffffff1f8f9e3e4c9324ccd326a4ccaa00700ff0336000000cd903ffe000000000330cc3fc0cc053fc1ee00001c180000333200003335500000e0e3c7f1fc3cf1e6c0000fc03fe01fc70e03c3f1e13c38600000ff000000000000003ffe0
  | 0, 7 => 0xff0000000000000000000fffff000000003fff000000000000000003c0f03c3cf1e6fc01800000ffffffffc000ffffffffffc000fffc00000000000000000fffff1f1c380e03c30e1903c6600000000336cdb330cd85b331503fffff03ffffc000fffffffe0
  | 0, 8 => 0x3fc000fc00ffc000fff80001f00000e0e3c7f1c00000000000003ff8ff03fffe0000fff83ffe0e07061c1b36cd8000000000000e3f3e1c1bfeffbff2ff97bff5f00000e0e3f7fdff3cfde7ff39d00000ffffffffc00000003ffff03fc0ffe3fff1c000fff83ffe0
  | 0, 9 => 0xfc03f001c000e3fff0007c001fe07061c1b36cdb332cd958000000000e0e000003c3cf1e6fc399038380003f8fe000000000000000000e0e3c7f1fc00f0063c018fc7c7fffc0701fffffffffffffe0706fcfbf7fdff3efdf7ff3ddfc7c7fffc0701c3ff0ff9c3fe7
  | 0, 10 => 0x1c0c1e3e40100400d0068400a0fc000fffc00000000ffffc000003ff8000000000000fff80000000000ffe3c7f1c00000003ffe01c7391ce736324ccdcd927334a1c0c1e3e731cc730dcc6d730b4038380003f8fe3300cc053301400000e0e3c7f1f030c184b0311
  | 0, 11 => 0x3ffffffffffffe3fc6ff1bffcdb332fffdbfff5007001c0336000000cd903334000000000000003c3cf1e6c0000e0706000306c1b332cd95b0311fffff1c1b36cdbffffffff3355e0706000000003332cd958000003800ff03f8000000fe003ffe0
  | 0, 12 => 0x3fc01c0336000000fff833340fc000fffc00000000000000000ff83f00fff8ffffff0007c001f03fc00003f8000000fff80000003838fffc0701ffc0fe07003e1fc00000fc00003fff00000001f038380003f8fe3c00f0063c018e07061c1b36cdbff2cd95bff5f
  | 0, 13 => 0x330cc3300cc0533014e3f3e1c1bfeff800000000000000000000336cd800000000000000000000336cdb030c184b0311e0706e3e4c9327332cd958ccaa00000ffffffffffffffffc0000fc706000000003fffcd958000000000000306c1bc3cf1e6f0311
  | 0, 14 => 0xe0e3c7f1fc3c00003c399e07061c1b36cdbffffffffffffffffffffc00003ffffffffffffe0706000306c1b332cd9580000e07061c1b36cdb300cc053301403ffffffc00000000fffffffff03fc0e0e3c7f1c000fff800000e00001c1b30cc3332cc0533355
  | 0, 15 => 0x7c700000701ffc001f8ffc1efc0000003ffffffff000000000e07061c18000000000000000001f8f9e3e4c9324000000000000e07061c1b36cd8ccd326a4ccaa03fc00003f8000000fff83fc0000000000330cc0000000000000e07061c1b36cdb030c184b0311
  | 1, 0 => 0xfc7c71f1fc0f03c03f01e3c078fffff000000000000fff800000fffff1f1c080200c3021800c62e07061c1800003332cd95b335503838000000003fc0fe073fc1efffff00ffffffffffffffc001fe00001c1800003ff200003ff5f1f8f9e3e4c9327ffffffffffff
  | 1, 1 => 0x3fc0ff03ff00000000000000003fffffffffffc000fffffffff000000003fffffffffffffffff03fc0ff03ff003fff0007c001f00000000000003fc000003fc1efc7c71f1c0000000300180006000000e0e3c7f1c3c30e1903c6603fc0000000000000fff800000
  | 1, 2 => 0xe07061c1b36cdbf3efdf7f3355fffffffffffffffc0fe073fc1efffffffffffffffffffffc0000000000003c6f1bc30f186bc319e07061c1b36cd8000cd903334003fc0e003c7000000fff800000fffc0ffffff003ffffff83fffffc000fffc0000000000003ffe0
  | 1, 3 => 0xe0e3f7fdf300cc053301400000ffffffffc00000003fffffffff1f1c380e0000000000000fc7c7fffc0701c032019080341fffffffffffffc000fff83ffe003838e0e3fffffc3cf1e6fc399fc7c7fffc0701c03f01f8c03e1038380003f8fe3ffcffe7ffc1e
  | 1, 4 => 0xfc000fffc00003ffffffffffff038380003f8fe3fc0fe0700000e07061c1b36cd8000000000000fffff000000003fffffffc000003fc0ffffffffc000fff83ffff03ff8ff03fffe3fc0ffff3fffe038000003f8000000fe003fc00038380003f8fe3ffffffffffff
  | 1, 5 => 0xe0e3c7f1fffffffffc39900000e0e3c7f1c000f1e03c38000000e0e3c7f1ffffffffffffffffff1f1c000003c30e1903c6600000000306c1b030c184b0311e07061c1b36cdb332000033355fc706ffff36cdbfffcd95bfffffffffffffffffffff00003ffff
  | 1, 6 => 0xfffffffffffffc000000000000038f90003f9fe7fc0fe6f7fc1e03fc0e003c7000000fff83c38000000e0e3c7f1fc3cf1e6fffff00000e0e3c7f1c000000000000fc03fffffffffffff0007fffffe3f3e1c1bfeffb332cd95b335500706000336cdb030cd95b0311
  | 1, 7 => 0xffffffffffffffc3cf1e6fc39903fffff03ffffc000fff83ffe003fffe0e3fffffc3cfffffc399000000003c7f1c000f1e6c0000fc7c7fffc0701c03f01f8c0000038380003f8fe0000fe003fc00038380003f8fe3fc000003fc1e038380003f8fe000000003fc00
  | 1, 8 => 0xff03c7000000f1e03ffe0fc7061f1f36cdb3f3cd95b3f77ffffffffff8fe0000000000000fffff000000000000000000000fc7c7fffc0701c00000000000003fff0003ffffffffffffffffffffffffffffffffff00000000003fc7ff03ff01c000fff8fffe0
  | 1, 9 => 0xfffff000000003ffffff800000fc000ffffc7f1fffff1e6fffff00000e0e000003c3c00003c39900000e0e3c7f1fffcf1e6fff9ffc0001c1800003fff00003ff5f03fc0ffffff000000fff83fffffffff0003f8fe3fffffffffc1e03838000000003fc0fe0700000
  | 1, 10 => 0xe07061c1b36cdbffffffff3355ffffffffffffff332cd95b335503fff0003ffffffc0ffffffc1e038380003f8fe0000fe0700000fffffe0e3c7f1fffffffffc399fc7061c1b36cd800000000000003fc0ffe3fff1fc3cfffeffff900000e003c7000000f1e03c380
  | 1, 11 => 0xfc7c7fffc0701c03f0000003e100000000000003332cd95b3355fc000fffc00003fc000003fffefffffffffffffc00000003ffe0fc7c7fffc0701c0030018003e100000000000003fc0fe073fc1e03fc0ff03ff00000000003ffe0fffff1c1800003ffffffff3355
  | 1, 12 => 0xe0e3c7f1fffff1e6fffff00000000000003fff0007c001f00000000000003ffcffe7fff9ffffff1c1bfeff8000000000000fffff1f1c380e03c00e0103c0603fc0ff03fff1c000fffefffe0ff838fffff8fe3ffffe073fffffc03f000000003fff0007c0000
  | 1, 13 => 0x1f8f9e3e4c932400032680cca0038f90000c9324000326a4000003fff0003ffffc000000000000038380003f8fe3ff2ff97bff5ffffffff03ff003ffffffffffe000000e0e3c7f1c00000003c380fffff000000003332cd9580000e07061c1b36cdbfc000003fc1e
  | 1, 14 => 0x3fc0ffe3fff1c000000000000ff838000000003fffffe7c000000000e0e3f7fdc000000000000fc03800fc00fe3fff00070001f03ff80003f8fe0000fff80000000000e0e3c7f1fc3cfffffc39900000e0e3c7f1fffcffe7fff9fe07061c1b36cd8000cd9580000
  | 1, 15 => 0xfffc0000000000003ffffe07061c1b36cdbfffcd97f335ffc706ffff36cd8000000000000e07061c1b36cd8000cd900000000000ff03ff00000000003ffe0e3f3efcfbffffc00000000000000000ffffffffc00000003ffff03fc0ff03ffffc000fff83ffe0
  | 2, 0 => 0x330cc3fc000003fc1efc000fffc00003c3c00003c399fc000fffc00003fff00003fc1e03fff0000380e00000e190000000000e0e3c7f1ffc000003fc1e00000000000000ccd326a4ccaafc000fffc00003fff000033355fc000ffffffffffff00003ffff
  | 2, 1 => 0xfffff0003f8fe3fffffffc000003fc0ffe3fff1c000fff83fff9fc000fffc00003fff00003c399ffffffffc00003fffffffc0000e07c71c1b37cdf332cdfdf335500000ffe000003ffc00003ffffe07061c1b36cdbf3efdf7ff3dd03fff0003ffffc000ffffc0000
  | 2, 2 => 0x3fc0000000000000000000000fffff000000003fffffffc0000ff838fffff8fe3fff00003ffff000000000000003c30e1903c66fc00700fc0001ffff0007c001fe3fc6000000003f3effffc0000fc0001c1800003fff000033355e07061c1b36cdbfffcd95bffff
  | 2, 3 => 0xe0e3c7f1c00000003c39903ff9ff03ff324000fffa7ffe000000e0e3c7f1fffff1e7fc39f03fc00003ff000000fff800000038380003f8fe3fc0ffff3fffe03fc6ff03ffcd8000fffdbffe01f8f9e3e4c9324c0c30624c088fc7c71c1b36cdb33fcdfdf3355
  | 2, 4 => 0xfc7061c1b36cdbfff000000000fc7c7fffc0701c00001f8003e0fc000ffffc7f1c000000000000fc00600fc00cdbfff00058001f03fff0003ffffc000fff80000000000e0e000003ffc00003ff9fe07061c1b36cdb332fffff33550000000000000000000003ffff
  | 2, 5 => 0xfffffffff36cd800000000000000000000000003fff00003fffffc7061c1b36cdbfffcd95bff5f00000e0e3fffffc3cf1e6fff9f03fff000000000000ffffc00001f8f9e3e4c93240c102080ccaa1f8f9e3e400000ccd326a4ccaa007c700000701c00001f8c0000
  | 2, 6 => 0x38380003ffffffc0fe073fc1e03fffff03ff000000fffffffe0fc000fffc0000333200003fff5038380003f8fe3fc3fe1f3fc7efc000fffc00003fff0007ffffffc000fffc00003fc000003fc1efffffe0e3c7f1c000000000000ffffffffc00003fff00003ffff
  | 2, 7 => 0xfc03f000000fe3fff0007c001efc03f001c000e03c300010000603ff8ff03fffe000000000000003fc01c0336000000fff800000e0706fffffffff332cd95bffff000001c1b36cd800000003335503fffffffffffc000fffffffff038380003f8fe3fcdfe6f7fcbe
  | 2, 8 => 0xe07061c1b36cdb332fffdbfff500000000000003c3cf1e6fc399e07061c1bfeffb332cd95bff5f0003f000000ffc0000007c0000fffffffffffffc00000003ffff00000ffffffffc000000000000fffffff03ff000000000000000fffc0ffffff000000fff83ffe0
  | 2, 9 => 0x38f9e3e4c9324000326a4ccaa03fffff03ff0e0000fff93ffe003838ff03f8fe000000003ffe0e07061c1b36cdb3f3cf9db3f7703fc0ff03ff003ffffffffffff00000000000000000fff83ffe003fc0ff03ff000000fffffffe000000e0e3c7f1c000f1e6c0000
  | 2, 10 => 0xfc03f00fc00ffffff00000001fe00001c1b30cc3332000033355fffffe0e3ffffc0000000000001f8f9e3e4c9324ccd326a40000fffff0003f8fe0000000000000fffff000000003fc0ffff00000e07061c1bfffff332cd95b3355fc7061c1b36cdb332cd95b3355
  | 2, 11 => 0x3fff0003ffffffffffffc001f03838e0e0c9324ccc32624cc8afc03f00fc00003fff0007c001f03fc0000000000000fff83ffe0fffff1c18300c03c30e190304403ff8ffe3ffffc000000000000fffffffffff0000000000000001f8f9e0e0c1304ccd326a4c088
  | 2, 12 => 0x3ffffc000000000000fc000000000003fff00000000000000000000003ffffffffffff007001c0336000000cd90333401c03900e400324ccd00024000afffff000000003fffffffffc1efffffffffffffc003001800060fc7c71f1f36cdb333cd9db3375
  | 2, 13 => 0xe0706fcfbf7fdf332cd95b335500700fce3f7f1fc3cfdf6ff3d9fffff1c1b36cd8000000000000e0706ff1b36cdb332cd95bfff500000fffffffffc3cf1e6fffffe3fff1c1bfffff332fffff3355e3f3e1c1b36cdbff2ff97b3355fc700ffff36003fffcd903ffff
  | 2, 14 => 0xffffffcfbf7fdffffffffff3dd00706000336cd8000cd9580000ffffffffffffffc3cf1e6c0000e0000fcfbc7f1ff3ef1e6ff3dd03ff8ffe3fffffffcfffffffff03fff000000000000ffffc000003800e0e3fff1fc3cffe6fff99fc000ffffc7f1ffff00003ffff
  | 2, 15 => 0xfc00700fc0001c03f0000c0001e3f061c1bfecdb332ff95bff5503fc0ff03ff003c3cfffefffe0e3fc6ff1bffcd800000000000000000e3e4c932400000000ccaafffc0fffffff1fffffffefffff03838e0e3ffffffc0fe073fc1e00000000000000000ffffc0000
  | 3, 0 => 0xfc000ffffc7f1fc3cf1e6fc399ff800fffff8003ffffe003ffffffffffffffffffc00f0063c01800000000000003fffffffc0000fffffff0000003ffffffffffe0fffff0000000003c30e1900000fffffe0e3c7f1fc3cf1e6fc399fc7c700000000003f01f8c0000
  | 3, 1 => 0xe0e0c1304c0c30624c088fffff000000003ffffffffffff00000ffe3c7f1fc3cf1e6ffff9fffc6ffffffcdbffffffdbffff000001f1c380e0000000003c66fffffffffffffffffcd95bfffffffffffffffffff3efdf7ff3ddfc000e0e3c7f1fffff1e6fc399
  | 3, 2 => 0xfc0001f1c000003c3000003c66fc000ff0000003fff00003ffe0fc03f00fc00ffc000000000000e3fc6fffbfffdff3effffffffd0000000000000003f01f8c03e103838e0e3f8fe3ffcfe073ff9fe0000ff180000333200003fff5fffffe0e3c7f1ffffffffc0000
  | 3, 3 => 0xfffffffffffffffffffffffc1effffffffffffffffffffffffe0e3f3efcfbfffffffefff7fffdf03fc0ff03fff03c00fffe3fff800000e0e00701c03c01e0c038103838ff03f8fe3fc0fe073fffee0000fcf800003f3e00003f3ddfffffffe3fff1ffffffffffff9
  | 3, 4 => 0xff838fffc00003ffffe073ffff03fc0ff03ffc1b030fffcbfff1fffffffffc7f1ffffffffffffffffffffff36cdbfffffffffffffc000e0e000003fff00003c39903ff80003f8fe3fc0ffff3fc1ee0006001800cdb332000580015fffffffffffffc000fff800000
  | 3, 5 => 0x3fc0000000003c3cfffec0000fffff1c1bfeffbffffffffff5fffffffffffffff332fffdbfff5ffffffffffffffc3c00003c39903ff8000000003fc0ffff00000fffffff03ff003fffffffc0000ff838ffffffffffffffe7ffffffffff1c1b36cdbfffffffc0000
  | 3, 6 => 0xfc000ffffc0f03ffff0063ffffe07061c18300c03020c1103044fffff0003f8003fffffffffc00fc706fffc00003fffcd95bffffe38381c1bf8fe3ff2fe073ff5ffc000000000003ffff1e6c0000fffff000306c1bffffffff0311ffffffffffffffffcffe7fff9f
  | 3, 7 => 0xfffff0003ffffffffffffc0000ffffffffffffff332cd9580000fffffffffffffc000f1e03c38003fc0ffe3ff003c3cfff83fff9ffffffffffffffc3cfffeffff9fffffffffff003ffffffffffffe3fc6ff1bffcd8000fff83ffe003fc0ffe3fff1fc3cf1e6fc399
  | 3, 8 => 0xfc000fffc000033320000333551c000e3e400000ccd00000ccaafffc0ff03ff003ffffff83ffe0e3fc6ff03ff003332fffdbffe0fffffffffffffc000cd9033340fc000ffff06c1bfffc184bffffffffffffffffff030c184b0311fc000000000000000000000000
  | 3, 9 => 0x38000000fe3fc000070001ee3fc6ff1bffcdb332cd95b3355038c0e300c900000032680cca0fffff1c1b36cdb332cd95b3355fffffffffffffc000ffffc0000ffffffffffffffffffffffffffe3f3e1c1bfeffbfc0fe073fc1effffffffffffffffffe073ffff
  | 3, 10 => 0x7c0ff000700000001f8003e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9048012000000155756b8155e0fe4a0fffd5a56bfff56b83ffffe1f1e7c7bf6fdbf32fd97bf35d6fb7fedffffffeaa8a947eaa1ffffff9282a5a97fffffffd55e0fe4a0fffd5a56bfff56b83ffff93fc0ff03ff001557fff83ffe06fb7fedffffffeaa8a947eaa1f
  | 0, 1 => 0x25153e4ebc7f1e828a146e8219fffff9282a5a97fffffffd55e0010104043c0f03c00f0063c018e0f0e3c3b36cdb332cd95b335501b5f0002a5a94000a947c00006bb3e6d7ffeffbab0e987bab1f6bb3e6d7ffeffaaa0a907aaa1fe5f5ffcfbf7fdea28a947ea21d
  | 0, 2 => 0x4ba3c4957f8fe3fc0fe073fc1e25153e4ebc7f1fc3cf1e6fc399fffffffffffffeaa8a947eaa1fffffffffffffffffffffffffffe1f1e7c7bf6fdbe20f907be21d6fb7fedfffffffffcffe7fff9ffffffffffffffeaa8a947eaa1fdbebcdb57f8fe3fd7febf3fdfe
  | 0, 3 => 0x61b1e6c7bf6fdbf30fd87bf31d93fc09202a5001557fff8155e0fe4a0928000003fff56b8155e04ba3c4957f8fe2a80a8072a81e25153e4ebc7f1e828a146e8219ebf3e7d7ffeffbff2ff97bff5ffefaebebb36cdbfffdfbdb77f59248092000000155756b8155e0
  | 0, 4 => 0x61b1e6c7bf6fdaa20a907aa21d4ba3c4957f8fe2a80a8072a81e1e0e18384090240cd026840ca26c03f00fc00ffeaa80007c001fe1f1e7c7bf6fdaa20a907aa21d6bb3e6d7ffeffbff0ff87bff1fe5f5f9082a5a97f3efdf7d51c061b1e6c7bf6fdbe20f907be21d
  | 0, 5 => 0x6fb7fedfffffffffcffe7fff9f6ab2e6d7f7edfbff0df85bff1fe0f0e3c3b36cda2208905a221593fc0ff03ff001557fff83ffe0fffff9282a5a96aa8a947c000093fc0ff03ff001557fff83ffe0000006d7d5a56955756b83fffffe4a0fffd5a56bfff56b83ffff
  | 0, 6 => 0xdaeac1b14380e17d75eb917de61f0f1c3c4c9324ccd326a4ccaa92f80ff037e001557dfb83ffe04aa2c495778de3fc0de053fc1ee04003c391244b33244903335525153e4ebc7f1fc3cf1e6fc3994916ce417c70e1694f1e13c38692480ff015a00155756b83ffe0
  | 0, 7 => 0x92480ff015a00155756b83ffe0fffff9282a5a97fffffffd55e025153c0c3c5f17c3cf1e6fc198000006d7d5a56800000002aa1ffe4a0fffd5a56aaa800002aa1fdaeac1b14380e03c30e1903c6660b0e2c3b36cdb330cd85b331593fdfff03ffa95557fffffffe0
  | 0, 8 => 0x93fc0927ea5569557fff8155ffb75d3f6ebc7f1fd7ff7fefd7f9dbffcff57fffe3fd7ffff3fffeeaf2e7d7f7edfaaa08905aaa1febf3e7d7ffeffbff2ff97bff5f65b5fecfbf7fdff3cfde7ff39d000006d7d5a56800000002aa1fb7fd3ffebfff1fd7ffffeffff9
  | 0, 9 => 0x4802c0014000e0280000100006e0f0e3c3b36cdb332cd95b335525153e4ebc7f1fc3cf1e6fc3996fb7fc9d7fdff6aa8a947ea81e25153e4ebc7f1fc28f146fc219b45c3b6a80701d57f57f8d57e1e5f5ffcfbf7fdff3efdf7ff3ddb45c3b6a80701c17f07f8c17e1
  | 0, 10 => 0x140c182800100400d0068400a0fe4a0fffd5a56aaa800002aa1fdbffc9202a5a83fd7ffff155e0b75d3ffebdff1fd7ff7feffff98cf313cc73632599acd927334a54acd8a9331cc730dcc6d730b44ba3c4957f8fe3b80ec073b81e25153e4ebc7f1f838e1c6f8319
  | 0, 11 => 0x155756b8155e0f3fceff3bffcdb777fffdbfff580f003c0336001112cd903334025153808285a17c3cf1e6d4180e0f0e342b26c9b332cd95b1351fffffbebbb7edfffffffff77f5e0f0e100224893332cd959114093e80ff03fa001557feb83ffe0
  | 0, 12 => 0x93fc0be03b7001557fff8377e0fe4a0fffd5a56bfff56b83ffff6fa3f49fff8ffeaa8a807ea81f93fc0db03fd001557fff83fde04ba3c242aa2a8bfc0fe07156016c02000fc0056aaa800000001f4ba3c4957f8fe3e80f8073e81eeaf2e7d7f7edfbff2df95bff5f
  | 0, 13 => 0x40a0c081330cc3300cc0533014ebf3e7d7ffeffaaa0a907aaa1f60b0e2c3b36cda2208905a221560b0e2c3b36cdb230c985b2315e0f0e51466c9b3332cd959994a000006d7d5a56955756b83fffffefae928224893fffdfbd955e025153a4ab87e1fc3cf1e6f4391
  | 0, 14 => 0x25153e4ebc7f1fc3cf1e6fc399e0f0e3c3b36cdb777dfbdb77f5ffffffffffffffffffffffffffe0f0e342b26c9b332cd95b1351e0f0e3c3b36cdb320cd05b321501b5f6d7fffffc000a947eaa1fb7fd3f6ebe7f1fd7ffffefd7f9e0e0c3c3b32ccb332cc9533355
  | 0, 15 => 0x4a16349555d577fc05740ffc1efe4a0928000003fff56b8155e0e0f0e3c3b36cda2208905a22151f0f1c3c4c932488820424880ae0f0e3c3b36cda6659b2da66b593fc0db03fd001557fff83fde04aa2c495778de2a8088052a81ee0f0e3c3b36cdb230c985b2315
  | 1, 0 => 0x914905243c0f03c03f01e3c078fffff9282a5a97fffffffd55e09a4a01304080200c3021800c62e0f0e3c3b36cdb332cd95b33554ba3c4957f8fe3fc0fe073fc1e6db7f00fea5ffeaa8a947c001fea4207d7d5a56bff256903ff5f1f0f1c3c4c9325ddf76fa5ddea
  | 1, 1 => 0x93fc0ff03ff000000a9402aa0001b5f6d7fffffc000a947eaa1f0000000000000155756b8155e093fc0ff03ff000000a9402aa004a020495558563fc056003fc1e9048012000000000300180006025153e4ebc7f1e96ba75ee9679b7fd39282a5a17d7ffffed55e0
  | 1, 2 => 0xe5f5fbcbbb7edff3efdf7f73d5fffffffffffffffe8ff47ffe1fffffffffffffffffffffffffff21112646bc6f1bc30f186bc319e0f0e3c3b36cdb332cd95b335593fc0f603e7001557fff83d7e0fffe0ffffff56bffffff83fffffe4a0fffd5a56bfff56b83ffff
  | 1, 3 => 0x65b5fecfbf7fdfb28ed47fb21d92480ff7d5a56955756b83ffffdaeac1b14380e0280080102806b45c3b6a80701c03a01d0c0341ffffffffffffffffffffffffff6fb7fedfffffffebcf9e7feb9fb45c3b6a80701c03f01f8c03e16fb7fc9d7fdff7ffcffe7ffd9e
  | 1, 4 => 0xfe4a0fffd5a56bfff56b83ffff4ba3c4957f8fe3fc0fe073fc1ee5f5fbcbbb7edea28a947e2215fffff9282a5a97fffffffd55e093fc0ff7fff569557fff83ffffdbffcff57fffe3fd7ffff3fffe03a004903f8001540fe003fc004ba3c4957f8fe3fd7febf3fdfe
  | 1, 5 => 0x25153e4ebc7f1fd7ff7fefd7f925153e4ebc7f1fc3cf1e6fc39925153e4ebc7f1fd7ff7fefd7f9daeac1b14380e03c30e1903c6620102242b06c1b030c184b0311e0f0e3c3b36cdb332cd95b3355fefaeffff7edfbfffdfbdbffffffffffffffffffffffffffffff
  | 1, 6 => 0xfffffffffffffeaa8a947eaa1f4ba7d4957f9fe7fc0fe477fc1e93fc0f603e7001557fff83d7e025153e4ebc7f1fc3cf1e6fc3996f173edffdff7eaa8a146eaa1f6c03f6dfd5affeaa80007eaa1febf3e7d7ffeffbbb2ed97bbb5f20b0e242b26c9b030c985b0311
  | 1, 7 => 0xffffffffffffffebcf9e7feb9f93fdfff03ffa95557fffffffe025b5fe4ebe7f9fc3cf9e7fc39901153000285a14000a146c0000b45c3b6a80701c03f01f8c03e14ba3c4957f8fe3fc0fe073fc1e4ba3c4957f8fe3fc0fe073fc1e4ba3c4957f8fe3fc0fe073fc1e
  | 1, 8 => 0x935c0ff03df001557f7f83ffe0fafae3f3f3ecfb3f3cf9db3f77fffffffffffffeaa8a947eaa1ffffff9282a5a97fffffffd55e0b45c3b6a80701c0280140c020101b5f0002a5a95557ffffd55e0ffffffffffffffffffffffffff93fc3ff03ff015557fff8fffe0
  | 1, 9 => 0xfffff9282a5a97fffffffd55e0ff5f3ffffdff7fffff7fefffff24000e4e94250bc3c50a03c3996f173edffdff7fffcf7e6fff9ffe4a0fffd5a56bfff56b83ffff93fc0ff7fff569557fff83fffffffffdbd7fdff7fffffffffdfe4ba3c0002a0a83fc0fe0715400
  | 1, 10 => 0xe0f0e3c3b36cdb777dfbdb77f5ffffffffffffffbbaedd7fbb5f4bb7f4957fdff7fc0ff47ffc1e01a1c0002a0a80000a80700000ffffff6ebe7f9fffffffffd7f9fefaebebb36cdaaa88905a2215b7fd3ffebfff1fd7ffffeffff901140e403c7001414f1e03c380
  | 1, 11 => 0xb45c3b6a80701c03f01f8c03e100000000000001112449011140fe4a0fffd5a56bfff56b83ffffffffffffffffffffffffffffff904803628020080030018002610000000000000154056001540093fc0ff03ff001557fff83ffe0fffffbebbb7edfffffffff77f5
  | 1, 12 => 0x25153e4ebc7f1fd7ff7fefd7f9000000000000000000000000000000000000000155456a015580fffffffffffffeaa8a947eaa1fdaeac1b14380e03c00e0103c0693fd3ff03ffa15557fffefffe0ffebcfffffafebffffebf3ffff6c03f008000a96aa80007c0000
  | 1, 13 => 0x1f0f1c3c4c9324ccd326a4ccaa0105100008120400020424000001b5f0002a5a94000a947c00004ba3c4957f8fe3fd2fe973fd5efffffff83ffa97ffffffffffe025153e4ebc7f1fc3cf1e6fc399fffff9282a5a97bbaedd7d1140eaf2e7d7f7edfbfe0df05bfe1f
  | 1, 14 => 0xb7fd3ffebfff1e828a946eaa19fffff9282a5a97fffffffd55e065b5fecfbf7fdea28a947ea21d6c03c00fc00feaaa800070001fdbffcdb57fdfe3fd7ffff3fdfe25153e4ebc7f1fc3cf1e6fc39925153e4ebc7f1fd7cf7e6fd799e0f0e3c3b36cda2208905a2215
  | 1, 15 => 0x6d7d5a56800000002aa1fe0f0e3c3b36cdb332cd95b3355fefaeffff7edfaaa88905aaa1fe0f0e3c3b36cdb332cd95b335592480ff015a00155756b83ffe0eff7ffdffffffeaa8a947eaa1f000006d7d5a56800000002aa1f93fc0ff03ff001557fff83ffe0
  | 2, 0 => 0x4aa2c495778de3fc0de053fc1efe4a0fffd5a56bebc50a03eb9ffe4a0fffd5a56bfff56b83ffff00a0c0000200800000801000006f173edffdff7ffe8f746ffe1f000000000000004451228044a0fe4a0fffd5a56bfff56b83fffffe4a0fffd5a56bfff56b83ffff
  | 2, 1 => 0xfffffdbd7fdff7fffffffffdfe93fc0ff6bff509557fff83fff9fe4a0fffd5a56bfff56b83ffffffffffffffffffffffffffffffe0f4f3c3b37cdf332cdd5f3355fe4a0fffd5a56bfff56b83ffffe0f0e3c3b36cdb736ddb5b73d593fdf9202a5a95557ffffd55e0
  | 2, 2 => 0x93fc09202a5001557fff8155e06db7f0082a5a96aa8a947c0000ffebcfffffafebffffebf3ffff000000000000001430618014602400300a80001c0280000c0001f7fdf9282a5a97f7fffffd55e0fe4a0beb91244bfff56b8377f5e0f0e3c3b36cdb777dfbdb77f5
  | 2, 3 => 0x25153e4ebc7f1e828a146e821993fd1ff03ff205557fffa7ffe025153e4ebc7f1fc3cf1e6fc39901b400002a5000000a940000004ba3c4957f8fe3fd7febf3fdfe93fceff03ff891557fffdbffe01f0f1c3c4c9324c8c30624c88af4fcfbebb37cdf33fcdfdf33f5
  | 2, 4 => 0xfefaebebb36cdbfffdfbdb77f5b45c3b6a80701c03f01f8c03e1ff5f3ffffdff7eaa8a146eaa1f6c02e00fc00dfaaa800058001f01b5f0002a5a94000a947c00006e020edfd5a56bffc56a03ff9fe0f0e3c3b36cdb332cd95b335500000000000000000000000000
  | 2, 5 => 0xfffffffffffffeaa8a947eaa1f0000000000000155756b8155e0fefaeffff7edfbfffdfbdbffff25153edffdff7fc3cf1e6feb9f93fdf9202a5a95557ffffd55e01a0a04344481200c1020808c2a1f0f1c3c4c9324ccd326a4ccaa001430000050140000140c0000
  | 2, 6 => 0x4ba3c4957f8fe3fc0fe073fc1e93fdfff03ffa95557fffffffe0fe4a0fffd5a56bfff56b83ffff4ba3c4957f8fe3fc3fe1f3fc7efe4a0fffd5a56bfff56b83fffffe4a0fffd5a56bfe856003fe1fffffff6ebe7f9eaa8a947e8219ffffffffffffffffffffffffff
  | 2, 7 => 0x6c03f00d400ff6aa80007c001e4802c0014000e0280000100006dbffcff57fffe2a80a9472aa1e93fc0be03b7001557fff8377e0e0f0e7d7f7edfb332cd95bbb5f000002c391244800000002221593fdfff7fffffd557fffffffff4ba3c4957f8fe3fc5fe2f3fcbe
  | 2, 8 => 0xe0f0e3c3b36cdb777dfbdb77f50000000000000141450a014180e0f0e7d7f7edfb332cd95bbb5f0001f000000a940000007c0000fffffffffffffeaa8a947eaa1f000006d7d5a56800000002aa1ffffffff83ffa96aa8a947eaa00fffe0ffffff56bffffff83ffff
  | 2, 9 => 0x10514144c932400020424880a93fccff03ff081557fff93ffe0dbebcff57fafe3fd7febf3fffee0f0e3c3b36cdb373cf9db377593fc0ff03ff001557fff83ffe00000000000000155756b8155e093fc0ff03ff001557fff83ffe025153e4ebc7f1e828a146e8219
  | 2, 10 => 0x6c03f00fc00ffeaa80007c001fe0e0c3c3b32ccb332cc9533355fffffffffffffeaa8a947eaa1f1f0f1c3c4c9324ccd326a4ccaafffffdbd7fdff6aa8a947ea81efffff9282a5a97fffffffd55e0e0f0e3c3b36cdb332cd95b3355fefaebebb36cdbbbacd95b3355
  | 2, 11 => 0x1b5f0002a5a94000a947c00000f071c1c4c9324ccc32624cc8a6c03f00fc00ffeaa80007c001f93fc09202a5001557fff8155e0daeac1a10300c03c30e1903464fffffffffffffeaa8a947eaa1ffffffffffffffeaa8a947eaa1f1f0f1c2c0c1304ccd326a4c4a8
  | 2, 12 => 0x6c020008000002aa80000000000000000000000155756b8155e092f80be0336001557dfb8377e00c03100c40032488800024000afffffdbd7fdff7fffffffffdfefffffffffffffeaaba95feaa7ff0f8e3e3b36cdb333cd9db3375
  | 2, 13 => 0xe5f5ffcfbf7fdfb3aedd7fb35da5f53fcebf7f1fd3efdf6ff3d9fffffbebbb7edeaa8a947e2215f2f8eff3b7ecdb777dfbdbfff525153edffdff7fc3cf1e6feb9fe1f5f3c3bb7edf332edd7f3355ebf3e3c3bb6edbff2ff97b7755fefa0ffff7e56bfffdfb83ffff
  | 2, 14 => 0xffffffefbf7fdffffffffff7fd00b0e000224890000890580000ffffffffffffffebcf9e7feb9fe5553fcfbd7f5ff3ef5f6ff3ddffffffffffffffffffffffffff01b5f0002a5a94000a947c000027b53edebfff1fd7cffe6fff99ff5f3ffffdff7fffff7fefffff
  | 2, 15 => 0x2400300a80001c0280000c0001e3f0e7d3bfecdb772ff95bff55b7fd3ff83ffa17d7ffffefffe0f3fceff3bffcda220a945aaa150000041444812000000000880affff3fffffff7fffffffefffff6fb7fedffffffffe8ff47ffe1f00000000000000000000000000
  | 3, 0 => 0xff5f3ffffdff7febcf1e6feb9fffea0fffffa56bffffeb83ffffffffffffffffffea8f947fea1f0000000000000155756b8155e0fffffff83ffa97ffffffffffe0daeac1200200803c30e1901460ffffff6ebe7f9febcf9e7fc399b45c392800501403f01f8c01e0
  | 3, 1 => 0x5051c0c0c1304c0c30624c088fffff9282a5a97fffffffd55e0b75d3ffebdff1fd7ff7feffff9fffeeffffffdfbffffffdbffff00000091418060000000002806fffffffffffffffffffffffffffffffffffffffffbefdf7ffbdfff5f3f6ebc7f1fffff7fefd7f9
  | 3, 2 => 0xda4a01b14180603c3061803c66fe4a0ff815a003fff56b83ffe06c03f00fc00ffeaa80007c001ff7fdffffbfffdff7fffffffffd0000000000000001700b8001e06fa3cedfffafebffcfea73ff9ff2480ff395a44b77756b83fff5ffffff6ebe7f9fffffffffd7f9
  | 3, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffeff7ffdfffffffffefff7fffdf93fd0ff43fff03d57fffe3fff824143a4a80701c03c01e0c0381dbebcff57fafe3fd7febf3fffee4400fcf95254bf3e54b03f3ddfffffffebfff9ffffffffffff9
  | 3, 4 => 0xffebcfffffafebffffebf3ffffb3fc2ff2bffc1b577fffcbfff1fffffffffffffffffffffffffffffffffffffffffffffffffffffe4a0f6e94250bfff56b83d7f9dbffcdb57fdfe3fd7ffff3fdfe6000e003800cda220000580015ffffffffffffffffffffffffff
  | 3, 5 => 0xb7fd39282a5a17d7ffffed55e0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebcf9e7feb9fdbffc9202a5a83fd7ffff155e0fffffff83ffa97ffffffffffe0fffffffffffffffffffffffffffffffbebbb7edfffffffff77f5
  | 3, 6 => 0xff4b0ffffdaf6bffff6be3ffffc0e0c1810300c03020c1103044fffffdb83fda97fffffffffde0fefaeffff7edfbfffdfbdbffffebe3c7d7ffafebff2fe973ff5fff5f3928285a17ffff7fed55e0fffffb6aba7e9fffffffff57f1ffffffffffffffffcffe7fff9f
  | 3, 7 => 0xfffff9282a5a97fffffffd55e0ffffffffffffffbbaedd7fbb5fffffffffffffffebcf9e7feb9fb7fc0ffebff50bd7ffff83fff9fffffffffffffffffffffffffffffffffffffffffffffffffffff3fceff3bffcdb777fffdbfff5b7fd3ffebfff1fc3cf9e6feb99
  | 3, 8 => 0xfe4a0fffd5a56bbba44903bb5f1e0a0c3c448120ccd12280ccaafffe0ff83ff003ffffff83ffe0f3fceff03ff893777fffdbffe0ffffffffffffffbbaedd7fbb5ffe5a2ffff5ed7bfffd7bcbffffffffffffffffffab8e9c7fab1ffe4a0928000002aa8000000000
  | 3, 9 => 0x4803c005400fe2a8000070001ef3fceff3bffcdb332edd5bbb55130c0c300c900044532680cca0fffffbebbb7edfbbaedd7f3355fffffffffffffeaa8a947eaa1fffffffffffffffffffffffffffebf3e7d7ffeffbfe0ff07bfe1fffffffffffffffffffffffffff
  | 3, 10 => 0x905c0b6000700001701f8003e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 465 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 465 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 465 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 465 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 21
  | 7 => 296
  | 8 => 187
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfe304dd1efaf3afbe38940badabc7c5bcc5d8057c774283cad3e73dcaa26a3119dde427899cf0f048f123cde880a6cef81688fdc7a1c168533e158cf252a219f20046cf51ddda848056ba037043de4b303cb6e3c
  | 7, 0 => 0x1edb88141dd37b561c9b82401ba8c3501ae869901ad303bf19f6988819a37236195e111b1931313f1838238b172f289f16db87d516d9da461677a17615e7beba14cb53df14a7a45914a557e0146ac20b13a9910b130cb9c812bff7f912344f22122445001221086011ed677b10cc6ada105286ac0fa5401f0f8507840f3ad1d20e53a81e0d69f8b30c7697f70c51f0e90b802fe30b20270b0ae507220ac65b250aa61d9b0a373a720975d7d2091f22d8091783d608d2564307c4f17b074f518406ec4776060a6a3f057547160562d82e0508f76c04bc783904597f0c0456ab7303ab2eb5039d8bc802df34f902dd72760285c8da01c0a2e700ddacaa002bd691
  | 7, 1 => 0x411cef8640b9507d407c88213e06d4c33d79f0be3c9ad2403c7aba583bf15eaf3bdd40a63b7ba0d23b54e5a03abf5c353aa6996f3a98b8af3a3fb75d39a231d337235dc336b876023679a9ba3621d650343e2e1c3431acea342ef2dd34169700335a973e330fd5ca32f7a626327e91ab32607e9c31e4291430cc821c2dc2dfc42dc2b55f2db8c1c32d8fa4172d3c4e342d2626e52cd3970b2ca25c9e2bb7946e2ba14e5f2a0d35d9285f776327b71d7426eb0ba526cf67d325b8ea7e25b09a142592bbe825302d0b24e08d7223f4142323d66c0123cf31172398168022d4f880228d49a221811b9d20e55250208cecac2086e9f0208546f61f88a60e1f150aab
  | 7, 2 => 0x756ed074744b2fc6743d49b072ba791d728c1df77261ed797211401b70c409cc709007b3705096566e9a90b96da735336cf2dada6c3955c36bc734426a7398016889e073685b5494679e9220679d2e7c65a0717364b2fce364aa0441640b0b2163e67dd563e0daa3638280e96333ab2060fd27c8607aee0f5fec8ce45ec9c80b5dc433835da550395d5bc15f5d2a089a5d2738d75cbea7345c9ba9595c35b7855c19f3645be9bf4c5b2597be5aa9b1995a659f5159b2f5d3597c38835908c12d58abd5f6588dd5fc547ddd8e53f4d42853e2c52953ba0d8351fa356a4f794c924f29e0d14e924c5f4deb8f024d34ddb04acb698b46ccef2a421dfd19418a727e
  | 7, 3 => 0xb25789bbb0f7444ba8a488f4a890d603a64fb4a8a4bc5e18a355d875a28f9fb3a20951b7a11191f49dbfc3e49d8085719d693aad9d265dc797acbdb1973c9ebe96d95f659602e4ce94cd206b92eb22e5901edd428eac1c1c8df3f5888d6196138c5bedf68b41cc588a6c67b389a8159289602e0788aaf131887a3a62882df2678698f625857a9b8084e0a4b3846045eb84408b8683e6ada883b1fbbd82bdd06b800163fe7ff077797fefb15a7f7890767f34ac6f7ddf8e827d6d98b07cea26557c868a167c35fc257c14b8b77c0430ef7bfd909a7b92d5907b5378e87b35cfc17afae5a77a7d515179f6d084787d4dbb78273e6277dab3ce7791050e758df98c
  | 7, 4 => 0xfcef2995f72cb833f55246cef477ebd1ef3c85c6ebc13645e6d02b6de58bbf71e53c10bfe270f368df752a01debad3e1db89aee9db640746db57c61ada925f1dd6cee20ad40fa247cdd53e1bc7bf2e41c79af264c5b8d00cc412c2bac3569fdbc31ddb72c254dd41c24e5a2fc11c134cbea24833bd3559e1bcc6eaa0bc40f28bbc2492beba2a447db9a197a3b934e840b8734063b777c4cfb5c72fceb5a4d64f
  | 8, 0 => 0x375cae6735758c3a353ad8eb31cd2cc231caa44b316d48f4315793512f2a78582eaf12402e1d54c32dbc729b2ccb26342b6edaf129d9da5e298a64c92946da27281f5435264ef7d724ebbc0223c8f7f123ba19b0227957f721bca9591f233dd11dedaf2f1b5837d81aea0a4d194af0fa1795e897166637bb15d5932113753dcd134c04e31203cd3d11f56dd811984aaf1133706110fb98ac0fccaf800f3fa5900ebc67fb0e0eabe20e0815b50dd52f760c0d30c80a318f1509d68ccf089092cb0833f08107db97c8074f616d060e483705dedabf0542e9eb053879fc04d926380449746d03b7b6530373a72902aad2c502364b0c017be39a00e490f200e34df1
  | 8, 1 => 0x74c2d76b748f851c73ce2ab66ffad12e6fe334a96dbc6b376be756ea696c7d4d68fd01ac687be4eb686b79bd67fd978d6673a3f365a9e554657e3cb1653f837664fe0ced61ea5a3f615fcb716123ef4760b4fdac5dfdfb1f5d9313835b8e454f5ab1743c58d9d417586cdc5d57071c3856f6dacc563eb45255eec6f455ca6f1f544945c953064a7252d9dbb350a5f51e4fd5168d4d654bd94d625a1e4b68370a4a46c8134999d4f8493fdda9475dbbe84732c7a146710d204518904744fac76444bce07c43007ac440fbaa5140c7e7073f2081f13ef803273dd234a33d4653de3d421e443cecc7523c82caf53c1a0eb13b7a38d33a5d6d8d3958a0f3378e462f
  | 8, 2 => 0xfbb07c3ff4d53b27efced22eea6b2033ea52f08fe90c618ae87f2d23e4c69a9de39c45fae2a438f4e1b418c1e02ff8c6def13f23dd4e61d9d85ec19bd5785759d0a04b2ccf539ec1cb166e46c28895cfc23db30dbf5373f7bf203be4bc493651bbec2fc5bb73ec4eb91526ddb8d96746b8c5c946b1c03c6daec60e88ad2b887fac905a35ab8343f39ea809f79d88b8ae9be8037b99a889eb988a940b96d0746a95beaa369575775e9422854892e93b1e9222e7708a5c003187eccaff85618e7785096e7583f51b858245fc6c8162dfe37df89e587b9511f5775fe21d769239d875835276757c98e97506df3b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x541002a08015040000000541002a080150404a8202541012a080150400a8200541012a080950400a8200541012a080800008a820254100
  | 7, 0 => 0x2a08000000400000000010000180000800000000000000180000400002541000000100000400004000020000080000800002000010000000000800002541000000180000000004000000000000000c0000400002
  | 7, 1 => 0x800000000010000180000400006000010000080000400004541000000080000000004000030000100000000006000030000000000800000000020000080000800000541010000180000c0000600002
  | 7, 2 => 0x100000800006000000000100000c0000400002000001504040000600000000018000080000600000000008000000000000001000001504000000400003000010000080000400001000019504040000000001
  | 7, 3 => 0x6000000000115040000004000030000180000800004000010000180000000006000010000080000c0000600003000010000000000000000000008000080000400002000000000080000000000
  | 7, 4 => 0x2a08000000c00006000030000100000400000000020000100000c00000000000000180000400006000010000080000800004000020000180000c00002000000000000000000006000010000000000c0000454100
  | 7, 5 => 0x1800000000040000200000000000a8200000020000180000400006000020000180000c000020000000001150404000020000100000800008a8200000000000000000800002000000000100000ca820000001
  | 7, 6 => 0x180000c00006000020000000000000002000000000100000000002000030000000000800004000012a08000000000000000020000080000c00002000010000080000000000000020000000000c0000600003
  | 7, 7 => 0xa208000000c00004000022a08080000400006000000000080000800006000010000100000c0000400002000000000080000654101000000000080000200002000000000080000400002000008000040000000002
  | 7, 8 => 0x80000800004000020000100000800006000010000180000800006000010000180000c00004000010000080000c00006000000000100000000004000030000180000c00002000020000080000c0000000003
  | 7, 9 => 0x10000000000600002000018000080000400003
  | 8, 0 => 0x100000400000000010000000000c00000000000000000000800002000020000000000000002000000000000000400000000020000080000c00004000000000080000400004000000000000000c0000400002
  | 8, 1 => 0x100000800004000020000180000c00006000000000080000c0000400003000018000080000400001000010000000000400003000000000040000200003000008000040000400003000000000080000400002
  | 8, 2 => 0x180000800006000020000180000c0000600000000018000080000000001000000000000000400001000010000040000200002000000000080000200000000018000000000600003000008000040000600000
  | 8, 3 => 0x800004000020000080000800000000030000180000800002000010000100000c00006000030000100000000006000010000100000c00004000030000180000c0000400000000008000040000400000
  | 8, 4 => 0x800004000020000100000400006000000000000000400002000010000100000c0000600001000010000080000400001000018000040000000003000000000080000400003000000000080000200003
  | 8, 5 => 0x4000010000100000800006000000000180000c00004000030000180000800000000000000080000400004000020000000000000002000020000080000c0000600003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 190 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 190 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_928 : ∀ i, 928 ≤ i → i < 933 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 928 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 933 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))))))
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
private theorem z8_624 : ∀ i, 624 ≤ i → i < 632 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 624 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 632 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624))))))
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

def target (x : Fin 7 → Bool) : Bool := (340266403157069235370796900632871567360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100966__k11_aux

theorem PEqualNP.Outside.V_meta_100966__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266403157069235370796900632871567360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266403157069235370796900632871567360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100966__k11_aux.upper, PEqualNP.Outside.V_meta_100966__k11_aux.lower⟩
