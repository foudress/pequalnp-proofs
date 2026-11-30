import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112382__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfaaa0000f0000000f000000000000000faaa0000f0000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfccccc00f000c000f000000000000000fccccc00f000c000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfeeecc00f000c000f000000000000000feeecc00f000c000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (29, 61), (29, 93), (44, 60), (45, 61), (49, 113), (52, 60), (53, 61), (53, 117), (56, 60), (57, 61), (57, 121), (76, 92), (77, 93), (81, 113), (84, 92), (85, 93), (85, 117), (88, 92), (89, 93), (89, 121), (97, 113), (101, 117), (105, 121), (108, 124), (109, 125), (112, 113), (116, 117), (116, 124), (120, 121), (120, 124)]
def r1sG : List Nat := [28, 28, 29, 29, 44, 45, 49, 52, 53, 53, 56, 57, 57, 76, 77, 81, 84, 85, 85, 88, 89, 89, 97, 101, 105, 108, 109, 112, 116, 116, 120, 120]
def r2sG : List Nat := [60, 92, 61, 93, 60, 61, 113, 60, 61, 117, 60, 61, 121, 92, 93, 113, 92, 93, 117, 92, 93, 121, 113, 117, 121, 124, 125, 113, 117, 124, 121, 124]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [58400103816252, 93583939026012, 62798217436220]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8e6157f1
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333000000003333333300000000cccc0000cccc0000cccc0000cccc000300030003000300030003000300030008888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23d486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7387c3f368763bfffc01ff0f83f9fcf0600603f05f6db6cffffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe73b7dbfb69f6fbfffe49ff5ffffffffa61b6dbf5df6db6cfffff24a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (28, 60), (28, 92), (30, 62), (30, 94), (42, 106), (44, 60), (46, 62), (46, 110), (50, 114), (52, 60), (54, 62), (54, 118), (56, 60), (58, 62), (58, 122), (70, 78), (74, 78), (74, 106), (76, 78), (76, 92), (82, 114), (84, 92), (86, 94), (86, 118), (88, 92), (90, 94), (90, 122), (98, 106), (98, 114), (102, 110), (102, 118), (104, 106), (108, 110), (108, 124), (112, 114), (116, 118), (116, 124), (120, 122), (120, 124)]
def r1sG : List Nat := [14, 28, 28, 30, 30, 42, 44, 46, 46, 50, 52, 54, 54, 56, 58, 58, 70, 74, 74, 76, 76, 82, 84, 86, 86, 88, 90, 90, 98, 98, 102, 102, 104, 108, 108, 112, 116, 116, 120, 120]
def r2sG : List Nat := [78, 60, 92, 62, 94, 106, 60, 62, 110, 114, 60, 62, 118, 60, 62, 122, 78, 78, 106, 78, 92, 114, 92, 94, 118, 92, 94, 122, 106, 114, 110, 118, 106, 110, 124, 114, 118, 124, 122, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [63902040346172, 59572915162684, 31285992115772, 118876881697884, 94687762463822]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc9dcc0d1a2731a4e77c76deb4900c2cb14e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000000000000015555555555555556aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0x2828282828282828282828282828282c4444444444444440000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x54319065432086432170665432165432106
  | 7, 0, 0 => 0x5432106
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfff001f000000fffffff000ffe0f80fe0fe1ec70e1ee1ff36c1d91ddf00fda7dbb9ffffff0000
  | 0, 1 => 0xc93e26e22000fda70000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db00150000006ccafff924ffeafcaff0fedee75edfedffb6c7db7ddf5bfdafdbb9ffffff9335
  | 0, 1 => 0x49382482205bfdaf9331
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (42, 106), (43, 107), (44, 60), (45, 61), (46, 62), (46, 110), (47, 63), (47, 111), (49, 113), (50, 114), (51, 115), (52, 60), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (70, 78), (71, 79), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (81, 113), (82, 114), (83, 115), (84, 92), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 106), (105, 107), (105, 121), (108, 110), (108, 124), (109, 111), (109, 125), (112, 113), (112, 114), (116, 117), (116, 118), (116, 124), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [14, 15, 28, 28, 29, 29, 30, 30, 31, 31, 42, 43, 44, 45, 46, 46, 47, 47, 49, 50, 51, 52, 53, 53, 54, 54, 55, 55, 56, 57, 57, 58, 58, 59, 59, 70, 71, 74, 74, 75, 75, 76, 76, 77, 77, 81, 82, 83, 84, 85, 85, 86, 86, 87, 87, 88, 89, 89, 90, 90, 91, 91, 97, 98, 98, 99, 99, 101, 102, 102, 103, 103, 104, 105, 105, 108, 108, 109, 109, 112, 112, 116, 116, 116, 120, 120, 120]
def r2sG : List Nat := [78, 79, 60, 92, 61, 93, 62, 94, 63, 95, 106, 107, 60, 61, 62, 110, 63, 111, 113, 114, 115, 60, 61, 117, 62, 118, 63, 119, 60, 61, 121, 62, 122, 63, 123, 78, 79, 78, 106, 79, 107, 78, 92, 79, 93, 113, 114, 115, 92, 93, 117, 94, 118, 95, 119, 92, 93, 121, 94, 122, 95, 123, 113, 106, 114, 107, 115, 117, 110, 118, 111, 119, 106, 107, 121, 110, 124, 111, 125, 113, 114, 117, 118, 124, 121, 122, 124]
def mpG : Nat := 0x7fffffffffffffffffffff
def pool6G : List Nat := [65005863722044, 127987564297330, 94687775781198, 100258418408526, 31286007525692, 118876898540892, 127987566595698, 60676738476604, 120239629679694, 95894260956273, 100189699390556, 58400137694780, 120083786120305, 120222165061212, 120222383234126, 63902055362876, 31303255346748, 100257946811498, 132075536137308, 58744003251772, 59572929655100, 119981646899804, 58400136131132, 100189698931790, 113642493262954, 31286008958780, 60607750822972, 60676738739772]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 60
  | 6 => 599
  | 7 => 2294
  | 8 => 1172
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd9534d6fd7d1f6af7e8f83ef65d31edf39d1783e93a5490e675ff9de6118a2edb1a7b0ada23414bd1d32ff3ccf78d9bc8d97595c11e7edec0aa6fe7bf490d31bcd29e23bc191a90bb81bbddb3e4a9dcb21aae50afdc3be8af206200ad226727ac64ddeaaa0deb28a4a9904aa2a6736ba1ea9983a0261a989f7b4f2a9e49a7449acad47a91e4d7ee8d570e1288c9a4257f9201db7d7305666e112a9d6b272fd66330f82f63090d095acd30e555fb2fb255a72cb74d12cdfa46babd8a3a88e66f309b690029131d9d20c9c8ce1e11463e188e276f156770b00fa6cb1d07a62c8a05198eff02a0e81101c90025003b3194
  | 6, 0 => 0x1c8bfb3f1c8224e01c212e051b56671b1ada66801a6300cb19e4ccb419d7d2791836442517f6bf5a17f1b276175fd78d16eef7de16cc547a16acae38168b058315e3fc881523394c1486977c14820ea513863b64133958aa12b3e27b12b26ad512a31723125e73851208061711cc76e7109e77481096797910459ded0fc615a70e492eef0e228d240dfdc9e40dc049ca0d8a932a0d83eb510cf95e9b0ba6301f0b0690ba0a380ef10a256a5c097f03250944bef2093389f708b11dd40750ceff064141de062a8c400615ffd40545969204ee6d67047c4d100453b61d0425aabe03eb20ac0361c24b02941f4d01e7c6d701e5ae7c01c6b552013d80ab011950f7
  | 6, 1 => 0x35e19de9355dcc6f351a2db434e594ec34625010345ff81933d48d43336759cd334a799e3340ec2533354f0432ebfb0e328d6a4b3265fee830ba5a91307309c32f47cd702e69cbf72e1a1e2d2dc567e92da9c48b2d3516c12d23ed9e2ccb3edd2c81572b2c722a542c14dabd2c08b6202ba91f482b756ebe2afe22fe2a8b82522a7b249b2a7904972a4ebb1e29a04cfe2835123127613988275d3e8d274de056273a14b3270d9af626f65058269faf1c257287e92554cb7b251e2c4d24f295d52495a00a241400b923dca28723552245222beb0021b7d72221a6e7b12158b6b720c37624202af72b1fa247d61f8e1c2a1e7267fe1dbfa6541db701da1d7b666a
  | 6, 2 => 0x5145205950dd762d508c0160504e26045049770150383d6c4f1c5a4f4ed388a14e34d1ec4dda61ab4d3904174cb76efb4c1573b74bec5cb14bb5eec24b4c56e34ad926fb4a722e714a219f004916637049048f0148ed235c487d0113486b8e4047c400ce4732cadb47316b0846500826452e3c1844b7100c44740782442f1a90441ee5034416949943ebabbc42154ffd406b178140238a393fc4d69e3f8ac88b3f65e7f43f18c1643f187e283e4c2ba73e2a55273e26cd303d63938e3ce114f33bf173d33b8b1ec73afb30663a7f1702386f36d2386e5ce637ea9a4a37e1ea7f37dbcef537aecd1437ac8ed837680bec3701c3713700cc31367d8b8736584842
  | 6, 3 => 0x6b7154076b444c1d6b19ab7669e81bbd69cc4a9269a88fb56986089d67e495fa67d783e267bd7f8a66f704b166d80b8766bc691a6629f58265fe0fb165d019ce6512359963b79af462ed0c3662950f4a626a44de6240b3c06227764d618ecc986124b10960cce5f65fd5ab9b5fca10c35f34755f5eefc66a5e048e135d0790215cdba91e5c4808005bd57d685bbe0abb5af02d3f5a7f16b65a0d639959a5c11f598f08b7594311d4591270ca583296c658150d435770af835730dc3756eb6a25569884715693061e566cc13655a4f1ad550af2ec54b03b235407958253eff04153a1cb205335e4815318de44524bda185220e07b51feace25192e36b5156849b
  | 6, 4 => 0x8519778c84139599836b2d9e82c26517828eba848246d52882015d0e812efffb812b696a8126d64d80c7a33d8009a67d7fc6f6717f54d1e87e120ec77d99792c7d5376e07c27438e7bea158a7ba544237a7fede97a2d37507a11cc447a0e41ad79cd74b1794bd16279079625789afcba787ce677784c4c497823762a777e651177672ddd7711f06776e0827276ddcd1c76b5a1fa75e2df4975a32ae97521280874aedd497462012272fb1f7c72a14438728d3149724e747172170d3f720da31a7160cb43714cac3770f87a4770d510af70b43eed7062fc8e7009635a7002a95e6f6609b36f03d5d36d76b1276d25df1b6cfcd7956cf76ed36c3b4ed36bbe70c5
  | 6, 5 => 0xa038174b9ed14b879e49a7449e2e21019df70ea59dbc7d5f9d3a01dc9d25c26a9c242b5b9bf1a7c799259f9c991f8330990caf679834ad0797b4f07097535b88965048c595932e60955927bd9545c494953b0fd994a9d6f693d7a9e193b6f2cf930481419267523391baa69f915ad857911a78de90952a709077ff1f906ec0408ffe208c8f3ecd3d8de911448d129dfd8cf978fa8cdb9e198c98cfbe8c377d688c03d5198befd71f8bd5f4248afb6b4f8a72b4818a66a0ac8a59df148a0d6b8989e61a0789c65c0b89b1e63389655847890e09fe88c4b2de87fb71e287f6e2458796e6958770d2e98756b3688732e838866a15f8858214c68572b70885536628
  | 6, 6 => 0xbd948191bd58f4f8bd059b76bb1c93a7ba8deeddb96108cfb9297969b86dfa2cb804a5f2b7b98f21b770f38db620afe9b59e9034b590a8ecb3b2c30ab36cc8c7b34b37dcb1c02771b1b5d538b1893153b169cf96b14341cfb122341ab0b71230b0704765b013fb72af6be562af458592af31f3d2af1674e4aed2ba06ae16e01eae0862e2adf4fb33ac6b3175ab7ed8a2ab053593aaf9a4d7aa6d90f5a9f3d39ba9e1b883a9d81968a98a673da8fad337a8b10bf0a7de9c7da7ccc80ea6797ac6a666a51da5c3bba6a56b7672a5627e44a5623ef9a53e8682a529cd97a4eca9a9a4e90f71a4bf1dfca4aef27ca4416bbaa2b3650ba28ef03aa2480544a1bdea7c
  | 6, 7 => 0xd5ddbf54d58ea666d4dbe362d31e9193d2ec3ae1d2da1a46d2b8c099d26ab654d24783b5d1fe8ff3d191a5ecd1556a56d1553f31d12d4ba0d120adf0d05389f7d0236fbbcf8ef8eccf71a7dfcf190bdfcec54f69cdf6d989cda9f147cd91cf85cd7e540fcd708399ccfda244cbf19490cbc6ca24cb78c11acab14746ca86a9d2ca2017aec9aaf8cec9439cb4c8ee7f8bc84089b4c719bfd3c6f4f36dc6d2baefc6bd5fafc62a5cc8c5a451c9c5058e50c4bfaa27c463debec405e489c31dc0d4c2e12111c289b0abc259306fc18e893ec126144dc11ed75abfef8b64bfe663bdbfd490a2bf778c79bf2e0c2ebf2610d7be57dd98bdf8c20abddb12e6bdc4c755
  | 6, 8 => 0xf45b676df4433438f35cf643f3284a41f2b6a19bf28e4b8ef1e4f09af185ecf7f184c1bef16a1490f1628940f0fd8a54f0f62d85ee6ac0e0edd456f1ed990fdfec41a258ebdad70aeb44f827eb0d498eeaec39f0ea936afbe8919936e83b0c22e824142ae7ac0757e76be138e74f12ace704dad0e6c3aaefe5ba65b1e508611de4d84ca6e4a9bb55e426bdc4e392bed3e3157cc8e29fc211e28c2cb4e275bdaae25ccedae21d60fae0c9961be0a272b6e05d2cebe0247e7edff3a277dfb86c18df90ccfadf5a1266df4548b4deb74dabdcd10e5fdc1bd68cdbcbd794db5e2894dacc8cffd99c9720d8ad908ad8a75936d88e0cb0d83a6847d7ae4fd4d755e02b
  | 6, 9 => 0xffb3482efede525cfeb0d464fe3f463bfccd703cfc74ac1afaec6468facd380efaa8fde2fa9a7e07fa20df98f95aa5d2f94cd436f9248fb0f87c48d2f758ad2df6bdedb3f6b22716f6792655f5d78a13f55d9fa3f4a46474f490ecd5
  | 7, 0 => 0x6e6a5af06e68293069311150679547206702c4b064302cb0630f1ee0625404d061fa530060dadcc05f3d59705d95f5205b0d54a059368410587632c056c0a58056a15c805382aab05356f3f04e2684b04d04f7504c274a2049cc46f049c212e044817e30409a9b2040352d803f8ce1903f27b3a03d1490503ac647f03ab2eb5039d893d034829b8031927a10307533202d6b59702c36ffb02c0323a02af43b602a8ae2a02941f4d025be68502451e7e0217769f01e7c6d701db182601d9bbc601c0a2e701b907540151c79901261974011950f70104198300eb1ce200e3454100dc2c9a00c923eb00bd337000a943aa00828467005c1ca1002734cd00086ca6
  | 7, 1 => 0xc51f0e90c5044100c33e2950bfe21200be626c50baad0170b9faaee0b65848b0b5aefaf0b5267ab0b4e86960b4507a70b37ca880b1edaba0b0bcbd80a9c659f0a91bd830a7485a10a6f5a300a614bb00a5fd68b0a5779500a5100080a4866b60a43b18d0a3ba75e0a35e04f0a16031a0a0e18860a03363809ecdd2d09e8b8d709d4292b09c7034909928d3a097a66210975d7d20944c5ab0944bef20942ee0608ff05a508ec05ad08b5a2c808b11dd4089a90f10891d3ec087b508f0877c898085b41480854b334082212a4080ed28007b3f6a507afb5330798688407809de4076ca8b50758499e0755a6990752c67507356dfd072f7f9a06f3af7a06eb86ba
  | 7, 2 => 0x156d47f315611b671557faf4152e33751525feb914ea93a514e9bf2214c0bcb214a27132146ac20b14260f3d13f61b8c13db80c413cca60e13c0d07813a885501399e5af13870ab2137d159a13675ed81364e40d13525e14130fd46b12373fbc12244500120d0f3e1184775f116fd0db115dfbf9113bba2e110d860010e7060f10c2f50510a1038e1092fa6510820ec21019c3b4101631ce0ffd77280fd04d310fba4e5f0facef040fa5fd120fa5401f0f9f9f670f4dab8f0f4879e00f34b9810f16690c0efe9d130e9bbe830e6fa2b50e6595c50e617db40e150fb00dcbec5d0d7142740d69f8b30cd661dd0cd142340ccb350e0cc3bc770c88f8110c52c671
  | 7, 3 => 0x1bf5e1041be5404a1be3ded31bd7173a1bbca6341baf46be1b93884a1b81a0291b591b101b57aeb41b4ae3291b1c2f171af33dff1ad7126d1ad32a771ad303bf1ac2fba41abfa9ea1abab8251a8af6b41a8938d41a609bfb1a156fdb19f6988819edad7f19cc541719c58f4719a5d99819a37236198d37cb1973fc4e195324bb1931313f19233267190d62d619011df91885cd541874ded01815c0da17e67a6017e63dee17bf34b417a6ddae179f56e01771ffda175e0d31175808f01720c06617115e6916ebb48e16d2a80516672ff0166030cc165ad6cc163d5819163d2d1716338ce7163044fe160187df15e7beba15e1007b15c9631715c87a01158ea45c
  | 7, 4 => 0x22853e74227764612271615e225700802254bfff225358f3222d056d222105b122139fbc21f97daf21b89a862192358f21833ea1211fb18b210621ad20d44a1520c57e8d20b16fa020ae55402095c482208e2214208cfc252086e9f0204a2fe520401974203fc9492022f7f5201b7f3d2014f6c6200418632003596b1ff036351fe417a51fb56d7a1fb278471fa1abf61f384a711f33d85e1f0ffb8b1ec9a6f71ec6fe841ebb6f221e6a2cb51e4bb9171e40eba91e2ef8a01df8bd821df2033f1db1811b1d3c2d0e1d2d173c1d1df0f71cf51ab41cbc460c1caf01861cadccc41c8e841f1c8014c21c71e4881c5b2ca51c355ec21c1edb651c1b4f211c0f84c2
  | 7, 5 => 0x28e7344628cc5aa928b5cf0b28b48a2f28ab0abf28a985ec2891e9e22879f2b52875e74f28727a4428343249279bda77278b7ca5278056112773b8db277030e42757fe68274327e32738bc49272ca486272a95882701554826a0a84a2699e792268b5817267a268c267858ab26668a4326653d7e265d76572647d3f2263606932611e7992604191425fbf88525de164a25c8bcd825c134f625b8ea7e259602d125615580254128a7253caa9a251ff9a024fb646024b2ba81248c8bfe248b05f6246cacb82413e44d23f4142323daaaca23ba3a99238c1e28234d7525231f235d231151c22307a13a22f80cc922ee679722e550bd22bed46022b4a6cf2290d028
  | 7, 6 => 0x3020404e2ffe65202fce003c2fbed9f72fb12da92fa98a592fa77c282fa1bc442f996bda2f60310a2f4f3ae72f3605002efc0c8a2eb007202ea2529b2e7a9d432e44bd4a2e2d98992e2af0ab2e17c79a2e08965c2dfeff862dcef4e22d8fa4172d7306ce2d4018832d36a8552cfc5ec32cf997152cf1b2a32cd197e92cc663a72c8ff57a2c8fca552c76e7bc2c5edd722c5170532c4f33532c46766c2bdfc8002bc41b672bbf38c12bb31bf82b8dda0b2b895bc02b57f9062b2ee6b12aff62512ae907422adb17f52ab7031e2aaf75172a7b249b2a5c92ff2a5397032a4e6ff529ffda8d29fb7a3429e3487529e0b7ed2992d30e296ceded293cc1c12931c029
  | 7, 7 => 0x36c96b7d36c2c61036b3e98136b1bf2b36ae235836a54b323698b3b8368c4a3b365aa9d43652973f364a8554362166ce361b784d361560093602158435fff72035eabe0035d2ac59356865c83539ee0d3535c065352a871634fde58b34fd8f9434f5a8ff34ee810e34d99d8934d5f65034b1ebf2347ab70e345ff8193435bb9834126f5e33a2557d3382ae1f336bcf10335a973e33153461328181fc327dfa05326d8559325fc724323e307632385ea93233e70f321c086431e6f3fb31e4767f31df1fd531bf4deb31837dcb318250eb3148001931292e7f312906ef30f8a76830ea050630e893b330cb4cad30c1874830c0c03f30be63353096061d305d900f
  | 7, 8 => 0x3ea2494b3e9706b43e85e9dd3e8150a83e7ea2cb3e5784fc3e4b1ee13e16d9033dfc73db3df1af803deb313c3de22c653db5a0413dab0aa53d6d90453d57ec1e3d4c1ae43d45f12b3d3953f53d306db33d2edc593d0b30453cf23fa03ce114f33cc7f79a3c9cdd8f3c763adf3c58ab683c26095c3c1464d73c04213f3bff9f2c3b8dcaae3b8824803b56b80b3b2e2d9b3b0067963af7f12a3adc8da83adc471f3a6dfa2b3a15bdcf3a12801f39f1ae8439f0b0df39cae2fd39caa023398866643981a120395d73d2395bc27f393dcc743927368d390a1faa38b4c606386169bc37ed4d1737d726b9377e35a037754f5e373c43c537246ae437235dc336e90610
  | 7, 9 => 0x4598f8e7459366d1458405e845553f88454df6fc452fd3f8452b12f544c5664a448f6a414482dbe7446036eb443990f34417dafc4412fe8643ed5e4243eb0c7843c390384361a93f434e2aa44345535f432d4a3a4316f3cd42e5da0542bf322f428bfec142608009425f5adc425cbab8424d1e51422a4e42421912b441fe361341f71efa41e127b141dca50e41d1236f41ba6c904173eeaf41597799412ec8844128b8584112e01640f555e240d2088b40b38b23407c8821406ff8b6406732c9405a00c340438986403d4dc33ff426513fec9e6d3fea01423fd7371e3fcdf0de3fabc81d3f61959f3f4384b93f3f760b3f3526313ec2225c3eb2fc8a3eb17d2b
  | 7, 10 => 0x4f24f7484f2366ae4eec50ff4edfaee24e663a524e6491014e04f6154deb8f024dd2f6ac4dcfdff64d9dd3c94d5727714d00fea84ce1574a4cdfb5ec4cdeec904cbf4ce24cafc42b4c83a5fa4c30b8a94bec6c984be803844bd606374ba183034b6418664b5bdbda4b4903c74b1abb974b0b215c4afbefe14af7ca634ad8304c4ab3b23d4a9105ab4a80849f4a77870c4a0ee0714a07da0049dd75b74991c11b498c6bec496f69e7496638ed495d7fa148a6f85548a0f85a48798126485aadf048471d16483e998a480d3d3747ea749447a1cc1a4784e90547555d4e473b8c36472b46ac4715622e464014534634331746250cd245ea104045d8022045cebaee
  | 7, 11 => 0x56887ab0567f2d785626ef8c560b05465600458e55e8acb955e5f96d55e3890655a240695584b287556ef3b3555b6abc5506e36754ff3522549f4edd549851f05482070e5476faa3546d71fb5462dc165442c47554357bce5428944e5410e65d54101a5e5402e19b53fe502253e2c52953da855c53be1ef953b74a9a53874a47533f520a532dee845302960f52f635d452e70f8f52cde0da52bede4352b0354c529eb81252564fcc5246ebc55205269551bceae651ba63d9519b33e6517d032a516870d5512a4ed850d1a3e050a69b455048b8cf5040686550216f3b4fdeef984fdc9dd44fd735c54fd24aa64fd0fd9e4f9b58fd4f95f2914f475a144f315584
  | 7, 12 => 0x5c5f392f5c5f2fc45c4483305c4423e25c0ba2075c09abb45bfa40e15bf9ce315beaa7ec5be1c1aa5bd7019d5bc1c96e5bc0aead5bbb63e35b8875b95b72c7095b56835f5b4e31865b2f385c5af9d14a5ae63bb05acaf7bb5a9e3d925a659f515a4f1bf45a3f1ea55a38ce965a25d2055a0910cb59fde2ca59cc6a3c59c7dc1a59b96e77598fc8a5595d7527595a8fb5593190ac58d237705852ae155834936258309b8b58261b235821f3d6581f7268581dde9758150d435800866f57efe95c57ef206b57eebc4c57cfe6d457896fd05761663a5736d5f457365bbb571f6706571ac8f057105f8757070c4f56d92d1d56cf2e8f56b5173b56b3e7e056b38935
  | 7, 13 => 0x627367c2626a44de6236c44d6205ebd86200f11861c56d4a61c4ca0961b8fef361b207b261a56128617bcd02612176f4610e0eaf610723526105ed1760e16aca60e056b160b4ef9f60ab469e60946d5560927ba8608021b66062d4eb6039612a602730d06026668c5ff834195fe8db155fd8f5d75fd6473d5f8d5de55f80e1005f7e4f5f5f696bda5f57bf115ef28c9d5eec8e9d5ee1b02f5ec709475e7eeda35e7a70745e70166b5e6eae5b5e2af37d5e240f755e21f32a5e0501665dfd2e695dfc1d035ddd122b5dd98a345dd1ec855dab64d65d81b6995d557ca95d448e255d2a089a5d2039a05cf2a61f5cdf973d5cc82cfa5c8581a55c7829765c6f0635
  | 7, 14 => 0x6a5d6d8d69fb154c69fa57be69e6285469d17f0b69cebe9e6989a0f66983ba13695d18486931d8966929db1068f996fa68f7627768cadd7a68c9207468c8312968b92df768afb5526884795d685f18586810f87c6809bf0f67ba188f679e9220679d2e7c67886c836782860067626fc167607f7d675cdf6967429e446734e6cc66f704b166e9484066e2dce066cce62466c92d046689ded766411bde6620dbfc6615e6486606f8f36602c52a66028f3c65f834e665a3f96a65a07173659035e76570d987655ad6176522b22b64e7d4c564e4a61b6482279c647e4f74644556d463d7187c637cb390630a18df62e9a1cf62e3bf6262d1bbfe629bae856294ae0a
  | 7, 15 => 0x72fb49e772b66a12726aa55e725cb80172395a88722f97e5722e46e571f0a60171d703ac719899b971809d017145a06f713c407e711e87ac70f9077f70f0696570e818fb70abd6ca709007b3708c04e0706e7105705a60a270509656703d20ac7014b70e6ff9f4c36feafa706f7ac8ff6f0d31046ed9ebf36eaa9c526e93a4626e7d88a06e6c0d696e379d406e295eb96dee6d9f6de78ef06dc9ac696d5cf94d6d42913b6cfe579d6cf2dada6cf2899a6ce793366c8448876c6c735f6c4a3ae16c153e686c0ef7276bdbbe3f6bd81e386bd1049d6bc734426b9f19b56b9e9aea6b9178b06b7f01cc6b34f9f16b12ba756af397156ac05b686a7750716a5e80fa
  | 7, 16 => 0x7b87862a7b6994847b63c6da7b4e07a07b2246947b205a2c7b05edd87b040a537af6e92c7acfa6757aa2ea437a9af9cf7a7bde1f7a6cb7da79f31e1879cd94e079a807f879945916798b3f537967704c79478440792b006d7923b56e790c87ae7907e91678af36c178975718788830f1786cfde4786ac26e783dceec7825b27277f5cd5477ed71b477b1e1af77919002776d562d775bb92976f2570576e5e75976ba0d1d76b425d4768628ac7671f94a763c3336762185d975b65fd375ae762f7570a5497567283f751f57d8751052f074ffc07c746f70fc73fad5ba73bb31c973a2ad4573728860736600f4734e1a33732c3d9a731dec597318b350730a40b3
  | 7, 17 => 0x83420aeb83337b9383273451830a13b7829df3368297c9b18269d1828266625e82649a208255a15a82483f678246d528823ec0d78215f3268215a08081d3c32f81c1eef581a119188159c9f08141899c812d36fe81242a9e81123de180ffbae480b0623380761e0080699b788066ec8e802d20f97fefb15a7fcc1aaf7fabc36e7fa386e27f6643967f480f877f172dab7f0d5c5f7ebd748f7e738c597e36f1407e0913087ddc08ac7dbea5f77dadb6747d84755b7d7f39fa7d6c15fc7d67b3397d595e407d4e079d7d475ee27d2177ed7d0a8db37ce61e1d7caee35a7c8e66227c5a822b7c4de4f57c0f3f087c06d0a07bf5e21c7bd4fcb57ba893367b92d590
  | 7, 18 => 0x890a3ec5890870db88dc4f8288d88a2d88d0d83988bb8eed88aa60cf88856b3a8861bad6885e78c28822531b88100a5d880cee868805ca0187ef607b87bc9a8487b2204c87acb57887a8c8a6878ee184875cc5a7875bae168746381b87370800872f0a318706894b86ef07808698f625868ac88b86798d9d8666cfee8645f2558611d767860495ee86035a9985fcbcd385c8c0fd85bdddab85ab29b385894642857a9b808516b5f284f56da284f1a8d884deea4584bc4dc284b54a5f84a63bd984a1dbd08498df1c848f9194847892e484554d6184373288842f58ea842ce84784219e82841b1ca4840328a083bdb7d783b3d10983af9dc38395fa12836a57f8
  | 7, 19 => 0x9172b724916abb3b915194519148ac6d913362cd912800319113a2ba9110daea90faa97290efb96090e37b619033c7bb8ffe208c8feaa4688fcb74758f4736618f235d358f212ce38f156fc48f0e14ce8f0d1f5a8ec5d16a8ebddac68eb24bdd8e73314b8e71c3668e70a8f48e51afca8e1d882c8e1bccad8e112fb38e0f87228df3f5888deb1aab8de891008de4625f8dc931fe8d711fb68d4c72af8d44168d8d32f1478d321c798d31ab898d2b7cd68d2739828d1a424e8ce6217b8c54985a8c3351a28c2d8d838bee0bd78bbe78ee8bb145458b9bc9e58b313f378b1197d98ac96ee18a8258948a3541e589fc1541898c180c8973e9a489717e80896d434e
  | 7, 20 => 0x9a8db0ae9a757b5a9a74c3bf9a71029c9a5d01ff9a552cae9a53094c9a383f6a9a1ae87b99d39a8b99a96ef699a7df6a998ff0809980fa6c993a6305992cce7f9907b8ee98d826ea98d142879886f9ef988194bd987ee8d7985fd89898203fea981c1dba98053683979656a2977eb8ed975f9a9897457b0a97047a5c96ec295d96cabf2796c5a9eb969f2afe96908a20963ad88e9614c0ed95cf48e89592daf69575994b95738f3a956579cb955aa24e95567c7d9555e7ed9414be2693e0da4193c53f1393b4f316937bc7e493646bf092cbdb9a92c9a7e992b856d692addc8092a0c6cd928f37499254013c91eef7d391d10b0191c4b51d919a97cf91945fd9
  | 7, 21 => 0xa1d88848a1bba7cca1856e58a17419bfa16164ffa14e09a6a13bc272a1237ddaa0c97d86a0c6f477a0c698b2a0ba5741a0801229a0761805a03607f4a02cd5ed9ff4e7b19f73db939f2dd7079ef5815a9edafe179eb04ee49e9673539e7e74ea9e5a14da9e57715f9e5494c79e522e459e4b06549e1fb2219e1e2fe69e176ecb9e103f359df5cf459df4e16f9dede79d9dbfc3e49d94ea5e9d65f69e9d4c36309d1ccf2c9d1992669cf5ca789cf1bbca9cc42ee09ca0039b9c5450049c35c9529c2439539c1267809c115c8e9bdba5659bd8e9f99bc9c8119bab27c59b7e8b529b7673659b69b2ca9b1fd6049b0e5f319b02a3d69aff38ec9aa4855f9a9c48d3
  | 7, 22 => 0xaa1d5a1caa085ec7aa06d6bfa9f31830a96e0869a964a337a959d997a92d1504a92d13a9a9084913a8fc9772a8d35f4ba8b2df49a8aa1022a8984b13a85bb22fa7dcc229a73eb1aba736751fa6d67604a699e0a7a6971700a681b707a67bea5ba66ecf14a6572f44a640357ba62644baa5f962d5a5f12649a5ed39f8a5ecd2b1a5e05e28a5c3bba6a5b44f89a5b00606a58ed908a5285e4ba5131d6fa50d1fa2a4eca9a9a4dd8c6ba4d55030a4d3afe8a4cde5cda478b6a8a46ae2b5a454e127a3f43a8ba3d75291a3c6529da36da1b9a3120dc9a2fe8bf2a2d4b0bba2d128c4a241b000a2417788a23591f7a2263023a20e0a97a209c314a20951b7a1ff4b3c
  | 7, 23 => 0xb16d63a3b12b8a76b11cd10cb0b93c27b099554eb096b845b06b73f1b0632387aff6235bafc067caafbc9eafafa095e0af95b2a8af7c2f46af6debc9af4ca8e9af4220a6af29480eaef18a41aee51bb2aeb1f0d4aea20834ae996afaae706fa5ae536968ae34a141ae322b3fadfba401adf88a58add3acafadc0bf04ad97e07ead977fb2ad89a750ad87244fad5428b2ad4d9ebcad49e388acadb6c1ac9d4b7eac910fbfac65e7a8ac5bd2c7ac564c50ac523555ac2c6002ac2a84c5ac16f3faac124d99abb50135aba20c32ab8d39dcab88b128ab825a3bab392a54ab2b35feab05ec51aafffa6caafa63baaaab4b85aa9420a4aa91324faa6fcce5aa5056b2
  | 7, 24 => 0xb9344ae2b9113bbdb9012b50b8f5d885b8f1c043b8e17e1bb8d73c9cb89a4bd5b8749b60b84bc6d0b8326cf4b7fa50e7b7f16464b7c8b347b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb754e947b7500273b739b4d9b710088cb6b87180b6a0808bb67b7475b6783b91b655f301b653d341b63d3effb5c9bb84b5c10d88b5a4d64fb5a174f8b5a1662ab57b861fb56f331db56e394bb55bb435b5582c3eb54488cab51290e2b4e46663b4e29900b4b86120b45d2689b43ac06fb428baa5b4098ec8b3dd09e5b35499ecb34f9867b3370593b2df2d80b2d304d0b2b73e45b2789a5bb25f9167b23aac22b2115aa0b2050e1db1d6f7a8b1c24a7fb17be717
  | 7, 25 => 0xbfcc71d9bfb5d86fbf9f4a40bf9b2b24bf9a88d3bf96f89dbf7ad17dbf4c849dbf3a9d18bf33a383bf2e94b3bf16cc31bf127549bf0d2c90bed35d5dbeb062d7be844f39be6838b1be568689be455becbe44c167be2ad96ebe1065d6be0edd4dbda7aab1bda6d551bd816734bd7b3ee4bd67066dbd57b953bd482c64bd188341bcdc24c8bcb82618bc88570bbc62989dbc53f60abc346a2ebc2fee86bbc864ccbbc3745abbb2d512bba7e2a8bba71e6fbb70eca8bb3418a8bb0557aabace1b3bbacbd0f8babe8c3aba7e2584ba3f7f97ba307dcfba2541ddb9f8178bb9b383c1b9b17a84b99cedabb9940769b95390dcb951b987b94d929eb94cd0e8b9375b9f
  | 7, 26 => 0xc6e41e55c6db6c58c67ed741c66feddcc65ac91bc639282cc61e73d1c6127289c5fce653c5f95e5cc5f8d7a5c5bbbe75c59b4121c56630fac55a2346c537b917c53386e3c5330afec5321e52c522a6e1c51f6e61c5049210c4dc8a9bc4aab6ccc4a27a40c48290e4c47b72c3c463f80ac46159fdc4552337c4497720c42598aac42072cbc4198dc8c403ad38c3aba13ac3246cf4c31dbbbfc2a9caabc2931cfdc25b691bc25696b2c24e5a2fc21db6f2c1f6f43ec1ef4465c19d24fac18604b2c17e92afc17a63ddc1609695c13b6b54c1389ad5c1322c55c1275bc5c0f7b388c0c99b53c0ad0e6bc047c27ec041c7fec00c683dbffec577bffe1095bfee87bc
  | 7, 27 => 0xce21b05ace143b7dcde4a846cdde1a01cddc2cc9cdd1fc9ccdcaa175cd88ff95cd88a925cd886acdcd709a04cd679067cd3d5fe9cd2dcdf1cd1e72efcd0551eeccf20270ccb0237dcca371dacc9c318dcc88d239cc669e25cc493475cc478247cc3dd6abcc15e770cc057ca9cbeeca11cb82671bcb48cbdbcb214f4fcb03894ccac3a190ca572870ca3a24ecca2b00b9ca2017aec9bb3a42c98542edc9815435c952a32ec945605bc91f10f5c8ed17fec8c84686c8c44279c8b97133c899b818c89041a3c871f6cbc861f688c85e1addc83e3575c825cba5c80901c9c800b15fc7f61b65c7d6f5bac7a849aac7915981c7699c7ac72e71cbc719b769c6f4f36d
  | 7, 28 => 0xd43ee6d4d436d7fcd42cda16d40d082cd3f0c7d1d3e51f19d3dcceafd3cffe8dd3ccb29ed3beedddd39c51fed3984e2ad395ba5ad33df032d30e7a80d2c617f7d2866056d275bea4d263a3ccd2514c02d2218c4dd20e7e9bd202a09cd1d9204fd1d09864d1b12bfdd1b04c1cd174ff90d16d7dc2d168923cd144a0a0d140a754d13bee57d130158dd10a9143d0f9b3c2d0e8f49cd0e5aa67d0d23c34d0af28cfd0942b99d0916c12d06d53b1d066fb3cd0590796d045cd86d02833bad008803ecfe4943bcfb91ec9cf7d6142cf5840c0cf4d4a37cf407144cf363497cf1008b0cf007eb0cefcf6b9cec931e8ceb75b5dce860bb7ce85770ace2a00c4ce229952
  | 7, 29 => 0xdb2656a1dae8fa02dad63e3adaca731edac952a4da7cd10ada706628da4d867dda40abe1d9ec8cf9d9c529f5d9baf25ad9a827dbd9a4dce0d9a07129d969bdaed9657497d9541a87d92f797bd90c5cb6d8d29febd8c49050d8c02ba6d8b84927d8b3a6c1d899d53fd81efd99d8114532d80ace98d80a149bd7f60505d7d4e6b9d7bd41c1d7b888aed7b762f6d7a57b10d79fc674d755e02bd74b9fccd739dc77d72631afd723b091d6ecf6dfd6cee20ad6901927d66a4724d6617c80d654ba97d64c5e49d633f60ad63069a2d61d082dd6076318d6024525d600bbaed600ba5dd5fe0f03d5cb5d14d545c405d52c3a82d5221d85d4fca1f7d4c61c2dd4a41caf
  | 7, 30 => 0xe1e899f6e1d46842e1b23c2ee1843e2ce16b748fe13de105e13cfe9de0f8803fe0e5c152e0df838de0cf0ae9e0958d46e075f5ffe05786c3e02fe6a6e02ea024e0297eafe0277a65e01c9ac7dfc005fcdfa25f33df7e4a35df7434b4df358e02deea97d0dedfcd84dede61eadea88205de6f68a2de50faa1de2863bfde1e15cfde096a95ddf1c139dddf66b8ddc945a8dda7b50cdd924453dd749ccbdd6ea5dadd5f9754dd515f9add455094dd41dc4add1f7e3fdd1950dedd188955dcc2863adc9f5b07dc414afbdc2a033fdc198727dc185a64dc022e61dbef145fdbc2816ddbbe72bfdbbbd8b2dbb81640dbb49797dba99926db8828b0db6cb036db57c61a
  | 7, 31 => 0xe6c04563e6af0601e69c1567e67f3adae668c321e65905a8e6311454e619fd63e603d098e5eb0704e5d3c32de5b081b9e5abbc3ae5a12bd0e5714e56e53031e4e52a800ee500e72fe4d84ca6e4d7559fe4b3fc33e4ae3a4ae4a4eb30e49d734ee48c223be485ba91e4802607e43dce63e43165f4e411372be3f062c0e3e840e8e3d9d697e3ccad07e3c41933e3b596d1e3aa4360e392bed3e38693b2e3818e94e37b7936e36f0cb5e36cade1e36622a8e353a926e32cc6bae329c42fe31ab5a9e316bd54e3002abce2e37376e2e25028e2c2be6be2a5312be2a40986e29b2344e293de15e2690cf4e2443485e243d4c0e22be860e2279065e2269ec9e2079320
  | 7, 32 => 0xedaa811fed853575ed828e9eed7f06a7ed4a3ecaed22a832ecd489f7ecbb661cecb0f16cec48cf8fec1a5c24ec1a55b1ec0c0acfebe9a055ebcdba36ebc656c8eba62559eba35667eb936030eb8e4cddeb8a2c20eb7388ebeb6b3dcfeb50b2f4eb477ce2eb1ba777eb0bfaadead661aceac73b67eab89a10ea993233ea936afbea795861ea5ac554ea4dbb54ea450fffea2c7e8aea2a57a9ea0dd1fae9d2a346e9a35f3de991a7eee9615dc4e95de944e9000c28e8d49d57e8cc06c2e8bdf12de8b96856e83f0724e8349e53e824142ae7ff7344e7e1bd1ee7c77049e7bf7392e788a9efe7889a4fe776c717e74bdd42e74594ffe7391618e6e9c486e6cc7cd7
  | 7, 33 => 0xf494a606f48dc47df481db33f46e1d1ff4628877f417d57ff40ddffff3ec0798f3e9420df3e928d1f383f695f317bf8af3077764f2f19ae5f2ede92ef2ec0243f2c866d9f2967310f28e22a6f264f621f25f9342f234ecb7f1ee5b8bf1a6c6a7f160cdedf0eb88a8f0e6f45bf0ca90eaf0b3f493f0b3b958f09c7637f0804fb8f0759afdf05630cdf008d9a9f00646fbeffe0a6fefeb3a30efe4621aefd50b66efa026ddef9d6152ef80ee1cef7bc3b0ef728f91ef660c43ef5f6388ef03871eeefe3d26eefdf988eef17df3eee42dfdeeaa9cb3eeaa50fcee9f484bee937b89ee936416ee5ea42fee5c41c7ee587d50ee0f2c2aee0badebede010e7edb1d2a7
  | 7, 34 => 0xfb0291e7faffb3b4facdb0a8fac76612faa06856fa73d564fa6d2ca9f9d49f2af9c01992f968ac25f9573119f94cd436f94729aef9450ecff926833ff906bdb1f905cab7f900ad81f8b68fc1f8aa079bf87c35dcf86e9ce7f860be5ef8604d8ef85763bff855826cf853768ff84907b6f8458c3cf7f8ff47f7cd2e3af7c7322ff7c4f1aef7aedcd5f7ae3510f7a652a3f785e04af76bee8ef766e720f7610cd8f7481018f709ad7ef70633a4f6cd4f05f6be407ff6be1b59f6a6a6fdf6819ca5f6650233f65f197bf64e45d9f6371d7cf635287ef5ef30d3f5d72480f5c805f0f5a8419df59c2682f523895df51b9b1bf4dc82a0f4dc7dbaf4cad83af4b52652
  | 7, 35 => 0xffe836c7ff9076e3ff8ace07ff797c13ff68985bff49b02fff369054ff27f417ff0e5f39ff002d24fee102d9fed01455feb05e48feae58c2fea3f76bfea131e0fe793a36fe6c9d00fe6a0aaffe483483fe3e28e3fe2f774dfe2588abfdd7a6affdac0e7dfda24ee0fd9c6aa0fd8d0b63fd75bc15fd3d5f87fd3cf676fd3b8b21fd1521c2fcd3c5d1fccd703cfc86c718fc792c06fc6ebbb2fc6db308fc67ec09fc5978d2fc34924efc29c4fafc09642efbc6e395fbb3eaeffb9fd784fb8547f4fb7b65c8fb763187fb48fb2efb44f4a7fb449628fb1b8d44
  | 8, 0 => 0xd7d6c860ce9471e0c96cc030c6a0e1c0c5d09e50c51f0e90c3965cf0bfe0a830b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a350959750709362f25092d7b59090539cd085d45d5084ce464082f42f208132e7707db97c8072f7f9a06f8520306b831c80630f1ee05dedabf0542e9eb04f8aa7204c06354048b09aa0449746d0437229603c5ab7203b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d030207384501dbcf08012c952501203cb5011ae94c0028e6e600274461002734cd000825aa
  | 8, 1 => 0x1cb620801c4397801bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ac0a6871ab270b81a8a871e1a69146e1a0a904719d9378519cec22119adf713194af0fa191da05119056fde18f6971718d249fc182316f117d0b1b817beeb92179e9253168f19c1165c0719164f3e2815ecdf7b15c9f8f41526407d14e4c638143b447a13f1825713e03d4013d5d67113b9b2991398ef5013741cbf13525e1413172ba712afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f71088948f100ddd37100673930fd78a7a0f5b4b4d0ebf39420e0815b50dcb36fc0dc84fe20dadfa5a0d82bce4
  | 8, 2 => 0x2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c29cf964b29bd37e2299e18fb2946da27292cd5a028f77bf628e43b1e28d33cda28c93b4a28c111d3283e128927b71d742770017727335ae826e82b0126404a90263c19f42629e4ba2617efd52603f20d25c7729b25b8ea7e25b09a14258b089325050bbd24bbdf5924582c84242898c82417f12f23d66c0123d4433c23c8f7f123511c7e22cbe4a522a83ace227957f72276c645224ab559213adaef211ed87820e76f1520d53b2f20d44a15209f67772073dbac1f7a0c981f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51ebe6d631e9031351e1f0c7f1dedaf2f1de9b2d51d6cc1251d29cf891cf51ab4
  | 8, 3 => 0x36b8da2f36703f8936650291362d840b360b263135d682b235a63ddb357b37053539ee0d351f28e73517af4535099d5034fd8f9434f2412834ee810e346eef69346df1223415ef49340a2dc333fa8a6f3380ffa73320e7c3331bd8e232624d2e326090e2321af59831f62cad31e4c1ee31caa44b31a90883316461b0315793513148001930f8a76830ef0df930be633530290db42fd2b83c2f407caf2efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5ad0f42de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342d5db3a82c76797b2c75d4d22c54b4db2c07c3d52b7606152b6edaf12b6276682b61d0852b1fd4852adb030f
  | 8, 4 => 0x455186bb454ab35b451c491b44fac76444cc331244a1f912446905d64464ac9d4328eb01431145a443007ac44273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40fbaa5140bb7374404bf1993ff68f7c3fb6052e3f96d4a93f6bf1183f565a033f3c68383f22939f3ea9d6383e95daab3e8e344a3e70b6583e26646d3db6d5af3d5b38783d421e443d156d413ceb48163c9cdd8f3c82caf53c6736603c1a0eb13bef7fd43b7a38d33b772aa23b6409d33b6203c23ac240543ab903833a5d6d8d3958a0f3394fb8b4394f0793392c4c5d38e1339038b598033804dfb9379bce5137839df337599ab23758d8c136c21e23
  | 8, 5 => 0x536d36bc52f4ce4052d9dbb352d7e4e852c743405288adbf528823fa52877815526dcb4f5259d3f652564fcc5214412e520cb61851e8ca4851b693ab5169f3c250d3f88950cbe845504068654fd860234fb656414f67b15a4f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d654bd94d625a1e4d5b0f1f4d4d1ae64d1f0d0a4d0926484c976bcf4c197ce34beff0934b7de2204ad6c4c94a80849f4a46c8134a3e12424982a83a48c49ed048812873487a7262485d335648262bfc47b97a1f47aa8650479eb2bf475dbbe84747e7a84745eed14729fcca4719203d467d24f34674aa7a465f8381462e36a1460f732745c4a49d4553225e
  | 8, 6 => 0x61437d3a612176f460de9ed75ffebdc45fe8db155faa0f485f42f66a5ee1b02f5ed814615ecd2f0b5ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d2be6265d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c83f2055c5f392f5c5a729c5c09abb45c0969285bd7019d5b4e31865b104e755b03cc9f5abc8ed05ab1743c5aa50f235a659f515a4f1bf45a3189ca5a079d6d5a04d7e259e10fc7598a107858d9d41758afec955843cc14583fe4dd5709eed656f6dacc56cab36256bc14ea56821911566fec9355d71e3d55802c59555817c955432b3055229a35551bf51d54faa4b654e7127f53af9a6d
  | 8, 7 => 0x6d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6ad2bbe86aad1ab56a865dcd69b0504269a020e96992b6f76990f250698745fb6905f1de68cac957686b79bd6865a0126845dcd76810f87c67fd978d67d1ec9567c38335679d2e7c6734e6cc6718f76466a83bea66a00faf66963696668492776633c4bb66337e2b661c891c65cf86ba65ac0cb865a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1655ad617650d0185648b31c7640b0b2162e4a82462e151656256236e623d59bb61cbcfb861c4ca0961aab76f619d587e615fcb716151ec74
  | 8, 8 => 0x796de2c77947844079413ee2790c87ae78bbf1df789c2ad678684b4e7824a817781bbe88781b5a2d77b1e1af7761408c775fe21d7703944876f5200b76ce82737656ba3b7610422375ae762f75a33844757c98e975799391756a51b37546e97a7506df3b75001a6b744b2fc67433b9e77432ac4a74202eff73f2d57473d6544573c806ee739aba4d736600f472f0848b72de8bd97265fc277261ed79724be98d723112c271ed8a39716e180b712eded371246430709f29e0709007b37014b70e6ffb47d66fe334a96f96aa0c6f18262b6efb5b9c6ecbe70b6e9f6f316e99fac66e6019a66def1a866ddf9bf86ddf391b6dc9ac696db8b9526db13d6a6d904915
  | 8, 9 => 0x860986fd85e9baae85618e7785096e7584c7ef0684a4eb09848e733984554d61838f11738379858d8335bccb82d244e082bdd06b82912c538269d1828245fc6c81a96b4a81a0fddb81825f168166b81280f8674380bf2f2980a4cea980761e00805cdfa18059a2527fe33ba27fdacc907fc58d287f4e6f717eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7dbe67387cc8d37b7caee35a7c6652a27c64df8a7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a73dcc57a72d5957a4dbe1a7a4a86af7a32246e7a0189a879eed83c79eac4a479925e63
  | 8, 10 => 0x92e0a5cc92b76c1d925f47ca92586433924c0e4492271bc392251e76922391349176e311916cbbed913ca0a89117501e90f3b9b090bb5efa904481bd9016997d8feaa4688fd5b8278f7e85b78f532f108f0d1f5a8f07ff298f0439188ebfc4d98e70a8f48e51afca8dc667328d9263128d8d8c8c8d7050208d217f1f8cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378b1197d98af104c38aebb8cd8abc432d8a80765f8a59084f8a31c07589a28962891d8b73890870db887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00873e4523873abcfc873a781286df1b5f86a9c1b5869920c38679d8ee863e8dca
  | 8, 11 => 0xa0580e3aa02f27bea01ea3699fdffdca9f9d36f59f796eda9f7083209f665d639eb37de09e7fde839e6b37349e57715f9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b9bb69d5b548d9d4346a79d31aa1e9d1ccf2c9c702a6a9c5450049bdba5659b2729919af4a6149ac5a49b9abe4f199a74c3bf9a6fb1559a6434249a24df759a1ae87b99f3538199eba47299e605dd99d191d899563c299953801d98a02c33988a940b9856c76d980b978697c1956c973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d969dce7695f617029575775e9535e3b294964da3948b20549462b9ff9430861d942285489403e07a93ef512a93b4f316936e5d7d
  | 8, 12 => 0xb0ba412eb07988ffafe6373aafb0dd90afb0ccd5af29480eae42d19aae13f666adeac070ade478c5adb40031ad8f2f48ad512624acd12ef0acade3f4ac905a35ac88f15aac857047ac0707d9abd1ae2fabb93d63aba938e9aba72f48ab8d39dcab8343f3ab5143c1aaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2baa085ec7a9dcb0daa9167427a87d0737a81a4110a7b6a8d1a7b45779a787170ba7451c10a7325707a6c36e48a69ea38aa676e48fa641cd3da6132c8fa5979a20a54897d8a5131d6fa503ab16a4c972f6a4219285a3bc95ada381d7eaa2dc573ea2bcd0bba2856c09a250b03aa22ad984a1f93924a1b7ccb9a1227608a0cdf1f5a0996627
  | 8, 13 => 0xbda79e73bda4d002bd29a123bceb6dddbcb08eaabca76cc7bc61b383bc493651bc1bf5eebbec2fc5bb73ec4ebb4b2d4bbb314856baf6b536bad4500ebac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071b9b6b765b9a9397fb94a71c2b9344ae2b917cd8fb91526ddb8a6039ab89cf869b873dd03b7f3667ab777c4cfb7304f88b6e81122b6d8d75bb6b9fdb8b6b87180b6ad522db68da774b655f301b5f3d32ab55cf615b54ee1f2b4e46663b4ca53c9b3a73663b398956eb38bd90ab38388a0b36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b2aee19fb288bb04b2716118b270e6dfb1c7f7b8b1b9b89cb1969067b1835a13b12b8a76
  | 8, 14 => 0xcf1e1ca8cee4c0d7ce88a557ce21b05acdfdc547cd8669b3cd75390ecd6a2309cd3d5fe9cd1adb1fccaea0ebcca371dacc498e70cba16045cb9ed109cb56f0a8cb0bf4d2cb078035caea6e3dcaada87dcaa8a944ca6f605dca247a61c9eba3e0c95ae30ec93813c2c88e04d1c887f139c8056c20c78ef939c74fc98cc749d4ecc712a95cc6ff1725c6d9260ec665ab70c5d12534c5abd254c57e8c6bc57678aac56e85b2c550af1cc541960cc520b378c4fea445c4c3a943c3c94e1ec397ce49c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377bf043721bea0b357be9151c1be3cff8dbdadf2e6
  | 8, 15 => 0xdd924453dd836026dd2676c2dcdb46dbdcae7700dc400327dba8f6f6db9cc1d4db22e5a3db1011a3da67937eda3bba91d9997548d980a4dad962ace9d92f797bd909a4cbd902d596d8bf007fd8a058a1d76b586dd7575791d744e4e4d7202886d702bf77d6901927d64c5e49d6069045d5a17579d5785759d56e1b5dd56a2110d54d50f2d513864bd4f48d21d4a765cad4a1fb70d4950c5cd46d5c29d4555e61d4289873d4029aa7d3e96be5d3dcceafd3c2bc15d395ba5ad3770f2dd3261dd9d303e22ad2ef3c3dd2e7ae7fd220727dd2093797d1d1994cd1866965d170931fd134612bd0a58c92d0a04b2cd08ef8b3cfe6e6c3cf7e006acf5840c0cf3c511c
  | 8, 16 => 0xee43f5cfed87fde6ed529dd5ed4cb68ced235708ec628b55ec49cb77ec02065ceb9a0147eb6e52dfea5ac554ea35130de9ece1f0e9c11186e9b0e5b2e9ac4e8ae98d012ee955a311e90c618ae8a34a82e7b46f4be7a23e5ee7919837e7484ecae6c9add1e6b6c017e646e807e642a797e60659a2e6004226e5b3348ae548998ee5443967e5439b84e4fa4eb6e4ee52bee48b24f7e4491768e3e7eb29e3db6be9e39c45fae3693597e2699555e2079320e1b418c1e11b01c6e0ad28e6e02ff8c6e0197569dffc3c88dff6d8e6dfdc66f4dfdbee33df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de2863bfde2301cdddcd7784dd999779
  | 8, 17 => 0xfc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa3b72c5fa15893bf9305a69f891dd94f855826cf8213c27f7e6f7f4f7cd2e3af7c4f1aef7984b9cf783d16bf7705476f7022c30f6ba45b7f65a6128f65271f2f5fca222f5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4a87c20f43ab31cf412b20ef3e99500f39a63bcf2d80fa1f2becd6af29d48ebf28e22a6f2301733f1c13b9ff1b3c92ff19e7e90f1714c2bf16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09d6ea6f09436cef07ed1b1f062e301f02010b5effe5403efced22eef8f5aa1ef56e089ef463ff4eef0d408eec995ddee9ef714ee936416
  | 8, 18 => 0xffdd1f43ffa59132ff6babe3ff42f187ff27f417ff26a433ff1600c5ff11ddb5fea82cddfe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd7c02acfd22c8dffcfd74c7fc566e63fc481500
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd8e70a8f485e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeeeeee00000000eeeeeeee00000000ffffccccffffcccc0000000000000000ffffffff00000000ffffffff00000000faaa0000faaa0000faaa0000faaa0000f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccffffff00ffffff000000000000000000
  | 0, 1 => 0xff00cc00ff00cc00ff000000ff000000eeee0000eeee0000aaaa0000aaaa0000ffffcccc00000000ffffcccc00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0eeee0000eeee0000eeee0000eeee0000ffffffffffffffff0000000000000000ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xff33ff00ff33ff00ff33ff00ff33ffffff0000ffff0000ffff0000ffff0000ffffffff00000000f0f0f0f000000000eeeecccceeeecccceeeecccceeeeccccf0f0f0f0f0f0f0f00000000000000000eeee0000aaaa0000eeee0000aaaa00000000000000000000ffffffffffffffffff00cc00ff00cc00ff00cc00ff00cc00
  | 0, 3 => 0xeeeeccccffffcccc0000000000000000ffffff0000000000ffffff00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff000c000f000c000f000c000f000c000ff000000ff000000ff000000ff000000eeeecc00eeeecc00eeeecc00eeeecc00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffcc00ffffcc000000000000000000
  | 0, 4 => 0xffff0000ffff00000000000000000000ff00ff00ff00ff00ff00ff00000000001111ffff1111ffff1111ffff1111fffff0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000eeeeeeee00000000000000000000000000000000ffffffff00000000ffffffff
  | 0, 5 => 0xfeeefeeefeeefeee0000000000000000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000feeefeee00000000feeefeee00000000cc00cc00cc00cc00cc00cc00cc00cc00ffff0000ffff0000ffff000000000000eeeecccceeeecccc0000000000000000ffffcc00ffffcc00ffffcc00ffffcc00
  | 0, 6 => 0xfeeeccccfeeecccc0000000000000000feee0000feee0000feee0000feee0000fc00cc00fc00cc00fc00cc00fc00cc00eeee0000cccc0000eeee0000cccc0000cccccc00cccccc00cccccc00cccccc00ffee0000ffee0000ffee0000ffee0000ee00cc00ee00cc00ee00cc00ee00cc00ffffffff000000000000000000000000
  | 0, 7 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeee0000eeee0000cccc0000cccc0000eeee000000000000eeee000000000000ff00ff00ff00ff00ff000000ff000000eeeecccceeeeccccccccccccccccccccff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ffff0000ffff0000ff000000ff000000
  | 0, 8 => 0xcccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f00000f0f0000055555555555555555555555555555555cc33cc33cc33cc33cc33cc33cc33cc33faaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeeeecccceeeeccccaaaa0000aaaa0000eeeecccceeeecccceecccccceecccccc
  | 0, 9 => 0xffffffffffff0000ffffffffffff00000fff0fff0fff0fff0fff0fff0fff0fffffffccccffffccccffffccccffffcccc0000ffff0000ffff0000ffff0000ffffffff0000ffff0000f0000000f0000000aaaaaaaa00000000aaaaaaaa00000000ffff0000f0f00000ffff0000f0f00000ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 0, 10 => 0xffffffffffffffffffffffff00ff00ff00ff00fffffffffffffffffffefe0000fefe0000fefe0000fefe0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ff00ff00ff00ff00f000f000f000f000ffffff00ffffff00ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0000000000000aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 11 => 0xffff0000ff000000ff000000ff000000ffffff0000000000ffff000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa000ff00ff00ff00ff00ff00ff00ff00ff0ff00ff00f000f000ff00ff0000000000cccc0000cccc0000cccc0000cccc0000ee00ee00ee00ee00ee00ee00ee00ee00eeeeeeeeeeeeeeee0000000000000000
  | 0, 12 => 0xff00ff00ff00ff00ff00ff00ff00ffffff0000ff000000ffff0000ff000000eeeecccceecccccceeeecccceecccccccccccccccccccccc0000000000000000ff00ff0000ff00ffff00ff0000ff00ffaaaaaa00aaaaaa000000000000000000aaaaaaaa00000000000000000000000033333333333333333333333333333333
  | 0, 13 => 0xffeeffcc00000000ffeeffcc00000000f0e0f0c0f0e0f0c0f0e0f0c0f0e0f0c0eeeee0e0eeeee0e0eeeee0e0eeeee0e0ffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f00000000000000000fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 14 => 0xfaaafaaafaaafaaa0000000000000000eeeecccceeeeccccaaaa8888aaaa8888eeaacc00eeaacc00eeaacc00eeaacc00f000f000f000f000f000f0000000000000000000ffffffff0f0f0f0fffffffffcccccc00cc00cc00cccccc00cc00cc00eeeecccccccccccceeeeccccccccccccf0f0c0c0f0f0c0c0f0f00000f0f00000
  | 0, 15 => 0xffffffffffffffffccccccccccccccccaaaa8888aaaa8888aaaa8888aaaa8888eeeeeeeeeeeeeeeecccccccccccccccc00003333000033330000333300003333ffffccccffffccccffff0000ffff0000ff00ff00f000f000ff00ff00f000f000ffffff00ff00ff000000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 1, 0 => 0xffffccccccccccccffffccccccccccccffff0000ffff00000000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00aaaaaaaaaaaaaaaa0000000000000000cccccc00cccccc00cccc0000cccc0000eeeeeeeecccccccceeeeeeeeccccccccaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffffffffff00ff00ff00ff00
  | 1, 1 => 0xcccccccccccccccccc00cc00cc00cc00f0f0f0f0f0f0f0f0f000f000f000f000cccccccccc00cc00cccccccccc00cc00f000f000f000f000f0000000f0000000ff00ff00ff000000ff00ff00ff000000f0f0f000f0f0f000f0f0f000f0f0f0000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0aaaaaaaaaa00aa000000000000000000
  | 1, 2 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffff00ffffff00ffffff00ffffff00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeecccceeeecccceaeac0c0eaeac0c0f000ff00f000f000f000ff00f000f000fffffffff0f0f0f0fffffffff0f0f0f0ffffffffeeeeccccffffffffeeeecccceeeecccc00000000eeeecccc00000000
  | 1, 3 => 0xff00ff00ff00ff00f0000000f0000000ffffffffffffffffeeeecccceeeecccc1111333311113333111133331111333311113333111133330000000000000000f0f0f0f0f000f000f0f0f0f0f000f000ffffffffccccccccffffffffcccccccceeeecccce0e0c0c0eeeecccce0e0c0c000ff00ff00ff00ffff00ff00ff00ff00
  | 1, 4 => 0xf00ff00ff00ff00ff00ff00ff00ff00fcccccc00cccccc00cc00cc00cc00cc00eeeecccceeeeccccffffccccffffccccffccccccffccccccffccccccffcccccceeeecccceeeeccccffffffffffffffff11111111111111111111111111111111f0fff0fff0fff0fff0fff0fff0fff0fff0f0000000000000f0f0000000000000
  | 1, 5 => 0xccccccccccccccccffffffffffffffffeeeeeeee00000000ffffffff00000000fffffffff000f0000000000000000000eeeecccceaeac0c0eeeecccceaeac0c0fffffff0fffffff00000000000000000ff00ff00ff00ff00ff00000000000000f0f0f0f0f0f0f0f0f000f0000000000000000000ffffffffffffffff00000000
  | 1, 6 => 0xaaaaaaaa00000000a0a0a0a000000000feeeccccfeeeccccfeeeccccfeeecccc0000ffff0000ffff00ffffff00ffffffeeeeccccececcccceeeeccccececcccceeeeeeeeffffffff0000000000000000ffffffffff00ff00ffffffffff00ff00ffffffffffffffffffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 7 => 0xfefefcfcfefefcfc0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa0000ffffffff00000000ffffffff0000ccccccccc0c0c0c00000000000000000000000000f0f0f0fffffffffffffffffeeeeee00eeeeee00eeeeee00eeeeee00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0000000ffffffffff000000ffffffffff
  | 1, 8 => 0xcccccccccc00cc000000000000000000eeeeccccffffcccceeeeccccffffccccffffffff00000000ff00000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00f000f000f000f000f000f000f000f00000000ff000000ffffffffffffffffffffeeffccffeeffccffeeffccffeeffccf0f0f0f0f000f000f0f0f0f000000000
  | 1, 9 => 0xffffcc0000000000ffffcc0000000000f000f00000000000f000f00000000000ffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc0000ffffffff00000000f0f0000000000000ff00ff00ff00ff00f000f0000000000000000000ffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333
  | 1, 10 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff333333ff333333ff333333ff333333ffeeeecceeeeeecceeeeeecceeeeeecceeeeeecccceeeeccccee00cc00ee00cc00fffffffffffffffff0f0f0f0f0f0f0f0cccccc00cccccc000000000000000000
  | 1, 11 => 0xeeeecccceeeecccceeeecccc00000000fefefcfcfefefcfcfefefcfcfefefcfce0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c00f0f0f0f0f0f0f0ffffffffffffffffffcfcccccfcfcccccfcfcccccfcfcccccffffff00ffff0000ffffff00ffff0000feeefeeefeeefeeefeeefeeefeeefeeeffff0000f0000000ffff0000f0000000
  | 1, 12 => 0xffffffffffffffffffff0000ffff0000eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaacccccccc00000000cccccccc000000000000000000ff00ffffffffffffffffff00ffffff00ffffff00ffffff00ffffffeeeecccceeeecccce0e0c0c0e0e0c0c000ff00ff00ff00ff00ff00ffffffffffffffccccffffcccccccccccccccccccc
  | 1, 13 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0eeeecccceeeecccceeeeccccaaaa0000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffffffff0000000000ff00ff0000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffff0000ffff0000ff000000000000000000333300003333ffffffffffffffff
  | 1, 14 => 0xaaaaaaaaffffffff0000000000000000fefefcfc00000000fefefcfc00000000ffffffff00000000f000f00000000000f000f000f000f0000000000000000000aaaa0000aaaa0000aa000000aa000000ff00ff00ff00ff0000ff00ff00ff00ffeeeecccceeaacc00eeeecccceeaacc00eeeecccceeeecccceeaacc00eeaacc00
  | 1, 15 => 0xfe00fc00fe00fc00fe00fc00fe00fc00eeeeccccee00cc00eeeeccccee00cc00cccccccc33333333cccccccc33333333aaaa0000aaaa00000000000000000000ff00ee00ff00ee00ff00ee00ff00ee00ffcc0000ffcc0000ffcc0000ffcc00000f0f0f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 2, 0 => 0xccccccc0ccccccc0ccccccc0ccccccc0eeeecccceeeecccceeeeccccccccccccf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa00000000aa00aa0000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffff0000000000000000000000ffff0000ffff0000ffff0000ffff00
  | 2, 1 => 0x1111333311113333ffffffffffffffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffcccc00000000ffff000000000000ffeeffccffeeffcc0000000000000000ffffffff0000000000000000ffffffffaaaaaaaaa0a0a0a00000000000000000eeeecccceeeeccccececccccececcccc
  | 2, 2 => 0xf0f0f0fffffffff0f0f0f0ffffffffffffffff000000000fffffff0000000003333333333333333000000000000000000ff00ff00ff00ff00ffffff00ffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000ff00ffff00ff0000ff00ffff00ff00eeeecccceeeecccceeeeeeeeeeeeeeeeff0000ffff0000ffff0000ffff0000ff
  | 2, 3 => 0xff000000ff000000ff000000ff00003333333333333333ffffffffffffffffaaaaffff00000000aaaaffff00000000aaaaaa0000000000aaaaaa000000000011113333111133335555ffff5555ffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff0000eeeecccceeeecccceeee0000eeee0000
  | 2, 4 => 0xffffffaaffffffaa0000000000000000fffffffff000f000fffffffff000f000aaaa0000aaaa0000ffff0000ffff0000ffffeeeeffffeeee000000000000000022222222222222222222222222222222ffffff00ffffff00ff00ff00ff00ff00f0c0f0c0f000f000f0c0f0c0f000f000ffff00ffffff00ffffff00ffffff00ff
  | 2, 5 => 0xeeeeeeeeaaaaaaaa0000000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0faaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000ffffcccccccccccccccc8888888888888888aaaaaaaaaaaaaaaaa000a000a000a00033333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffff
  | 2, 6 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaafcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffff0000ffff0000cccc0000cccc0000aaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeeccccccccaaaaaaaa00000000ffffeeeeffffeeeeffffeeeeffffeeeeffffff00ff00ff00ffffff00ff00ff00
  | 2, 7 => 0x11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffffff0000f0f0ffffffff0000f0f0aaaaffffaaaaffff0000ffff0000ffffff00ff00ff00ff00cc00cc00cc00cc000000cccc0000cccc0000cccc0000ccccaaaaaaaaaaaa0000aaaaaaaaaaaa0000ccccccccccccccccffffffffcccccccc
  | 2, 8 => 0xaaaaaaaaaaaaaaaa8888888888888888faaafaaaaaaaaaaafaaafaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0000ff000000ff000000ff000000ff00aaaaaaaaa000a000aaaaaaaaa000a000ffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffcccc000000ff000000ff000000ff000000ff
  | 2, 9 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0eeaaeeaaeeaaeeaa0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaaf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
  | 2, 10 => 0xaaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffccffcc00000000ffccffcc00000000fff0fff000000000fff0fff00000000000f000f000f000f000f000f000f000f0faaaf000faaaf000faaaf000faaaf000f0f0f000f000f000f0f0f000f000f000
  | 2, 11 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffaaffaaffaaffaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ffffffffffffffff0000ffff0000fffffefefefe00000000fefefefe00000000ccccffffccccffffccccffffccccffff
  | 2, 12 => 0xffff0000ffff00ffffff0000ffff00ffffccffccffccffccffccffccffccffcceeeeeeeeeeeeeeeeee00ee00ee00ee00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffffffffffff0f0000000000000000022222222222222220000000000000000ff00ff00aa00aa00ff00ff00aa00aa00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 2, 13 => 0xff00ff00ff00ff00ff00cc00ff00cc00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff000000000000ffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0
  | 2, 14 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0aaaa888800000000aaaa888800000000faaafaaa00000000faaafaaa00000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffff0f00000f0f00000
  | 2, 15 => 0x55554444555544445555444455554444aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaff00ff00ffffffffff00ff00fffffffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 3, 0 => 0x555500000000000055550000000000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f55550000555500005555000055550000eeeeeeeecccccccc0000000000000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000ffff0000ff000000ffff0000ff00fcfcfcfc00000000fcfcfcfc00000000f000f0f0f000f0f0f000f0f0f000f0f0
  | 3, 1 => 0xf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff00000000aaaaa000aaaaa000aaaaa000aaaaa0000f0f0f0f0f0f0f0f0f0f00000f0f0000ffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000055555555000000005555555500000000
  | 3, 2 => 0x33333333333333333030303030303030330033003300330033003300330033000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f55555555505050505555555550505050fcccccccfcccccccfcccccccfcccccccaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00cc
  | 3, 3 => 0xfaaafaaafaaafaaaf000f000f000f000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaaa8888aaaa8888000000000000000011111111111111115555555555555555ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000aaaa0000a0a00000aaaa0000a0a00000
  | 3, 4 => 0xeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c011551155115511551155115511551155555555555555555555005500550055005555000055550000000000000000000055555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaaaaaaffffffffffffaaaaffffffffffff00000000ffffffff0000ffffffffffff
  | 3, 5 => 0x3030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccffffffeeffeeffeeffee0000000000000000ccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa0000aaaa0000aaaaffffffffeeeeeeeeffffffffeeeeeeeefffff0f0fffff0f0ffff0000ffff0000
  | 3, 6 => 0xff0fff00ff0fff00ff0fff00ff0fff00eeeeeeee00000000aaaaaaaa00000000ff00ff00cc00cc00ff00ff00cc00cc00faeafaeafaeafaeafaeafaeafaeafaeaeeeeeeeeeeeeeeeefffffffffffffffff0f0c000f0f0c000f0f0c000f0f0c000fffffcfc00000000fffffcfc000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 3, 7 => 0xffff0000ffff0f0fffff0000ffff0f0ffefefefefefefefe0000000000000000aaaaffffaaaaffff000000000000000000ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000eeeeeeeeeeee0000eeeeeeeeeeee0000ffffeeee00000000ffffeeee00000000
  | 3, 8 => 0xaaaaaaaa00000000ffffffffffffffffeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffffaaaaffffaaaa0000000000000000eeee0000eeee00000000000000000000
  | 3, 9 => 0xffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000fffffff0fffffff0fffffff0fffffff055555555000000000000000000000000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affccff00ffccff00ffccff00ffccff00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 3, 10 => 0xffff0000ffff0000fcfc0000fcfc0000ffccffccffccffcc0000000000000000eeeeaaaacccc0000eeeeaaaacccc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccffffffffffffaaffaa0000000000000000
  | 3, 11 => 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aaccccccccc000c000ccccccccc000c000fffffffff0f00000fffffffff0f000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaaffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaa0000aaaa0000aaaa000000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 3, 12 => 0xcccccccc0000cccccccccccc0000cccc3333330033333300333333003333330000000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc0055555555555555550000000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 3, 13 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaafffffffffffffffff000f000f000f000aaaaaaaaaaaaaaaaffffaaaaffffaaaaeeeeeeeeeeeeeeeeeeee0000eeee0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffffffffffffffaaaaafafaaaaafafaaaaafafaaaaafaf
  | 3, 14 => 0xfafafafafafafafafafafafafafafafaaaaa8888aaaa8888aaaa0000aaaa0000eeeeeeeeee00ee00eeeeeeeeee00ee0000000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00eeaaeeaa00000000eeaaeeaa00000000ffeeffee00000000ffeeffee00000000ffff0000ffff0000f0f0000000000000
  | 3, 15 => 0x55555555555555554444444444444444ffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaafffff000fffff000fffff000fffff000ffffccccffff0000ffffccccffff0000eeaa0000eeaa0000eeaa0000eeaa0000
  | 4, 0 => 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffffaaaa0000aa000000aaaa0000aa000000fa00fa00fa00fa00fa00fa00fa00fa000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000aaaa0000aaaa0000ffffffffffffffff
  | 4, 1 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 4, 2 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00111111111111111100000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 4, 3 => 0x333333333333333333330000333300000000000000000000ffffccccffffccccffffffff00000000ffffaaaa00000000555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0ffff0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0ff0f0f000f0f0f000f0f00000f0f00000
  | 4, 4 => 0xffff0000f0f00000f0f00000f0f0000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffaaaa0000ffffffffaaaa0000ffffffff0000ffff0000f0f00000ffff0000f0f011111111555555551111111155555555ffffffffffffffff0000000000ff00ff
  | 4, 5 => 0xffff0000ffff0000ffff0f0f00000000ffff0f0f00000000ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000fc00fc00fc00fc00f000f000f000f000
  | 4, 6 => 0xff00ff00000000000000000000000000eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaf0fff0f0f0fff0f0f0fff0f0f0fff0f0eeeeaaaaeeeeaaaa0000000000000000ffffffccffffffcc0000000000000000ccffccffccffccffccffccffccffccffaaaaaaaa00aa00aaaaaaaaaa00aa00aaffff0000ffff0000ffffffffffffffff
  | 4, 7 => 0xeeeeeeeeeeeeeeeeeeeeeeee00000000f0f00000f0f0f0f0f0f00000f0f0f0f0ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffffff0000ff000000ffff000000000000f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffff0000ffff0000
  | 4, 8 => 0xffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0ffafafafafafafafa0000000000000000eeaaeeaacc00cc00eeaaeeaacc00cc00ff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00
  | 4, 9 => 0xeeeeaaaa00000000eeeeaaaa00000000f000f000f000f000f0f0f0f0f0f0f0f0ffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00aaaaffff0000ffffaaaaffff0000fffff000ff00f000ff00f000ff00f000ff00ffff0000ffff0000ffff0000ffffffff
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f0fffff0f0fffff33333333330033003333333333003300fefefefefefefefefefefefefefefefefffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000eaeac0c0eaeac0c0eaeac0c0eaeac0c00f0f0f0f0f0f0f0f0fff0fff0fff0fff00003333ffffffff00003333ffffffff
  | 4, 11 => 0xffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff0011111111111111113333333333333333aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 4, 12 => 0xffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafaaaaa0000ffff0000aaaa0000ffff00000f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f0
  | 4, 13 => 0xffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0eeeeffffeeeeffffeeeeffffeeeeffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0cccccccccfcfcfcfcccccccccfcfcfcfc000c000c000c000c000c000c000c000
  | 4, 14 => 0xff00ff00ff00ff0000000000000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee00000000ffffff0000000000ffffff0055555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa00ff00ff0000000000ff00ff00000000ffffffffffffffff00000000ffffffff
  | 4, 15 => 0xcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffeeeeeeee00000000cccccccc00000000ff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfeeeeccccaaaa0000eeeeccccaaaa000011110000111100001111000011110000ffffffffffffffff00ff00ff00ff00ff
  | 5, 0 => 0xf0c0f0c0f0c0f0c0f000f000f000f000eaeaeaeaeaeaeaea0000000000000000cccccccccccccccc00cc00cc00cc00ccffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00f0000000f0000000f0000000f0000000ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffff
  | 5, 1 => 0xff00ff00ff00ff00ff00ff00fffffffff0c0f000f0c0f000f0c0f000f0c0f000ffffffff00000000fafafafa00000000ffff0000ffffccccffff0000ffffccccffffffff00000000ffaaffaa000000001111111111111111ffffffffffffffffeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeffffffffeeeeeeeeffffffff
  | 5, 2 => 0xff00ff33ff00ff33ff00ff33ff00ff3305550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbeaeaeaea00000000eaeaeaea00000000ffffffaa00000000ffffffaa00000000f0f0f0f0f000f000f000f000f000f000000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 3 => 0xccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000aaaa000000000000aaaa000000000000aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 5, 4 => 0xff00ff00ff00ff00ff0fff0fff0fff0f5555555555555555555555550000000011111111000000001111111100000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000fffffffff000f000ffffffff00000000ff00ff00f000f000f000f000f000f000aaaa0000aaaaaaaaaaaa0000aaaaaaaa
  | 5, 5 => 0xffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ff0fff0fff0fff0fff0fff0fff0fff0fffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff15151515151515151515151515151515
  | 5, 6 => 0xaaaaaaaa88888888aaaaaaaa000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccccccc000c000c000c000aaaaffffaaaaffffffffffffffffffffffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000eeaaeeaaeeaaeeaacc00cc00cc00cc00
  | 5, 7 => 0x333333333333333333333333000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ddddddddccccccccddddddddccccccccffffffffff000000ffffffffff000000ffffffffffffff000000000000000000
  | 5, 8 => 0xf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 5, 9 => 0x1111111133333333111111113333333300ff00cc00ff00cc00ff00cc00ff00ccf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcffffffff00003333ffffffff000033330f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000cccccccccccccccc
  | 5, 10 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00eaea0000eaea0000eaea0000eaea00000f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 5, 11 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f0f0000000f0000000ff00ff00fa00fa00ff00ff00fa00fa000000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff
  | 5, 12 => 0xaaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff11111111ffffffff11111111ffffffffffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000ffff0000ffff0000fafa0000fafa0000ddddddddddddddddcccccccccccccccc0000000000000000ffffffffff00ff00
  | 5, 13 => 0xcccccccccccccccc0c0c0c0c0c0c0c0cff03ff03ff03ff03ff03ff03ff03ff03ffffffffffffffff000033330000333303ff03ff03ff03ff03ff03ff03ff03ffffff0000f0f00000ffff000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000
  | 5, 14 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaafc00fc00f000f000fc00fc00f000f000feaafeaafeaafeaafeaafeaafeaafeaaf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0aaaa0000aaaa0000a0a00000a0a00000ddddccccddddccccddddccccddddcccceeeeaaaaeeeeaaaacccc0000cccc0000ff00ff00ff0fff0fff00ff00ff0fff0f
  | 5, 15 => 0xffeeffeeffeeffeeffeeffeeffeeffee55555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000003333333330303030333333333030303000000000ff00ff0000000000ff00ff00
  | 6, 0 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 6, 1 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc00000000000000000000ffff0000ffff0000000000000000
  | 6, 2 => 0xffccffccff00ff00ffccffccff00ff000000000055555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000afafafafafafafafafafafafafafafaffffcfffcfffcfffcfffcfffcfffcfffc
  | 6, 3 => 0xffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffc0c0c0c0c0c0c0c033333333000000003333333300000000ffffffffccccccccccccccccccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 6, 4 => 0xfffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaa0000ffaa0000ffaa0000ffaa0000
  | 6, 5 => 0xff00f000ff00f000ff00f000ff00f000ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00000000000000ff00000000000000ffccffccffccffccff00ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 6, 6 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 6, 7 => 0xffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000f0f0f0f0f0f00000f0f0f0f0f0f00000fafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 6, 8 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055fafa0000fafa0000fafa0000fafa0000
  | 6, 9 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffcccccccccccccccccc00005555000055550000555500005555fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000fff00000fff00000fff00000fff00000
  | 6, 10 => 0xf0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa000030303030303030303030303030303030ffff0000000000000000000000000000fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc00fcfcfcfcfcfcfcfccccccccccccccccc
  | 6, 11 => 0xffffffff00000000aaaaaaaa00000000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | 6, 12 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f000000000000000000000ffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffaffffffffcccccccc0000000000000000ffccffccccccccccffccffcccccccccc
  | 6, 13 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x580801c2007d41e00c020040a50101002c1d02940403c0702c0a501016008140014040401c02c0a50101b01c1a029404058020641850100702c17029416020150501350101001c120294110101001c0b50100f01c0e02940d0200c02c0a50240801c0601540400c02004005
  | 5, 0, 1 => 0x1016020220a5404058020ac2f50582e01c140b54040400702c0a50582c0082b0294040a80801c295010280080b0294040580801c1f5010160081a02941e058020500a50100f01c1909d41001c0b0800a50582601c01085404040070940a5058080901408d41602022004215
  | 5, 0, 2 => 0x10100080b0294040200c02c0550583a01c140e540406c07064185010100300b0294040e0070502d501016020070dd4040d8020ac0a50101001c0b0154160980705030501016098070a54040d40702c0a50101001c3402940400c020cc0a50103201c3102941602022050305
  | 5, 0, 3 => 0x103801c400b5409040070180a50340801c0b01540403c070fc2750341001c0b029404040070f80a50101001c3d029404058080083750103c01c1409d404058020b42950101b01c140014040f0070ec275
  | 6, 0, 0 => 0x4008011084c0018000100712c011082d6000040583c01c1402980007816008011280a60004902024120420298000a80801c47108306000040f0460044209d8000582e01c011142d60000405807110420298000101610c020cc0a6000040f0070044209d80001016008331080a60001609802004420c18000a82601c011083060001602007104200298000101602007064056
  | 6, 0, 1 => 0x11078160080110980001038008011082d600016054530044204d80001016020141380a60000402055150010298000101601c530500a600049020240044208d800010160d4070640a600004148020044209d800058081440110830600016020240045008d80013c09020070500a6000160200705020029800010160642b1380a6000041340801c0b0298000580808801114306
  | 6, 0, 2 => 0x16178020044202980001008008141300a60001609807004450c180005808088471083060000406c070045d00180001016004421700a6000160e802004420e58000585b01c011083060000d04007168420298000103201c590040a600004058020ac0a1618000582608801108306000040581001c19015800010020642b1300a6000570580808801109800158040e007004426
  | 6, 0, 3 => 0x16020241204208d8000104d0200702c05600004058020cc5d029800010160400c0640a6000041980801c65029800058080b8070500a60000405802108001918000580808842180306000041341001c0b0298000586301c011080a600004058020040018980005808088010c06160000d02007168420158000104d020070d00a6000160b807108600b58000105f01c011082d6
  | 6, 0, 4 => 0x160980700430185800010080400702c0a60000406c0200442001800010160206e0500a6000040206a1b4010298000582601c471083060000d0200c168420298000101603c070fc0a6000040e007004450b5800010081b06b108136000040580803019015800010081a8421a4646000040206801c140298000102a020070045860001608801108670c180015c1609807004426
  | 6, 0, 5 => 0x40580801c0a0a5800058080880112830600004058021d401029800058081d00110830600016020011087304d80001016008721080a60000405810008190298000582e01c011282d600004134080300b0298000582601c421803060004f0240801c71029800010081c04209c646000161bc0801c140298000583a01c0111439600016020240640108d8000580200442080006
  | 6, 0, 6 => 0x16008190ac200298000101001c5a1f80a6000040581001c7d0298000101602022004586000040200702c7c0298000107b020070fc276000040f0020044209d80007816008011400a6000491e824004420298000101600801108796000040f0070047809d80001016020071dc64600004058080081901580001016020071d80a60000406c070cc5002980001032020070500a6
  | 6, 0, 7 => 0x406c070044206180001016020070b429600016020150041321180001066020070500a6000040580220c4202980001016020071040a600016020020502002980003416020072080a6000040e007108600b58000104d0200202c0a60001602022004810c180001016200070502d6000040580801c7f0a580001016020071f4056000040084b004420b58000202400442130236
  | 6, 0, 8 => 0x41ec0801c0e0298000248b008011080a6000040582601c011618000101b2280110800600004058140746702980005808004422240a6000160e80700439221800020151b001108136000160e807108600e58000582601c01128306000870580801c060298000100801c6c0500a6000040200700442219800010080e0070500a60000406c070044500180001016214070500a6
  | 6, 0, 9 => 0x161e8240044208d800058080904208c646000040e0070044a0b580001016020070ec0560001609807004810c1800010160208e0500a6000040f0070044509d8001983a01c8d1080a60001e06c070cc42029800058080b0070040a600004058020cc4502980001016020070142960000401c1419c4c02980001016020460500a6000040f08c0044209d8000580805401108136
  | 6, 0, 10 => 0x40580801c9902980001016260070044260001602097004420298000109606c070500a60000406c071086000180001016040072540a6000160e8070044a0e580001016040070180a60001e058020640102980001016020072500a600004058930044202980024816020240500a600004040071685002980024416020072400a6000040580801c010bd8000582e01c8f1082d6
  | 6, 0, 11 => 0x16020a00044208d8000104d020070f40a60000401c9f0044209d8000101600801000846000040580801c9e0a5800010160200705005600004058080089d0298000582e01c011402d600011010160201407580001016020070289c6000040580801c950158000101602007018056000660e89b0044202980001016040070500a60001e058011084e02980026816020072400a6
  | 6, 0, 12 => 0x4058080087719180028c040580801c0a60000d0580801c190158000101001c0b1080a600004058080080a0a58000101601c1919c05600004058020aca202980004404020070504c6000041340801c3e02980001016008820ac0a60001e008011084c0298000103c01c421802760000d0581001c1902980005808088011403060000405808284140298000101600833108006
  | 6, 0, 13 => 0x1601c1419c200298000104d01c0b19c0a60000405802004422ad800058080546b108136000040580803014029800010aa01c0110827600016020a9004420c18000101b01c011280060000405843008010018002a0160200700442600004058a700442029800010080d8070040a600004058020044200180001016008a61080a600011010a50580801d800010a40200702c0a6
  | 6, 0, 14 => 0x1602007004202cd8002c8160e8070500a6000040f0070044a09d8002b816020070040a600004058020642b02980001016008331280a6000b10580801c01085800010b00206a0500a60000d05808030190298000103801c8f1082d6000af044ae0580801d8000583a01c01108ad60001609807004500c180001016020021040a60004d0340801c0b02980001016020072b00a6
  | 6, 0, 15 => 0x40e007004500b580004404058020cc4260000405802064b902980005802004422e00a6000160b807064010b5800058080b0020040a60001602015004b704d80013409020070180a600004058082d80702980001007004422d42d60000405808008140298000102a020070500a60001e058021080a191800044040581001c19600004058020042d16180001049020072d00a6
  | 6, 1, 0 => 0x41ec0801c0b029800058261d00110830600016020c0004420c18000101602007050bf60001e06c020044202980001016040072f80a60000801c01108bd0298000583a01c01140396000160b8011081d0b580001016020020042f60001602024108232f1800010160200704c296000bb05808090011098000580808819004306000040580801c140e58000101b01cba0040a6
  | 6, 1, 1 => 0x160e8071083931d8000101601c1905c0a6000160e807234420e580001016020220500a6000160200731820029800058c501c011082d60000405808310140298000b807004421302d6000040580801cbe015800010160201430c0a60001602007054140298000441602007050206000c20101b01c01109800010160080117400600004058c101c31029800044041340801c0b6
  | 6, 1, 2 => 0x40240801c190158000580832c011081360002a020071083019180005807328011083060001602024004232118000582601c1900430600016020150044504d8000104d020070480a60001601c01108c90b58000101602007064186000040241001c190298000100801cc81080a6000040203801c4002980002022004421303060000405807274670298000109600c020040a6
  | 6, 1, 3 => 0x40581001c3f02980001016098070500a6000160e89b004420e5800010080d8020040a6000040583a0081402980005808090011082360000406c07108003418003340801c4209c6460000406c0700450001800010160400702c0a6000cf05802004420298000580833801108ad600016098011081d0c18003340801ccc108276000040580719c0a0a5800010160208a0500a6
  | 6, 1, 4 => 0x40580801cd202980001016008331400a600004058083441404d80001016020070fc056000cd0f0070044209d8000582e01c420b46460000406c0702c2b0298000101601c4119c0a60000405810070190298000580809001108ad60001e06c8a004420298002bc040580801c586000040e007064010b58000980700442130306000040580801c0b0158000102a02007190846
  | 6, 1, 5 => 0x405807050670298000101635c020500a60001101016020072758000102806c070640a600004020d6004420298003540801c011080a600016020151086004d80001016008423500a6000040e0011081d0b580005808088420c0646000040580801c140018000583a01c19004396000040f0070045009d80001016008140c40a6000160e802004422b58000101601cd319c0a6
  | 6, 1, 6 => 0x3a01c011084c0e58000781b01c011080060000405808088642118000101600801114006000da024020044202980001016008011081860001101016020070a5800010160087d0ac0a600004020140744c02980001016020b60080a60000d0580801c140298000101600842028d0600004058d90082b0298000583a0044207439600016054011086704d8003603a008011080a6
  | 6, 1, 7 => 0x1601c01108e10c18000101602007380586000000101001c0b02940007816008331080a6000040580801cdf029800044040580801c41600016020150044a04d80007816008010288460000406c070640100180001016020de3740a60001609807108301918003701602015004426000040580f01c190298000101602007004b36000040205501c140298000100836c0702c0a6
  | 6, 1, 8 => 0x1e0584300801029800044040580801c146000040f0070640109d8000103801c420b464600004058023983302980001016040190740a600004058a10506702980007816008011080a6000041ec0801c1909d80001016008190cc0a6000090400739442029800390160e8070044260000401c01108e30018000101609807190846000040580801ce20298000101b00442074006
  | 6, 1, 9 => 0x4058020182b02980001016020ea1080a6000040581001c0a161800010e901c011082d6000040f0011081d09d8000101001c191300a6000e801016020070658000583a01c420e46460000439c0801c3b09d80001016020073180a600004058080641d0158000240801ce510805600004058331084e02980001096058020500a60000405802108600018000100f01c4209c646
  | 6, 1, 10 => 0x40580801cee0298000101602007108ed600016020140742002980001016008140ac0a60001601c01108ec0e5800058aa01c01108306000041340802c1d02980001016020070145860003801c01108200b5800010020cc421300a6000163ac07004420b58000100801c191300560000d0580801c7102980001016008140282d6000b10580801c140c18002c4040580801c296
  | 6, 1, 11 => 0x16020f5004423d18000101b01c331740a6000040e007004f30b58000101b01c420006460000405802050670298000101601c01108f260000406c070040018980001016008011280060000439c0801c1409d8000101001c0b0040a60000801c141302002980001016020073c40a60002a020070180102980001016020073c00a6000090200c3944202980001016020ef004426
  | 6, 1, 12 => 0x163340801c140298000103c01ccc1082760001602022004302118000b83801c011082d6000040f007004273f18003340811801108276000a3044040580801d800010fb01c0b0040a6000043e8070ac500298000580809001114236000160b8070042d21180007816008011740a60001602001108f90c18000583a01c013e03960001602007080643dd800058083d8070500a6
  | 6, 1, 13 => 0x1602022004420c18000581001c190800a60000401c0110900029800010163fc070500a6000040580801cfe02980001049020070500a6000160b807004420b5800058073d4011082d6000040200c02c0102980006c070044208000600016020220180102980405802018010282d700016020150045004d8000103c01c4209c64600016020073f442029800010081b04204c646
  | 6, 1, 14 => 0x160b807005030b58000582601c010c08460003c01c011082009d800058eb008011080a60001600833108200298000580801c190800560000406c07004421e5800010160082d19084600016020240050208d8000104d020070940a600004058082741d029800044ae0580801c0160001101016008190ad8000240801c42404646000160b88e004420b580001016008ba0040a6
  | 6, 1, 15 => 0x16090011086708d8001340801c0b0800a6000040580241c420298000102a020074180a600004058080740a0a58000582601c060040a600004020072744c0298000106c14c01108136000040210502c010298000580809042180236000090206a120420298003080405802004426000160e8020180102980001016020011090460000404007168420158000440405808008146
  | 6, 2, 0 => 0x40580801c1442d800010fa020070500a6000160200700442429800010160200705023600004058081041d0298000583a01c01108796000040e0070042d2118001983a008011080a6000040580801c1a029800024081a8011082360001e0580801c140298000100801c4c0282960001602024004234258000100801c6c4200a6000040580826c140298000582601c01108306
  | 6, 2, 1 => 0x4058080501d0298000100f01c0110827600016020f50044204d8000103801c011082d6000160b8070050d0b5800058080900112823600004020071044c0298004300801c4209c646000040580801c270a580007816008011140a60000405802108003418001983a01c01108396000160e80700439211800010080305a1080560000405802004500018000580805419004136
  | 6, 2, 2 => 0x40580801c4109d80001028058020640a6000040580801c5845580002015004421301360000401c011091409d8000100801c141300a6000040a00801c0b029800058080540144c136000160e807004420e580005807004424480a600011010160200744580001038238011082d6000044400700442029800010160080b0ac0a60010f010160200702980001008004424380a6
  | 6, 2, 3 => 0x1e058020044200180001016020074600a600016020011091708d800158160b807004426000040580801ca20158000101b01c33108006000040580801c820158000101b01c01000846000160b802004420b58000580801c9d0800a600016008f5004420b58000101602007190f7600116058020044202980001016040072880a600004294160200702980001016040072080a6
  | 6, 2, 4 => 0x40f0070042721180007816008014700a600004020463304209d8000101600833028846000110101601c1419d8000101b01c01108006000091e86a004420298000101001c1902c0a600016020070800a0a5800010160200746c0a60011a0103c01c011098002bcae0580801c0a6000044640801c0110980001093004421300a60001e05802108600298000a80808801108306
  | 6, 2, 5 => 0x103801c014342d600004058011084e001800058080544204c646000040587a01c1402980001016040070640a60000402046108271918000101600819004006
  | 7, 0, 0 => 0x4480070044247c0a700004020071b0190040a7000040203801c190040a70000405807140670286470000001016020070640560000402007254011300a70000405808284011400a7000040580834442180137000b105808008011083070000405808378070500a7000b10a80801c01108307000040588501c190040a70000402007018011300a70011e01016020071082770001e0580801c011080a7000040580801c014740a7
  | 7, 0, 1 => 0x405922008011080a7000110100801c011404c70000425816020070500a7000040580801c421800070000405880004420742d70005601016008011080a700004058190041d19c0a700004058070050219c0a70000405807008190ac0a7000000103c01c011082760009a0580801ce51400a70000405808484011080a700016020011084e0800a70000001016008331080a60001601c53004420800a7000040580711c4219c0a7
  | 7, 0, 2 => 0x12605808338011080a7000110101602001108c3700011010164940801c01700016020071f4010800a70000419808004420740a700004058d10044219c137000040580801c190052470000402007064601300a700004058081081d0291570000405808054011081370000402007050011300a7000af044040580801c19700004058080086048c0a7000110580801c15004427000160202e01c42028647000040a01b01c011080a7
  | 7, 0, 3 => 0x12c0580801c011080a700004058070044219c0070001602007004f80800a70001101016020c400442700004058d7008421800a70000405885004420740a7000040580801c011082370000405802164011080a700004058071092b19c0a7000040580801c600285870000405808008014a80a7000040580801c424a40a700011010160200700528700004058080cc420740a7000040580801c011092770000405808228011280a7
  | 7, 0, 4 => 0x40580801c014c80a70001602007140600800a700004058080084209c6470009205808090481080a7000110101602022004427000044c40801c0b0040a7001300583a01c011080a7000040580801c141fc0a70000405808088012040a7000040580801c010292f700004058084b8190040a7000040206c004420740a7000040580801c020500a700004058071086019c0a700004058084b4070040a70000402038004420740a7
  | 7, 0, 5 => 0x4058a10044519c0a7000040580801c014d8847000af04404058081081d700008008011084c0800a700004058084d4011080a7000040580801d34108647000000580801c140800a6000040580801c060ac0a70000439c0801c011e02770000d0580801c421800a7000040580801c3f09c647000000104d0200702c0a6000040580801c014cc0a70000420007004421302d70000401c19004671300a70000405808118190040a7
  | 7, 0, 6 => 0x4f0240801c014e40a70000405808238190040a700004058020053b1080a7000040583a008011280a700004020070644c4e80a70001602007005390800a7000040580801c140282d70000405808030011400a70000448016008011080a700004020071b00144c0a700004020421801d1300a70013801016020071080a70000439c080080110827700004020071084c0291570000405807004670285870001602007005370800a7
  | 7, 0, 7 => 0x405808004420740a700004020074a04c0286470001601c01140670800a70000421407004421300a7000040582601c011280a700004058080088f1080a70001602007504420800a70000405802004425000a7000040580801c01108ad700004058081141d02864700004020070cc421300a7000040580801c014fc0a7000040580801d3e1080a70013d02007004421300a700004020070053c1300a7000040580801c6b1400a7
  | 7, 0, 8 => 0x4d0240801ce51080a70000405808005450740a7000040580801c471280a700011010160208a00442700004008011084c5100a700004058080080150c0a70000400442074671300a7000040580810c010740a7000164300801c42028647000dc01016020d1004427000960781b01c011080a70012605808090011080a70000d058070044219c0a7000040580801c140ac0a70000425816008011140a7000040594201c011082d7
  | 7, 0, 9 => 0xb105808088011083070009205808090190040a7000af52c110101602007700004058080054a0740a7000920580809001108237000045240801c0b0040a7000af01016020071086470000405808520011080a7001260583a008011080a7000040580801d470286470000413416020190740a7000040580f01c011080a7000040580801c41028647000af04404020071084c7000b201016020070500a70000405808518020040a7
  | 7, 0, 10 => 0x405808540011080a7000040204301c011300a7000b10580801c01114307000042581b01c190040a700011010160e8020044270014b01016020070040a7000b20583a01c011400a7000040214f538421300a70000405808534011080a70000402007004421300a7000040580834401128137000043600801c011080a7000040580801c010294c700004058070642b19c0a700004020071144c028647000042c0081a8011400a7
  | 7, 0, 11 => 0x10160240801c01028588000041340801c191300a70011e0580801c420800a7000110101602007180847000165500801c011280a70001633408008011080a70001101016098070044270000405953008011080a7000040582601c012040a700004058a1004425480a7000040580801c060286470000405808544070040a7000163340801c011e00a70000402046004421300a70000405802004450282d7000040580801c01128007
  | 7, 0, 12 => 0x4058d7008011280a7000110101602007140647000041341602007028587000040580801c4240464700016020011141d0800a70000402007560424e80a7000040581001c190040a700004020070054a1300a700004058020042b1140a7000040a80801c011400a70000405808005570740a70000405807004424500a70000405808004425580a7000040208e004421300a7000040580801c1419c0a70000402007005551300a7
  | 7, 0, 13 => 0x405808574011080a70000412408008011080a7000110101601c0119c847000042581b004420740a70001101016020190041d7000110101602007005027000045700801c011082770015b0580801c011080a7000040580801c42568647000040580801c7f51c647000040580801c1402864700011010160200711c427000040580801c0e0286470000801c014a04c0800a7000040580801c472040a7000160215901c011080a7
  | 7, 0, 14 => 0x40580801c4509c647000040583a26c011080a70001602007005470800a7000040580801c01109637000040580801c190040570001e0580801c011740a7000040580801c0a45562700004258070044238c0a7000b20583a01c8d1080a70000405961008011080a700004058020642b1080a70101601c02064010282d800004058085804257c0a70000d0580801c011280a7000040580800c020040a7000040580801c42578647
  | 7, 0, 15 => 0x9202024004421300a70001101016020071092b70000405808284190040a70000405810004420740a70000402007005571300a70000405966020070500a7000040580801c01140397000041ec0801c011082770000405808008451800a70000405802004331080a7000040580801d650040a7000040580200442028007000040580801c1402c0a700004020011281d1300a700004058fa01c2b1080a70000405808590010740a7
  | 7, 1, 0 => 0x16020070fc2002864700168010160200700442700004058080088d1080a700016020021082002864700011010160200710860700004059660ac420740a70000439c0801c01114277000040580801c811800a70000459c0801c011080a700004058081a8481080a7000572c4160200700442700004058a11086019c0a7000040588001c420b46470000405807064670286470000801c011144c0800a7000040580801ccc028847
  | 7, 1, 1 => 0x40580801c240500a70001602007254010800a7000110101602007004587000040588501c4202864700004058020044519c0a70001602007018010800a70000425816008421800a70000402007004425a80a7000042581600801108007000045a40801c011080a700004058fb01c190040a7000040580801c8f1140a7000110100801c190044c7000041980801c42028647000b10582601c01108307000040587a01c01028847
  | 7, 1, 2 => 0x40206a0044202869700004020071b042028647000b10580801c4710830700004058085c0011081370000402007590011300a700004058070048119c0a7000040596f01c011080a7000040203801c420286470101602007018010282d8000040580810d6e0040a7000040580800442074057000040596d008011080a7000110101635c020044270016c0580801c011080a70016b0580801c01108307000041340801c5a028847
  | 7, 1, 3 => 0x16020070900110823700004598070ac421300a7000040580801c8d10839700004058085cc020040a7000af01016020021080a70001602007054011400a7000040580801d720040a7000041340801c0b0040a70000405808008820040a7000110580801c011402070000405842074670286470000404007004421300a7000045c4081a8011080a7000040580801c143740a7000e80101602007004427000110101601c01108677
  | 7, 1, 4 => 0x17a01016020070040a7000165e402004420800a700004058085e0011080a70001101008004420744c700004058080045030c0a7000b10580801c010c06170001602007064600800a700004021771a8011080a70000402176004425d40a70000d0580801c015d00a7000040580801c420e4c770009a05808394420740a70000405808008012880a700004058082f8010740a70001602007050010800a7000110341602007004427
  | 7, 1, 5 => 0x42c016020070500a7000b10580801c42180307000040580801c7f190847000040200700442130057000040583c01c01028847000040580801cba0040a7000040587a01c011080a70000405808118cc1080a700004058085ec070040a70000405808030190040a7000040580801c9e0500a70014b04404058080041d70000405808310011400a7000040580801c7e1800a70000001016020072740a600004058081a801108237
  | 7, 1, 6 => 0x402007004426080a70001620007004420802d700004020a1004421300a70001601c19004670800a7000040580810c070286470001101016020070642b7000160218101c011280a70000405808600011080a700004058080045d0740a7000040580801c015fc0a7000b20583a26c011080a700004020e901c011080a70017e01016020070040a70017d010160217c0044270000405802108600282d70000405808088011400a7
  | 7, 1, 7 => 0x16020421801d0800a7000040580801c2d1908470000405808008481080a70001602007108200291570000405808004426180a70009a02007394421300a700004058070047e19c0a700004020072f8011300a70000405808008016140a700004058080050d0740a7000040580801c01029847000040580801ce0108647000163340801c011140a7000040580760c0119c0a70000401c4219c4c028647000040580811842028647
  | 7, 1, 8 => 0x46280801c011080a70014b04404020070044c70001e05808008011080a70001621407004420800a7000000101602007028296000040218901c0110827700016020eb01c011080a70000d0580801c011f80a700016020070cc420800a70000405808008016200a7000b1058070044219c307000040580801d4a028647000040580801c0161c0a70000405808238420286470006602007004420800a70004f0240801c01028847
  | 7, 1, 9 => 0xc20101602007004427000160203a01c060040a7000042c0081a8016480a7000040599101c011080a70000405802004426400a7000040598f0044219c0a700004020070045d1300a7000042c0081a8190040a7000041240801c011140a70000801c6c004420800a7000110118e0580801c0170000405808008016340a70000405808004426300a7000080e007004420800a700004058081ac420740a7000040598b01c590040a7
  | 7, 1, 10 => 0x4058082a4011080a700004020070050d1300a70000405808004426540a7000040580801c6b44c0a7000b20583a01c190040a7000af0441602007108207000040580801c016500a7000040583c01c011080a700004058080044e028847000040580801c01028777000040580714c0102884700004058a10044a19c0a700004058071812319c0a70000405808228011400a7000040580864c071080a70001600442074670800a7
  | 7, 1, 11 => 0x41240801c016600a70000401c6c14c011080a7000040580801c8d1140a70001602007114200286470000425816008011280a70000406c070044209c2d7000040580801c4265c0a7000920587a090011080a7000920580809042028647000040580801d57028647000040583c118011080a70000439c0801c42180277000040580826c01108397000040580801c196580a70000801c421804c0800a700004058081281d028647
  | 7, 1, 12 => 0x405808008016480a700004058021086019c0a700004058084b4020040a7000110119b0580801c4270000405808008190040a700004058071086709c647000040a80801c190040a70004f0240801c011080a700004020071ac421300a7000160214f538420800a70000405808414190040a70000405807004426682d70000405808008011082370001602007004420800a7000040200c004421300a7000040580801c01109997
  | 7, 1, 13 => 0x4d0580801c190800a7000b20583a004420740a7000040580802c010740a7000040582601c011400a70000405808678011080a70000439c070044219c277000070044219c4c0800a70001602046004420800a7000040580801c010159d7000042581b01c42028647000040580801d9c028647000160204301c010800a7000041980801c013e00a70000405808005230740a7000040583a008011400a7000110101602007064647
  | 7, 1, 14 => 0x40580800801108ad70000405808004780740a70000405808364070040a70000405808004421380a7000040581001c420286470001602007004426800a7000110101602002004457000040580714c011080a7000af01016020071140a700016020070054a0800a7000040580801d9f0040a700004020020044c028847000040580723c4219c0a7000160208e004420800a70000001016020071040a600004020071284c028647
  | 7, 1, 15 => 0x40580801c0169c0a7000040a808004420740a7000040580810c011380a7000040580801c016980a7000040580801c016940a7000b10580801c01128307000660203a01c011080a7000040580801c19004397000040580801c01029a47000110101602007004817000040580801c0168c0a7000040580801c471400a70000405808688070040a7000040580801c016840a70000414816008011080a7000110101628401108677
  | 7, 2, 0 => 0x40580801c42014647000b20e807004421300a700004058020042b1280a7000040200702c011300a700004020070044c6a80a7000040580834401140137000110109605802004427000162002e01c011082d7000040203801c013cc0a70000402007005231300a700011010160204207464700004058080043f0740a7000041341001c5a1080a7001a90580801c060040a7000046a0081a8011080a700004058020044a0282d7
  | 7, 2, 1 => 0x402007004781300a7000041340801c5a108057000040580801c481140a7000040580801c0114000700004059ae01c2b1080a7000040580801dad1080a7000040580801c19005ac70000405808284420286470001602007005570800a7000160202e01c01028847000163340801c421800a7000b101016020070045870001101016021ab01c427000041240801c014080a700004058080080144c0a700016020011281d0800a7
  | 7, 2, 2 => 0x1602007054190040a700011010160200760c017000110100801c4213064700004020070043f1300a70000405808004426c00a7000040580801c014dc0a7000110580801c190042070000005808054011081360009205808280011080a70000402002004421300a7000080b83801c011080a7000040580826c011140a70000405808004420743970000405808538426bc0a7000040580801c42000d070000436008008011080a7
  | 7, 2, 3 => 0x1b3044040580801c01700004058d7008011400a70000405808544020040a700004058080084a1800a70014b044040580801c6470001101016020070047e7000041240801c421800a70000402043008011300a7000040580801c012740a700016334070044219c0a7000040580801c4a09c6470014b01016020020040a700004058086c8011080a7001b10580801c011080a70009606c07004420800a70001e0580801c011140a7
  | 7, 2, 4 => 0x40580801db90040a70001604007004420800a7001b80580801c190040a70000405808310190040a70001101016008011082d7000040580801c5d0286470000439c0801c0112827700004059b701c011080a7000040580801db6028647000b10580801c012043070000801c011284c0800a70001602007590010800a700004059b5008011080a7000040580801d411080a700004058080640130c0a700004058086d0070040a7
  | 7, 2, 5 => 0x160243a008011080a7000040200700442130397000160202e01c011080a7000040580801d0d02864700016020073d4011080a7000040580801c8f1280a70001e05808228011080a70000405808088190040a700016598070ac420800a70000d0580801c011400a7000040580801c01109be7000040580801c01029bd70011e01016020070288470000405807004426f00a7000046ec0801c011080a70001602007004426e80a7
  | 7, 2, 6 => 0x405807004427100a7000040580801c01114237000040580801c0170c0a7000040580200442029c27000040580801c42704647000040580801c01029c070001602015004420740a700011010160200718123700011058080044207420700004058020044a19c0a70001101016008010ac42700004020011401d1300a7000046fc0801c011080a700004124070044219c0a7000040580801c14028137000040580801c0b0ac0a7
  | 7, 2, 7 => 0x160202e238011080a700004059ca008011080a700004058261d0011080a7001c902007004427200a70001602024004420282370000405808300011080a70001e05807008011080a70000405808005280740a7000160200700442080057001c7044040580801c01700004058071146019c0a7000040580803042028647000040580801dc60040a7000040587a1a8011080a700004059c5020071080a7000040580801c01028297
  | 7, 2, 8 => 0x110200700442130207000047380801c011080a7000040580801c602880a70000405808228190040a70000473416008011080a7000110101602002108607000040580801c01029cc7000040580801c821800a700016020072f8010800a7000040a016020070640a700004134080305a1080a700004058072344219c0a70001601c4219c2002864700016020a1004420800a70000405808005cb0740a700016020070540144c0a7
  | 7, 2, 9 => 0x163340801c011280a7000040580836d4e1080a70000402007005281300a700011010160200723c427000040580801dd50040a70000402001108c31300a7001d4020070044274c0a70000405808748011080a70014b0441602007004207000040580809001108237000040580801dd11080a7000040580801c484080a7000040580801c01109d070000801c15004421300a700004058080080a1908470000473c0801c011080a7
  | 7, 2, 10 => 0x160202e01c011082d70000402007168421f00a70000402022004421300a7001160580801c011080a70000405807004a219c0a700004059d8020070040a700004021d701c011080a7000164300801c011080a7000110101600801108677000af0101601c4219c0a700004020c4004421300a700004058072080119c0a7000160202e01c0140c0a7000040580801c0175884700016020070045d0800a7000042c0081a842028647
  | 7, 2, 11 => 0x4058080044e7700a7000040580801d881800a7000041240801c011280a7000040580826c421800a70000405808008cc1080a7000040582601c190040a70000476c0801c011080a700004059da01c011080a7000040a80801c017640a7000040580801c011040a7000040580801d851800a7000040580801ccc1e00a7000b20583a01c42028647000040580801c0b028647000040583a008190040a700016020070050d0800a7
  | 7, 2, 12 => 0x40580801c014082370000405807005df19c0a7000040583a004421380a70000405808009de1080a7000040587a008011080a7000040580800842028647000040a80801c420286470001e0580801c421800a70000405807328011080a7001dd0240801c011080a7000e40101602007004427000040580801c010940a700016020071ac420800a70001e0580801c01108007000160200c004420800a7000040580801c78028647
  | 7, 2, 13 => 0x40208a004421300a700004020075c00110827700004058070058819c0a7000040580801c8d1280a7000160200712820028647000040580800801029e17000040589b0044219c0a700004059e0008011080a7000040588001c010b4847000040580801c060040a700004134080085a1080a7000040c80801c011080a700004058071204219c0a7000040580810c0202864700004058081c04202864700004058070058519c0a7
  | 7, 2, 14 => 0x4058a10045019c0a7000b205807004423b00a70004f01016020070500a7000040580801c427980a700004058081801d0288470001602007004427940a70000405807004427900a700011010160200778c017000040580801c0a2111570000405808344190041370000405826004420740a700004059e201c011080a7000040580714c6b1080a70001e058070044219c0a700011058cd02007004427000160200200420028847
  | 7, 2, 15 => 0x1602007005230800a7001e90440405802004427000040580801c19004007000040588501c0102884700004058081401d028647000040580801c42180237000b00206a004420800a70001e0580801c014700a7000040580801c010380a7000040580801c420e4647000040580801c017a00a7000040580801c33028847000040200779c421300a7000042003801c011082d7058090200706401028308000041980801c01028847
  | 7, 3, 0 => 0x160200702c010800a7000044c016008011080a70000405808008010287770000405808005020740a7000040580864c021080a70000425816008011400a70000405979008011080a7000040580801dec0040a700004020071b001028847000040583c01c011e00a7000040580801d921800a7000040201b01c0b0040a7000040580801c017ac0a7000047a80801c011080a7000040580811c420740a7000040203801c01028847
  | 7, 3, 1 => 0x409807004421300a700004058d7008190040a700004058087b801108f47000af044040580801c84700011011ed0580801c0170000413416020072880a700004058080087f108647000040e802004421300a7000041ec16020070fc0a70001101016020020044a7000040580107467028847000040583c008011080a7000af01016020071280a70000001016008011080060000413416020072080a7000110104902007004427
  | 7, 3, 2 => 0x40580801df20040a70001602002004420800a70002a02007004420800a700004058081092b0740a700004058070059219c0a7000167c40801c011080a700004020077c0011080a7000040588001c011082d700004058070640119c0a70001602007004780800a7000040580801c142400a7000110101602007114607000040580801c017bc0a700004020071804c028847000040240801c4209c64700004058070044219c237
  | 7, 3, 3 => 0x41980801c011080a7000040580801df6028647000160200705442028647000040580853d4e0288470000d0580801c190040a70000405808108600740a7000040580801df50040a7000110101602007234427000110580801c4208064700016020070043f0800a7000040580801c42029157000040580801c427d064700004058080044207400700004020071404c0286470004f02408008011080a700004059f3008011080a7
  | 7, 3, 4 => 0x40594f2154e1080a70000401c0119c4c028847000040580811801028847000040588501c011080a70000405808108c302864700004058d7004421380a700004020190041d1300a70000402007005021300a700004058a401c2b1080a7000160202601c011083070013d0580801c011080a7000040580801c014f00a70001602043008010800a700004058083440144c137000040580801c0108d097000040200711c421300a7
  | 7, 3, 5 => 0x16020020054a0800a7000040580867c020040a700004020d100442130137000040580801d131800a700004058083104202864700004020071b0011080a700004058080041d028587000040580801c481280a7000040203801c011080a7000040580853c070500a70000405802004500282d7000b10580801c01140307000040580801d280286470000405880238011082d7000110101601c01114677000160202e01c014340a7
  | 7, 3, 6 => 0x11010160200720801700004020071092b1300a70000405808688020040a7000040580801c131908470001602007004420803970001e0580801c011280a7001f90240801c011080a70000405802004425100a7000040580808842028647000040580801df80040a70000405808364020040a700004058011081d19c0a700004058087dd6e0040a70000405808238010288470000405853008011080a7000040580826c011280a7
  | 7, 3, 7 => 0x40a016008011080a70000001016008190ac0a60000402038238011080a7000040205501c190040a7000040580801c017ec587000040580801c011092470000402007108601300a7000047e8081a8011080a7000110101602007004a270000d05808004420740a7000040200700442130007000af044040580801c42700016020011401d0800a7000040580801ccc1140a7000b20583a01c013e00a700004058020042b1400a7
  | 7, 3, 8 => 0x40580801c5009c647000040580810c070040a7001fe0580801c060040a7000041340801c5a1140a70000435c02004421300a700004020070044c02858700004058084b8011080a70000405808008013e00a7000167f40801c011080a700016021fc004420800a70014b01016020071800a7000040587a01c011140a7000041340801c1902c0a700004058070051319c0a700004058077b8011082d700004058080087d0040a7
  | 7, 3, 9 => 0x1016020020500a60014b0101601c0119c0a700004058082284202864700004020071a80b0040a70000801c011404c0800a7000040580801c01128237000041480801c011082770020001016020070040a700004058080642b0740a70000405808008501800a7000920580809001028847000040580801c017fc0a7000e73340801c011082770000401c01108671300a70000405808118011080a700004059ae0082b1080a7
  | 7, 3, 10 => 0x1602001108c30800a700004058080044280c0a700011010160209b004427000040583c230011080a7000040580801c015280a70000405808008014e40a70000402007006021300a70000405808804011080a70000405808238011080a700004058071286019c0a7000110101602007120427000040580801c015540a70000d02007004421300a70000439c0801c011402770001101016020070058570000413416020070640a7
  | 7, 3, 11 => 0x481807004425100a7000041980801c018140a700016020c4004420800a700004058020045019c0a7000042581b01c331080a7000040598b810070040a7000040580801c013e0397000110781602007004427000040203801c011082d70001602007005280800a7001b32bc040580801c0a7000040580801c8f1400a7000040587a090011080a70001101016020070500a7000042581b01c01028847000110101602007005887
  | 7, 3, 12 => 0x407816008011080a70000405807004678300a7000040580882c011080a7000040583a0084202864700004020070642b1300a7000040580882801108137000040581001c010288470009607816008011080a70001601c1514c011080a7000048240801c011080a70001602022004420800a7000040580801e081080a7000040580801c7f114647000040583c01c011140a700004058070060719c0a7000160200708801108307
  | 7, 3, 13 => 0x4058085b8421800a7000040580801e111080a7000040580801c0109c5870004f0240801c011140a7000160203a01c011083970001101016020010748470009205808090011080a7000040582601c42028647000040580801c2b0285870001602007006100800a70000405a0f01c011080a70001602007004428383070001602007108208340a7000040596601c2b028847000160202e008011080a700016020023d4011080a7
  | 7, 3, 14 => 0x40580801d02028647000110101602007005927000042581b01c011080a7000110101601c42180677000040580801c016700a70000405808004428580a70016b05808090011080a70000405808004428540a7000110101602007064017000040580801c0102a147000040580801c0101484700004058a10640119c0a700004020070044284c0a7000165700801c011083070001602007090060040a7000040580801c018480a7
  | 7, 3, 15 => 0x4058083444204c6470009a0580801ce50288470000405808004451380a7000040596e0044219c0a7000163340801c011400a70000425816008190040a7000040580714c011140a7000160208a004420800a7000040580801c600296270000405808860011080a7000040580719c0a190847000040580828401028847000040580801c0185c0a7000161780801c011080a700004058080641d028647000040587a01c014080a7
  | 7, 4, 0 => 0x40587a01c421800a70000405808004810740a7000040580801c420006470000402002005281300a7000040580801c018700a70000405807004423840a700004058080044286c0a7000040580801c823940a7000110100801c01130847000114e0040580801c427000040581001c011080a70000405802004423b00a7000040580801c010006270000405808868011080a7000040206a004428640a70011e01016020021080a7
  | 7, 4, 1 => 0x40580801c60029e1700004058086d0c40040a7000040580801c01108057000040580801c0110a20700004058073304219c0a7000040580801c331740a7000040580801c4287c0a7000160e802004420800a70000413416040070640a700004020070644c028647000040588001c014342d7000041240801c011400a70000487816020070044270000425816004421380a70021d0580801c011080a70001101016020011081d7
  | 7, 4, 2 => 0x405a2501c011080a70000405808890011080a70001602007006230800a70000405802064010282d7000040580710867028647000160e807004420c02d7000b10580801c190043070000405808284011080a70000402007004428880a700016020071802002884700011010160200700513700004058d70084202864700004058080080151c0a70001609807004420800a7000040580801c018840a7000040580801c0a160647
  | 7, 4, 3 => 0x40580727c011080a7000110100801c011084c700004058080083f02864700004134071684219c0a70000402007004811300a7000160200711c420800a70000413416020070640570000d0580801c42028647000040580801c6b0288470000428401108671300a7000040580803001028847000040203801c014340a7000040580801c8d1400a7000160200714020028647000040580801c428980a70000402002004451300a7
  | 7, 4, 4 => 0x4058011084e0282d7000110101602007128607000040583c01c421800a70002a02007004420283070004d0340801c5a1080a70000405808008060040a70014b044040580801c0170001601c0119c20028847000040580860c010740a700004020420744c02864700004058078a04202864700016020190041d0800a70001602007005020800a7000040580700467029e17000040200789c011080a700004058fb01c011080a7
  | 7, 4, 5 => 0xaf01016020071400a700016020071092b0800a7000040580801c0110a2d7000040201b01c01108007000160202e01c011140a7000b105808004420743070022c0580801c011080a700004058088ac011080a700016020d100442080137000040580801c016d80a700004020071b06b1080a700004058088a8011080a70000425802004421300a7000160222901c0110830700004058080047e0740a70000405808008950040a7
  | 7, 4, 6 => 0x801c190044c0800a7000040580801d2302915700004058071fc4219c647000042c0081a801028847000110101601c01128677010160200700801028588000040200712c011080a70000405808008191800a70004f0240801c421800a70001602007108600800a7000040580801c1909c6470000405808008140040a700016020070044208000700004058087b80110813700004058010ac421380a7000110101602002004507
  | 7, 4, 7 => 0x4058070063119c0a700016020070042002858700004020070047e1300a7000b101016020070500a7000040580801c141680a70000405808040070640a70000405808030011080a7000cd0200700442028277002300122f020070044270000439c0801c1900427700004058d114c01108137000000580809001108236000040583501c011080a70022e05808004420740a7000040200760c011300a70000405808181230740a7
  | 7, 4, 8 => 0x4058020044202a3770000405808008017bc0a70004f024070044219c0a7000b102007004421303070001601c01108670800a7000040580800a360040a7000040580801ccc1280a70009a0580801ce555c0a700004058088d4011080a7000040580801c0102a347000040580801c0110a3370000405808238014340a700004058078c8426400a7000b21983a01c011080a70001635c02004420800a7000b20583a01c01028847
  | 7, 4, 9 => 0x40587a01c011280a7000040580801c481400a700004058081081d09c647000040581b01c331080a70001602007004421cc0a700004134160200c0640a70011e01016020071140a7000040580801c750040a700004058aa01c011080a7000040580801c140740a70000405880008011082d70000405808108601380a700004058020640119c0a700004008011084c0282d7000040580714c421800a70001602007528600800a7
  | 7, 4, 10 => 0x405808008331080a7000040580801c0110879700004058011084e30c0a70000402007181231300a700004058088e4011080a700008004420744c0800a7000110101602007190847000040581001c0110805700004008010ac421300a7000040580826c011400a70000419808008011080a7000560101620007004427000040a80801c01028847000040588b008011080a7000040580800842029157002380240801c011080a7
  | 7, 4, 11 => 0x402038008011080a7000042c0081a8011080a7000048f00801c011080a7000041240801c481080a700004058011084e19c0a7000048ec0801c011080a7000040580801c198c80a70001601c01528670800a70000405885008011080a7000040203c01c0110827700011010160216e004427000041340801c5a1280a700004058088e8011080a70001e0580801c011400a70000439c0800442074277000040580801c7d1800a7
  | 7, 4, 12 => 0x41980801c01108397000040580801c191f00a7000040580801c010e484700004020071084c09c647000af044040580800842700004058071f40119c0a7000b20583a01c011080a7000040580801c0b0040a7000042581b01c011740a700016020070642b0800a7000160223e004420800a7000160b807004420282d7000040580823c420740a7000048f40801c011080a7000040206c008011080a7000040580801cf81800a7
  | 7, 4, 13 => 0x405808414011080a70000405808908011080a7000040583c01c011280a7000040580826c8d1080a7000115e8040580801c0170000405808008450286470000405807004f819c0a7000049040801c011080a7000110101602007330427000163340801c190040a7000040580801d391800a700004059ee008011082d70001602022004420283070000405808004429000a7000040580801e3f0040a70000402002108601300a7
  | 7, 4, 14 => 0x40580801e440040a70000405808118011e00a700011010161e80700442700004058071406019c0a7000110101602007108647000040580801c8102864700011010160217b01c017000043e80801c011400a700004058a11086702864700004058020044209c2d70000405808008011080a7000040a80801c011080a7000040582e01c011082d7000040580801c7f1286470000405a4301c011080a7000040580801c01140237
  | 7, 4, 15 => 0x40205f01c011080a7000041240801c190040a70004f0240801c011280a70000405808088011083070000491c0801c011080a7000042581600842028647000110104d0200716842700004058070053919c0a70001602024004429180a7000040580801c42914647000041240801c011082370000400801108671300a7000000101601c1419c0a6000040580810c020040a700004058081c0011080a7000040200723c421300a7
  | 7, 5, 0 => 0x40580801c0110a4d7000040580801c011083970000402007004429300a70000405a4b008011080a70001633408004420740a700004020070064a1300a70000401e49004421300a70001602007054010288470000405808008015280a70000405808004423e40a7000110580801c010808470000405810030011080a7000049200801c011080a70000413416020020640a7000110101602007005e17000160202e01c421800a7
  | 7, 5, 1 => 0x40580801c7e028647000090208b01c011080a700004058087f0011080a7000040580808801028847000040580803001108057000160240801c481080a70001602007004429400a700004058080044a1380a70000801c151b0011080a7000160b8070044219c0a7000160200706420028647000040580801e4f0040a7000040580714c011280a70000405808310010288470000405808004c30288470000405808938011080a7
  | 7, 5, 2 => 0x40580801c45029157000160e80200442028307000041340801c5a1f80a7000cd02007004421300a70000413416020071f40a70001602002004450800a700004058021080a0b464700004058080080155c0a7000b10580801c420c0647000040580801c01109ac7000040588001c011142d7000040580801e520040a70009101016020070500a70000405808004429440a70000412408004420740a700011010160f007004427
  | 7, 5, 3 => 0x40580801c429580a70000405808954540040a70001602007054011080a70000405853004420281370001609807004420283070001113c0902007004427000040580801c331140a700004020074a0601300a7000110580801c011082070001602007004810800a7000040580801c0110a547002530580801c01108307000041980801c011140a70001628401108670800a70000405808114600740a7000040580801c340040a7
  | 7, 5, 4 => 0x40580801c27190fc700004020071b0011140a70011e0101601c4219c0a700004058080044230c0a70000405925020070040a7000040580801c019640a7000040203801c011140a70000405809020070500a70000402007006581300a700004058080044295c0a7000042581b008011080a70000405808234420740a7000040588501c011140a7000160204207420028647000110101602002064017000af01016020070640a7
  | 7, 5, 5 => 0x439c0801c0109cfc70000405810008011080a70009a01016020070500a700004058070ac429740a70000405a5c01c011080a7000040580801d471800a7001b80580801c011080a70000405808228010288470000405808310011080a700004058011141d19c0a700004020020044a1300a70000405808009640040a700004058080044296c0a70001602007004429680a7000040580801c014a00a70009605802004420800a7
  | 7, 5, 6 => 0x405808208010740a70000439c0801ccc10827700016020070044297c0a70000402007114601300a700004059660082b1080a70000405808230011080a70001101016020011084e7000040582601c01108307000110101601c530044270000405808088011080a70000405808228331080a7000af044040580801c457000110580801c01528207000160240801c0110823700016020070065e0800a70000401c014a0671300a7
  | 7, 5, 7 => 0x16020070047e0800a7002620580801c011080a7000b1010160200719084700004058070054719c0a70001101016020071f40170000439c0801c4209c647000040580853d4e1140a70000405808006610740a70000402007234421300a7000160200760c010800a70000405808004a20740a70000801c42130200286470000405807004429800a7000040580801c48108237000af01016020420740a7000040581001c5a1080a7
  | 7, 5, 8 => 0x402007006651300a7000040580210867028647000040582601c010288470001600801108200282d7000110101602007004f870001e0580801c190040a70000401c01114671300a70000405808118011140a7000040580800801108057000040583a00801028847000160202e01c011280a70000405807008331080a7000040580801c061800a70001602007006640800a7000042c0080044298c0a7000040580826c190040a7
  | 7, 5, 9 => 0x16008010ac420800a700000044040580801c146000040580801c010282170000402007208011300a7000040580801c141800a700004058086ba681080a70000405808228011080a70009a05808008e51080a70000007816008011080a60000405808008be0040a7000044881b01c011080a70001101016020071406070000405808238011140a7000040580801c5a10805700004058070fc670286470000499c08004429980a7
  | 7, 5, 10 => 0x405808005880740a70014b0440405808008017000af52c040580801c0a7000110101602007005397000040e007004420282d70000405808120420740a70000402007004a21300a7000040580801c4702884700004058072540119c0a70000405808005850740a70001602007181230800a7000040580801e6a0040a70001101008008011084c7000af0100801c421300a700004058070180119c0a7000040580801e691080a7
  | 7, 5, 11 => 0x40588001c421802d7000040583a008011080a700004058070646019c0a7000040226b004421300a700004058070500119c0a700004058083440104c847000040201b01c4209c647000040580801c3b0282770000439c3c01c01108277000040580801c190042370000405802064590040a70011e01016020071280a7000110101601c011406770000405808008011740a70001e05808004420740a70000405808008017700a7
  | 7, 5, 12 => 0x402007005851300a7000040580801ccc1400a7000040200212c011080a7000040582601c011080a7000040580801c01000847000040583a10c020040a700011058080b807004427000160e807004420283970001602002108600800a700004020079b4011300a70009205808090011140a700004058087dc540040a700004020070066c1300a70000405808008014340a700016020071082009c647000163340801ccc1080a7
  | 7, 5, 13 => 0x40587a01c011400a7000040588501c421800a700004059663102b1080a7000040209b004421300a700004058080086b1080a700011010167140801c427000040580801c0188c0a70000406c07004425000a7000040580801c331080070001602007004429c26f7000e702007004420802770000402007004429b80a70000402007120421300a700004020d11b001108137000163340801c42028647000041980801c421800a7
  | 7, 5, 14 => 0x40580801c2b2880a70000405808064010740a700004058d7008010288470001600801108670800a70001602007006720800a700004058080044207423700004020071b0421800a7000040580801c820ac0a70001e02007004421300a700004020070051d1300a7000040203801c421800a70000405802004429c40a7000160200723c420800a70000405880020070500a7000042581b01c011140a70000402007005881300a7
  | 7, 5, 15 => 0xd0580801c010288470000405808344011081370001602007004429d00a700004058070cc4219c0a700004058080084a028647000040581001c011140a7000041247a01c011080a7000041240801c4202864700004198070044219c0a70000405808005920740a7000040588e004420282d700004058421801d19c0a7000041340801c5a1400a7000040580801c019cc0a7000040580710867029157000040583a01c01108397
  | 7, 6, 0 => 0x163343c01c011080a7000110100801c014a04c70000413416020072540a7000040580801c011080070000421c16020070640a70001101016020011141d70000413416020070180a700004020010744c0288470000401c6c0044219c0a7000040580801e761080a7000040580801c193800a7000040e0070044219c0a70000402007006751300a70011e044040580801c427000042581b228011080a7000040596601c2b1140a7
  | 7, 6, 1 => 0x405807004429e2777000040580801c7f14064700004058080080b0040a70000402007005921300a700004058a4020070640a7000040583c01c011400a70000401c42180671300a70000405808118421800a700011010167600801c017000040580810c071800a70000402007064011300a7000040580801c01114057000af044040580710867700004020070044213023700004058080080148c0a7000040581001c191080a7
  | 7, 6, 2 => 0x40594f5384219c0a70000405a7c01c011080a700004058070044219c0a70000405808238421800a7000040580801c14028277000110101602007005477000040580801c01108ab700004058d7008011080a7000040580801e7b1080a7000040580801e7a0040a7000040580711467028647000040580801c010285870000413416020070500a70000405808284011140a7000040580801c019e40a7000b20583a008011080a7
  | 7, 6, 3 => 0xd0580801c011080a700004020071084c9fc0a70009205808090014080a70000405809020071c40a7000040584301c0119c0a7000040a808008011080a70004f0240801c011400a7000110100801c011144c7000040580801c191080570027e0580801c011080a700004058d710c020040a7000040580801c019f40a70000405808008011e00a7000040580801d4a1800a70009a0580801ce51140a70000405808005130740a7
  | 7, 6, 4 => 0x41341601c1919c0a7000040588001c011282d700004020011081d1300a700004058078a0011080a70001101016020070fc647000040580801ca2028647000160215901c190040a7000047e808a08011080a7000040580801e810045870001101016020021086470000405808008010fc0a7000040580801c8202864700016020070546b1080a700004020071a84209c6470000405a8001c011080a700004058460044219c0a7
  | 7, 6, 5 => 0x40580714c011400a7000041980801c011280a70004d03416020070640a70000405808128600740a70000406c0700442028007000110101602007254017000040580801c4a029157002840580801c011080a70014b01016020010740a700011010160200701801700004058070054a19c0a700016020020044a0800a70004902007004420800a7000040588e0044219c0a7000b20583a01c01108397001e901016a0c07004427
  | 7, 6, 6 => 0x1602007a20010800a7000040580801c7f0045870000405808a1c42028647000040580801c0102a867000040580800801108397000040588501c011280a700004058a1008011080a7000040580710867a140a7000160247a01c011080a70001602007114600800a70009205808090421800a7000040580801c331280a70000402007005131300a700004058088f8011080a7000040580801d571800a70000405808004501380a7
  | 7, 6, 7 => 0x110101602007064607000040580801d85028647000160228d01c011080a70028c02007004420800a70000405808030011140a700016a2c0801c011080a70001602007234420800a70000405808228011740a700004020071b0011280a7000110101602007050017000040205501c011080a7000160202e01c8f1080a7000160200700420028f770028a01016020070040a7000040203801c011280a7000040580801c01a240a7
  | 7, 6, 8 => 0x14b0100801c011300a7000af044040580801c4a700092058240044219c0a7000040580801d88028647000040580801c010b45870001602290090011080a700004058070055719c0a7000040580826c420286470000405a8f01c011080a70000405808a38011080a7000042581b01c421800a700004058011281d19c0a7000041340801c0b1080a7000042581b01c01108007000040587a01c481080a7000040580801c6b1140a7
  | 7, 6, 9 => 0x40580801c190280570000405a9701c011080a7000040580801c01a580a7000110101601c19004677000040580801c01a540a7000040581001c421800a7000040580801e940040a7002930580801c011080a70000405808a48011080a70000463816020070040a7002530583a01c011080a70000402007128601300a70001e0580801c42028647000040580200442a440a700004058085b8190040a70001601c01114670800a7
  | 7, 6, 10 => 0x1101016020071091570001602007004a20800a7000160229b01c011080a70001602007004422e00a700092024081a8011080a70001602015008011080a700004058a100467028847000110580800801108207000af0580801c420800a70004f0240801c01a680a70000402002004501300a7000040580853d4e1280a70001602007208010800a7000040206c004420281370001602007006990800a70001602007006980800a7
  | 7, 6, 11 => 0x405808008014a00a70001602007006a00800a70001101016020070cc427000040583801c011082d700004058080740a190847000042c0081a8011140a70001602007a7c42a780a700004020071095a1306470000401c01128671300a70000405808118011280a700004058075900119c0a7000110106602007004427000040f007004420282770001101016020421801d700016a740801c011080a7000040580801c01a700a7
  | 7, 6, 12 => 0x40587a01c190040a7000040580801c8d3e00a7000b20583a01c011140a7002a20580801c011080a7000110100801c6c0044270000466c16020071080a7000040587a01c01108237000040580801c4208c6470000405808238011280a700011010080e0070044270000405807a84011080a7000042581600801028847000040580801c421800570001101016214070044270001602007054012dc0a7000000582e01c011082d6
  | 7, 6, 13 => 0x1602007005850800a7000040580801c900040a70009201016020070500a7000040580801d32028647000000580808801108306000160202e01c011400a7000040580801c01a940a70000405802004420c02d7002a40580800442a8c0a7000110101600442074677000040580801d920286470000405a2f02007108647000040a808088011080a70000405808284421800a70000d0581001c011080a70000425816008331080a7
  | 7, 6, 14 => 0x40216e004421300a700009020070044202901700004058a10044219c0a70000405aa701c011080a7000040580801c01a980a70014b044040580801c6070001602007005880800a70000405808330420740a700011010160200711464700004020071300a190847000160209b004420800a70001e0201b01c011080a7000040a80801c011140a700004058070044219c057000110100801c421804c70001602007120420800a7
  | 7, 6, 15 => 0x4058081081d0286470009a058073944219c0a700004058072f80119c0a7000040580801c142740a700004ab0081a8011080a7000040580801c5d1800a7000040206801c011400a7000040580801c011740070000405aab0044230c0a7000040580801c0110aaa7000040580801c141300a700011010160214f5384270001101016020070044270000405808aa4011080a7000040580801c01aa00a70000d0580801c01108057
  | 7, 7, 0 => 0x41ec16020070640a7000040580801d0d1800a700200044040580801c0170000425816008011080a7000040580801c01ac00a7002af0580801c011080a7000040599101c190040a70000405808ab8011080a700011010070044219c4c700011010160204600442700004058020040a0b484700011010160204301c01700004ab40801c011080a7000b10580801c010c0847000040587a004420740a70009205808090011280a7
  | 7, 7, 1 => 0x4058020042b028847000040580801c0110ab17000040580801d1302864700011010160208e004427000042581b01c011280a7000040580801c01114397000042581610c020040a700004058080041d029e1700004058086ac071080a7000110104d0580801c197000040580801c140800a7000040583c01c190040a70011e01016020071400a70014b04404058070046770000413408168420740a700004058083446b108137
  | 7, 7, 2 => 0x1b32bc1101016020077000040580700442ad40a7000040580800ab41080a7002b301016020070040a70000405808030421800a7000040580801c143940a70000402007330421300a700004ac80801c011080a7000b10580801c060040a700004058070045d19c0a70011a0101602007108647000040580f01c420286470001101016020070054a70001602001074200288470000405a2a0044219c0a7000040580801c019780a7
  | 7, 7, 3 => 0x40580801c0110ab87000040580801c145380a70001602007005920800a70001601c42180670800a7000040580801eb7028647000041e807004421300a700004020071084c0286470004f0240801c190040a7000040580801c14028297000040581001c011280a70011a010e70200700442700004058070050d19c0a70001602007064010800a7000040580801c3d0040a7000160200700442080237000040580801c01ad80a7
  | 7, 7, 4 => 0xb10580801c0110830700004058081fc42074647002b90240801c011080a70000405826008011080a70001101016020011281d7000040580801c010f80a7000040580c0044219c0a7000040583c004420740a7000040a82601c011080a7000040580801c27190847001b301016020070040a7000040580801c019900a70014b0101602007028647000040580826c013e00a70000402180004421300a7000040596601c2b1280a7
  | 7, 7, 5 => 0xd05808030011080a70000405a350044219c0a70000439c0801c0109c8470001602007054011140a7000040588001c8f1082d7000000582601c01108306000110580801c01114207000041481b01c011080a70001124816020240044270000801c01130200288470001101016020070055770000405a2901c011082d70000405802004420282d700004020070044c029e1700004058080086002884700004058071ac4219c0a7
  | 7, 7, 6 => 0x405808284011280a7000040580801c8f02884700016020011081d0800a700004058080044530c0a70000405808008471080a70000405abb01c011080a7000042c0081a8421800a7000040580863c011080a7000040a80801c471080a70001602024004420c01370000405808008500286470000405808064011380a7000040580801c011280570000405843008010282d7000040580801eba0040a7000040580714c190040a7
  | 7, 7, 7 => 0x1c701016020070040a7000b20583a01c421800a70009a0580801ce51280a70000413416020072f80a7000040580801c0b1800a70000405843008010ac0a7000040598901c011082d70000405808310011140a7000040580200467028847000110109606c07004427000040580800442af0137000160200732c011080a70000405808008014080a70022e0580801c011080a70000405807128670286470004f02408004420740a7
  | 7, 7, 8 => 0x42c06a0044219c0a700004058070663219c0a7000040581b01c01108007000040580801c42afc0a70001602007005130800a7000cf0580801c011080a700004020071fc42130647000110100801c011284c7000110101602007590017000040f007004421300a7000040580801ccc108277000040203801c8f1080a7000165083a01c011080a70000405808088011140a700004af816020070044270000405abd01c011080a7
  | 7, 7, 9 => 0x40a80801c421800a70000405ac2008011080a700004058080080110800700004058080e8070500a70001101016598070ac427000040580801c4209c647000040580801c01b040a70000405853004420740a700016020015281d0800a7000041ec0801c4209c6470000405808b00011080a700004058070052319c0a7000160200705401108137000040580801c781800a70000405808008424ac0a7000110101604007004427
  | 7, 7, 10 => 0x436816008011080a70000405ac901c011080a7000af0101602007b2042700016022c700442b180a7000040580810c021800a70000439c0801c011082770000402002064011300a7002c50240801c011080a70000801c011084c0800a700092058080044245c0a7000870580801ce51080a7000040580702c0119c0a70000405808144011080a7000040580801c01b100a70000405808008421800a7000040580200442b0c0a7
  | 7, 7, 11 => 0x40a8070044219c0a7000040580801c019c80a70000405802004b91080a70000405acd0044219c0a7002cc0580801c011080a70000439c0811801108277000040580800442b2c0a700004058070047819c0a700004058080080102858700004058020044230c0a70001602007128600800a700004058085b84202864700004058081f4010740a7000040580714c0144c0a70014b0580801c010800a7000160200739442b280a7
  | 7, 7, 12 => 0x40580801c6b1280a70000439c16020070500a7000040580800442b440a70000405808b40011080a70000405808030011280a70000402007004422d40a7000110101601c4219c64700004058070043f19c0a7000163340801c010288470001101016020a1004427000040588001c011402d70000405808228011140a7000040580801c01b3c0a7000040580700442b380a70000405808004f80740a700004058020044219c0a7
  | 7, 7, 13 => 0x112681602007394427000040580801c19005be70000d05808008011080a7000040580801c500291570001101016020072f8017000000103801c011082d6000040580801ed20040a700004058430080119c0a7000040580801c010e48870000413409020070640a7000040580801c4218039700004020011084e1300a700004058020044202a7770001602002004500800a70000401c53004421300a70000801c015284c0800a7
  | 7, 7, 14 => 0x1260583a01c011080a7000040580801c331400a70000001016020140740a600004058082388f1080a7000160202e01c190040a70001601c01128670800a70000405808518070040a7000040580801c019280a70000405807924011080a7000160e80700442b500a7000040581001c011f80a7000041980801c011400a70000405ad3008011080a7000040580801c421a4647000040592201c011082d70000405808140600740a7
  | 7, 7, 15 => 0x4020071b0011400a7000040580801c6d0040a70000405ada01c011080a7000040581b01c190ac0a70004f0200700442b640a7000040203801c011400a700004020071f4011300a7000040200700442b600a70000405826088011080a70000405808005390740a7000040200700442b5c277000040588501c011400a7000040580801c01b580a7000040580801c140c40a7000040583c01c011082770000405ad501c011080a7
  | 7, 8, 0 => 0x405808088471080a700004059b7004420740a70000405808008190ac0a7000000583a01c0110839600004058086b94e1080a70000402007004f81300a700004058011401d19c0a700016020d105401108137000040587a01c420286470000405808a40011081370001101016020070045d700004058070044219c3970000405808344070500a7000040583a008011140a7000040585b01c011080a7000041240801c01028847
  | 7, 8, 1 => 0x4058d7020070500a7000163340801c011080a7000160202e004420740a7000160240801c060040a70001602007054421800a7000040200700442b700a7000040580801c0a191e17000110580801c421802070000402007140601300a70000425816008011740a7000042c0081a8011280a70001101016020070050d7000af044040580801c5070000405808b6c011080a7000040580801c011f8057000040582601c011140a7
  | 7, 8, 2 => 0x402007005391300a7000160216e004420800a700004058081086030c0a700004134160200702c0a7000b20583a01c011280a7000040580801c471140a7000040580801ee10040a7002e00101602007004427000040200700442b7c0a7000041980801c8d1080a7000040580806c070500a7000040580801c8d02884700016020070800a190847000040580700442b780a700004058080041db740a7000000100801c141300a6
  | 7, 8, 3 => 0x4058070044205c0a7000040583c01ccc1080a70000401c01140671300a70000405808118011400a7000040580801c019600a7001e901016008011080a70000405808310421800a70009a0580801c060040a7000040580801c0110ae47000163340801c01b8c0a70001633408118011080a70001101016020071ac427000040580801d281800a7000040580853d4e1400a700004022e201c011080a700011010160200c004427
  | 7, 8, 4 => 0x4020070044c029bd70000405808ba4011080a7000040580801c7d0ac0a7000040580800c070040a7000040a80801c011280a70000405808070011080a70000405ae801c011080a7000040580800801a580a7000041240801c011080a7000160200700420b9c0a7000040580834401114137002e605807004429c40a70000405808088421800a70001601c150044219c0a7000040580801c01b940a700011058070044219c207
  | 7, 8, 5 => 0xda0240801c011080a700004bac0801c011080a7000080b807004421300a7000110101602002004847000af010160200702884700004058070052819c0a7000040580801c01108187000047b416020070040a7000040241001c011080a7000040581001ce51080a70000413416020070fc0a70000405808238011400a70000405801108c319c0a7000110101602007128647000040583c01c420286470000405aea008011080a7
  | 7, 8, 6 => 0x4f0240801c42028647000161e807004420800a700016020071082002864700011010b00206a004427000040580801c14028307000040580801c01028f7700004058220044219c0a7000040580801e880040a7000040580801c4208cbc70011e01016020420740a7000bb010160200700442700016020c501c011080a70001602007330420800a700004058c40044219c0a7000040580700442bb00a7000040580801c01114007
  | 7, 8, 7 => 0x4d02007168420800a7000112c8160e80700442700004058082280110800700011010160200702c01700004058081081dbbc0a70000405aee01c011080a7000040580801c01128397000040240801c01108057000040580801ce510805700004058d7008011140a70000405808030011f80a700004058080081902864700011010160200700523700004020014a01d1300a7002a205808008011080a7000040580801c0110aed7
  | 7, 8, 8 => 0xd0580801c011140a7000040580801c480288470000405808005470740a700004020071b001bcc0a7000040580801ef20040a7000040582601c471080a7000040580836c070640a7000040580801c019940a70009205808090011400a7000040580801c01bc40a7000160200782801108307000160200700420029e170000405af001c011080a7000040c80801c190040a70000405808228421800a70001602007004423240a7
  | 7, 8, 9 => 0xaf01016020071080a700004020011141d1300a7000110102a02007004427000041980826c011080a70000405808008012040a7000040580801c01a640a7000040a80801c012040a7000040580826c01028847000040580801c01a600a700004058081084e0286470000405af5214070040a7000040580714c420286470001602007528200286470001101016020070047870011e0100801c421300a70000405808bd0011080a7
  | 7, 8, 10 => 0x40580800442beefa7000040580801c0104c587000040580801c42be40a7000040588a0044219c0a70009212408090011080a7000042581b01c011400a70001101016020070043f70001e0580801c01028847000165e40700442be00a7000040580801c012880a7000040580700801108007000110101602007006f770000405af601c011080a700004058c1020070500a700011010160200200442700004058085cc070040a7
  | 7, 8, 11 => 0x40580801c01bf80a7000040580801c6a0500a70001602007054011280a70000405808018010740a700016020071fc42080647000110580801c01128207000160f007004420800a7000040580801c7d028647000040583a008421800a70001e0580801c331080a7000040580801c01bf40a7000000101b01c0110800600011010160204300801700004058080fc1d028647000044c01b01c011080a7000110101602007006fc7
  | 7, 8, 12 => 0x40580801c01c140a7000040580801c019b00a7000090200700442c100a700004058080044a30c0a7000040596601c2b1400a70000402007005471300a700004058089ac011080a70000405808c0c011080a7000040580801c01c080a7000040580801cf80286470000405808c04011080a70000405808c00011080a70000405808254010740a7000040582601c421800a7000040581001c011400a70000405aff01c590040a7
  | 7, 8, 13 => 0x1602002064010800a700004058081d0011080a7000040204600442028277000167c40801c190040a700004020070044256b0870001101016020011401d70000405808310011280a700011010160224e004427000040588001c190042d7000040580801c8f4340a70000405808bd4070040a7000040580801e6d0040a70000001016040070640a60000405808a1c011080a700307c181602007004427000040580801c120040a7
  | 7, 8, 14 => 0x41980801c190040a7000040580826c011080a7000040580700442c280a700004020070fc4c0286470000405808064600740a7000040580801d021800a70000405808088011280a7000040580801c190291570000402408030011080a70000405808030e51080a70000405808009830040a700004020021084c028647000040580801c0108c8470000405808050010740a7000040580801c0110b0970000405810070011080a7
  | 7, 8, 15 => 0x160201500442028137000040580801c011400570000405808008011f80a70000405808c2c011080a7000040580718067028847000040580801d39028647
  | 8, 0, 0 => 0x40580801f0f0044202a0002c81602007004420800a8000040580801c011080ac3a00001016c340801c011080a8000040580801c011087c02a000010e70580801c010288480009a01016020070044502a0000101602007a7c011080a80000402007005281084c02a000010160230c01c011080a8000040580801c0110a7002a0000580801c010ac420800a80000405809020070044502a0000101601c011081d19c0a800000078160200700442029c000101602002004421380a8
  | 8, 0, 1 => 0x41ec16020071080a19200001016020070fc4202864800004058087b8020044202a0000101602007238011080a8000000101601c4218067029c0001016020d101c0102884800000010160200706401029c00000040580801c01108237000040580801c460044202a000010160203a01c011080a80000405966020071080a19200001016021f7004420740a80000001016020010740a211c00010160214f01d4e1080a8000040580801c191640102a00013c040580801c011400a8
  | 8, 0, 2 => 0x40580801c011684a02a000000110101602007004457000000100801c011300a211c000101602007004451800a8000040580801c950044202a0000101635c0801c0102884800016020070044219c2002a00001016021ae01c011080a8000040580801c540044202a00001008344071b0011080a8000040580801c060044202a000010160200200442028278000040580801c0110a7102a00001016020070904202864800004058080b8070044202a0000104d05808008011080a8
  | 8, 0, 3 => 0x40598b020070640102a00001016020070044a0740a8000b20101602007004f802a0000101602007064010281380000405b10020070044202a0000000405808004420740a70000439c16020460044202a0000580801c0110820028648000040200700442131d302a0002c4040580801c011280a8000040580806c070040a2120007f81602007004420800a80000413416020071684202a0000101602007005341080a800004021f701c011084c02a000010e70580801c011080a8
  | 8, 0, 4 => 0x405807064011086702a000010160231301c011080a8000af01016020070044202a0002c8160203a01c011080a8000040580801c0110ad702a00001016020070640102858800092010160206a0044202a0000596602007004420800a8001a901016020070044202a000010b00580801c420286480000405808344070044202a0002481602007090011080a8000040580801c191086002a000010160214f01c011400a8000040580801c01c484202a0000101602007007111080a8
  | 8, 0, 5 => 0x10160200712860029c00044b101016020070044280004f05809020070044202a000010160200700442c540a8000b101016020070048102a000044040580801c011684280000052c040580801c01029c000101662c08004420740a80000405809020071086002a000010160201b01c011080a80000405880020070044502a00001016020070040a0c0848000000100801c011084c029c0001016020011081d02813800004c5016020070044202a0000101635c0801c011080a8
  | 8, 0, 6 => 0x40580801c011095a02a00026804058070044219c0a8000040580801c7f0054702a0000118b02007004421300a80001101016020070045002a00000004058070044a19c0a70000402007004421300a04e000010160200700442029018000040580901c011086702a0000101602007280011080a800000010160200200450029c00044040580801c011081d8000040580801c011080a75a000268040580801c421800a8000040580801c0110a4602a0000580801c24004420800a8
  | 8, 0, 7 => 0x40580810c070044202a0002480405808008011080a8000040580801c011140a09e000011490580801c421800a80000405aab020070044202a0000101602007c60011080a80000413416020070044502a00001016c5c0801c011080a8000040580801c6a0040a2120000101602007004420295e8000b00580801c011082002a000010160206a0054e1080a8000040580801c011080a0c2000010085d807004421300a8000040580801c0110b1602a00001016020a101c011080a8
  | 8, 0, 8 => 0x405807004421806702a0000101602007c64011080a80000405808008011084c02a00001016020070054a1080a8000045241601c011086702a000010160228301c011080a8000040580801c0110aa302a00000004058085b8011080a70004f01016020070640102a0000104d0580801c191080a800004058087dc071080a192000a900405808004420740a800000010160200702864211c000101620007004420282d8000040580801c0110a9102a000000110101602007108607
  | 8, 0, 9 => 0xaf044040580801c4202a0000101602002004e51080a800000010160200733042029c00010960580801c331080a8000040580801c0110a7802a000010160240801c011280a80000425816020070040a2120000101602007030011080a8000040580801c6a0044202a0000101602002004420800a8000040580801dfb1086002a00001016020077ec424ac0a8002b901016020070044202a000010160200700442c680a80017d01016020070044202a000000110101601c01108677
  | 8, 0, 10 => 0x104d0200716842029c00044040580801c19004428000040580801c7f0040a2120000101602007008010288480000405808008015384202a000011fa0580801c011080a80000405807005fb1086702a00001016020070071b1080a800011013060580801c0110a000268040580801c011280a800000010161e80700442029c00000040580801c42028647000040598b0216e0044202a000010162000801c421800a8000040580801c01108300b600013c0405808004420740a8
  | 8, 0, 11 => 0x425816020070044202a0000101602007a04011080a8002c501016020070044202a00013c0402007004421300a8000040580801c010282d212000010870580801c011080a8000040580801d640044202a0000120602007004421300a8000042c00801c6a0044202a000058087dc07004420800a8000000580801c010800a211c0001016200070044219c0a8000040580801ce00044202a000010160206801c011080a8000040580853c070640102a000000040580801c01029e17
  | 8, 0, 12 => 0x405808344071ac4202a0000001101016020070044a700000010160f00700442029c000104d0580801c421800a8000040580801c011286002a0000101602007005281300a8000040580801c010ac0a2120000101662c0801c4202864800011010160240801c0110a000010162900801c011080a800004c7816020070044202a00001016020070044202b1d8000040580801c42028131920008c0110101602007004428000040580801c0110aca02a0000131c0580801c011080a8
  | 8, 0, 13 => 0x10160200206401029c000004f0240801c011080a70031f01016020070044202a0000001602007004420800a7000040580810c070080102a000010160203a008011080a8000b201066020070044202a0002c8040580801c01028848000040580801c7f0044202a000248040580801c011140a800011268040580801c0110a0000101602007008011080a8000040580801c421800a09e000010160214f004420740a80030701016020070044202a000000040580801c7f108647
  | 8, 0, 14 => 0x4058086b8020044202a0000100853c07004421300a80014b044040580801c0110a000010e70580801c011e00a800011010168bc0801c0110a0001340d0580801c011080a80001101016020070640102a0002c4040580801c011400a800004058070044219c0a09e0000101602007004451300a8000040580801c011685002a00001016c800801c011080a8000040580801c011080a0b600001016020072f8011080a8000041341601c011086702a000010160202601c011080a8
  | 8, 0, 15 => 0x40580801c013944502a0000580801c0110820028138000110101602007004421820000580801c24004420283080001101016020075f00110a000010160232101c011080a80000405880020070044a02a0000101602007004670288480000001016020011084e029c00044045241602007004428000040580801c011142002a000010e705808008011080a8000000101601c5300442029c002480405808090011080a8000000580801c0152820029c000101602007004500740a8
  | 8, 1, 0 => 0x405966020070040a21200001016bfc0801c011080a8000040580801c011080a0160000101602007007221080a8000040580801c0110ac302a0000580801c01108207200a80000405808344020044202a00001016b080801c011080a8000040580801c015384502a0000440405808004420740a80000001016020071f401029c000101602007004428640a80001662c0801c011082002a00001016020070040a190848000040580801c0110abc02a0002c8040580801c011080a8
  | 8, 1, 1 => 0x40580801c011080a9de0000440402007004421300a80000413416020070044a02a00013c040580801c42028648000040580801cc40044202a00001016020070044219c0a8000040580806c020044202a000248040580801c014080a80000001008008011084c029c000101635c08008011080a800000000040580801c1402980001016020070044230c0a8000110101602007005fb10a00001016020070044298c0a800000010160200714060029c00010da0580801c011080a8
  | 8, 1, 2 => 0x9a01016020073944202a000248040580801c421800a800004058080e0070044202a0000101602007004428380a80000405808580011081d02a000c90040580801c011080a8000040580801c421832302a0000101602007338011080a80014b044040580801c0102a0000101602007090010288480000405ad3020070044202a00000004058070045019c0a70000405866020070044202a00001016020070044a02827800011010162000801c0110a0000101602007088011080a8
  | 8, 1, 3 => 0x40580801c8a0044202a00024804058070044219c0a80000405808a40070044202a000010160200700442c980a80000425816020070045d02a0000101602007108601300a80000405808008011080a0c2000010160200700442029c180000405966020070044202a000010165700801c011080a8000040580801c011080a3d2000010160203a01c011140a8000040580801c0b0044202a000c94040580801c011080a800000058080b80700442029c0001016020071b0011080a8
  | 8, 1, 4 => 0x1101016020070044209e000010160214f01c420286480000439c16020070044502a0000101602007108600800a8000040580801c240044202a000010160200700442c100a8000040580810c020044202a0000440413416020070044280000405808004420755f02a0000107b0580801c011080a80000405b29020071080a19200001016020070043f1080a80000405b28020070044202a000010160232701c011080a8000042c016020070040a2120000580834407054011080a8
  | 8, 1, 5 => 0x9a01016020070045002a0000101601c013944219c0a800004058081a8020044202a0000100801c011084c5d40a80000405808954070044202a00001016020d101c011140a800004058070044219c2002a000010160240801c011400a8000000100801c014a04c029c00010160e807008011080a80000405aea020070044202a0000000405808004450740a70004f0580801c011082002a0000101601c01108671300a800000478040580801c42029c007a4040580801c011080a8
  | 8, 1, 6 => 0x1016020070fc0a191c00011fa05808008011080a80000001016020021080a191c00cb4040580801c011080a8000040580806c070044502a0000101602007064010740a800004058070054e1086702a0000000402007004451300a700004058d7020070044502a000cb0040580801c011080a80000413416020070047e02a000010160200700442cac0a8000042c016020070044202a000010160232a01c011080a8000040583a01c011080a0b60002c4040580801c190040a8
  | 8, 1, 7 => 0x42581606c070044202a0002c40405808004420740a800004058078c8011086702a000000040580801c950040a7000160214f01c011082002a0000101602001168420740a8000040580801c19004a202a000010162000801c8f1080a80000405808284011086702a0002c8040583a01c011080a800000010160200701801029c00044040580801c420286480009201016020070044a02a0000100801d58004421300a800004058088a4070044202a00001016020d101c01108138
  | 8, 1, 8 => 0x40580801c011282002a00001016020070044502830800004058d701c020044202a00001016cb80801c011080a8000040580801c011080a0e6000010160240801c01a680a800000010160200706460029c00000040580801c140040a70004f01016020070053902a000010160218901c011080a8000040580801c011284c02a0000109605808008011080a800000044040580801c01141c00010160203a01c421800a8000040580801c011406002a0000101602007005281080a8
  | 8, 1, 9 => 0x58080080110820029c00044920101602007004428000040240801c011080a09e0000100801c011081d1300a80000405808cbc070044202a0000101606c07004420282d8000000101620007004420b5c0000004058070640119c0a70000439c16020071086002a0000104d0240801c011080a80000413416020073944202a0000101602007004e51280a800004058080087f0044202a000010160e8070044219c0a8000b10100801c011084c02a0000100801c01168421300a8
  | 8, 1, 10 => 0x40580801c01109af02a000000040588501c011080a70000405880020070045002a000000040580801c331080a7000110580801c011082002a0000101606c070042b1080a8000040580801c01109f402a00001016020070044274c0a800004058070044219e7102a000013300580801c011080a8000040580801c011083004e000000041980801c011080a70000405808008011080a0b60000000405808108600740a7000040580801c015384a02a000000040580801c42029157
  | 8, 1, 11 => 0x11010160200700442082000000af044040580801c4270033301016020070044202a00015c040580801c011080a800000010160044207467029c0001016020071a8011140a80000405808cc8070044202a00000004020071b0011080a70000405922020070044202a00001016020020042b1080a80033101016020070044202a000000040203801c011080a70000405808344071086002a000044040580801c011084c80000439c1601c011086702a000158040580801c011080a8
  | 8, 1, 12 => 0x4058d701c011086702a000011200580801c011080a800000010160204301c01029c00044040580801c0153842800004cd016020070044202a000000040580853d4e1080a7000110101602007004e510a000000040580801c4502864700004058d101c011086702a000010160201b01c421800a8000040580801c01028132120000000402007108601300a700004058d7020071086002a0000101602007054011080a8000040580801c590044202a0002c80405808008011080a8
  | 8, 1, 13 => 0x10160208e00442029c000000413416020070640a7000040580801c0102830186000010160200700450028278000040580801c011094002a0002c8040580801c011083980000405808064011081d02a0000580801c011082002a6f8000044c416020070640102a0000101606c070044219c0a80000405809020070640102a0000104d0580801c011400a8000040580801c014ec4202a0000000401c01108671300a700000010160204600442029c00010160203a01c011280a8
  | 8, 1, 14 => 0x4cdc16020070044202a0000101602002338011080a80000405808008011080a1920000100801c011084c5100a8000040580801c011080a04e0000101602007108600283080000405808004420740abea000013360580801c011080a8000040580801c011091f02a0000126705808004420740a8001fe01016020020044202a000268040580801c190040a80000001016020070054a029c000101602007cd4011080a80000405808008011086702a000010960580801c011140a8
  | 8, 1, 15 => 0x4058070044219c0a0c200001016284070044219c0a8000040580801c0110a5d02a00000004058080044a0740a7000040580801c01109c802a00001016020db01c011080a8000b101016020071080a1920000100801c19004421300a8000040580801c7f0044502a00001016ce00801c011080a8000042c0160206a0044202a0000101602007008011140a800004258160208a0044202a000010160217601c011080a80000405809020011081d02a000010e70580801c011280a8
  | 8, 2, 0 => 0x405953020070044202a0000101602007ce8011080a8000042581601c020044202a00001016020d101c011280a8000040580801c011140a0b6000010160233901c011080a800011010160203a01c0110a000011490580801c190040a8000040580801c420740a1920000001602007004450800a70009a01016020011081d02a00094c040580801c011080a800000248160202400442029c000101659808008011080a8000040580801c011080a162000010160200200442028f48
  | 8, 2, 1 => 0x405808004420766602a0002680402007004421300a800000010160400700442029c0001016020070073b1080a8000040580806c070044a02a00000004020070044a1300a700000010160200759001029c000101635c0801c011280a8000040580801c6a1086002a0000101602024008011080a8000040580801c010ac4502a000010160a80801c011080a8000040240801c011084c02a000010160200710860c680a8000000109606c0700442029c00000110101602007064017
  | 8, 2, 2 => 0x40580801c011080a0020000101601c6a0044219c0a800000044040580800442075c0001016cf00801c011080a8002a401016020070044202a0000101602001108600740a8000040580801c19005fb02a0000101602007004420291580000405808584070044202a00001016020070642b1080a80000001016598070ac42029c000114905808004420740a80000405808344011080a04e00013c040580801c01028848000b201016020070044502a0000440439c1602007004428
  | 8, 2, 3 => 0x1602007004420742002a0000000405807108670286470000405807008010ac4202a0000000405808284011080a7000040580801c01cf84202a000044040580801c01b20428000040580801c0110ad902a000010162000801c190040a80001101016020d101c0110a000010b005808008011080a800000010160200700442015c002c41602007004420800a80000405807004429e06702a000cf4040580801c011080a800016020070045a1082002a0000101601c02004420282d8
  | 8, 2, 4 => 0x44040200700442131c00010160216d01c011080a8000110101635c0801c0110a0000100801c01108601300a80000405808005fb1081d02a0002bc11010160200700442800000268160200739442029c000101602007a08011080a8000040580801c011146702a000000040580801cbe0040a70000425816020071086002a00001016020070044a028308000042581602007004420020000114902007004421300a80033f01016020070044202a000248040580801c011400a8
  | 8, 2, 5 => 0x405808d08070044202a00001096058070044219c0a8000040580801d700044202a000010160214f01c010288480000405880020011081d02a0000101602007004501300a80000052c110101602007005c00248041240801c011080a80000405966020c40044202a0000101602007004450286480000405954020070044202a00013c040580801c011080a800011010160201b01c0110a000010160200700442d040a80000405808d00070044202a000010168180801c011080a8
  | 8, 2, 6 => 0x405808d0c070044202a000010160200706401028278000040580801c421800a0b60000101602007004e51400a80000402007004421313a02a0000100801c017ec421300a80000413416020070640102a0000001602007108600800a70000403416020070044202a000010165980801c011140a8000040580801c191080a1920000101653c8501c011080a8000040580801c011402002a0000597902007004420800a8000040580801c7f1086002a0000101602007008421800a8
  | 8, 2, 7 => 0x1016020071280a191c00010160214f01c011080a800004058070044219c0a0b60000101602007004425480a80000405809020071080a19200001016ca40801c011080a8000040580801c240044502a0000001601c01108670800a7000040580801c015385002a0000108002007004421300a8000110101602007004420c200001016020071a8011280a80000001016020071ac42029c000101601c7f0044219c0a800000010160200c00442029c000101601c020044219c0a8
  | 8, 2, 8 => 0x4d1c16020070044202a000000042c0081a8011080a700011010160228301c0110a000044040580801c010288480034601016020070044202a000010160206a0044202813800004058070042b1086702a000d14040580801c011080a80009a01016020071080a19200001016020011081d0282780000405942020070044202a00001016021f7008011080a80000001016020020040a211c00013440580801c011080a8000b201016020071086002a0000104d05808004420740a8
  | 8, 2, 9 => 0x402007004421300a09e0000134a0580801c011080a80000405b49020070044202a0000104d02007004421300a80009201016020071204202a000044040580801c6a004428000040580801d830044202a000000b20583a01c011080a700000010160200702c01029c000580801c19004420800a80000425816020070044a02a000010b00580801c011140a80000405b48020070044202a0002c804058070044219c0a80017d044040580801c0110a000248160240801c011080a8
  | 8, 2, 10 => 0x10160204300801029c000580902007004420800a8000040580801c0110b4b02a00001016020071fc011280a800000044040580801c42191c000101602007008011280a80000001016020070043f029c00010090201b01c011080a800000010160200200442029c00000040a80801c011080a7010160240801c020044202a400011490580801c42028648001fe01016020071086002a000010160218101c011080a800004058080e8070045002a00001016020071086019c0a8
  | 8, 2, 11 => 0x405966020071086002a0000101601c011086702864800004ab016020070044202a000010e70580801c011400a80009a0580801c011082002a00001016020070044202a45800004058070044219c0a9de00001016020070044a0282d8000160240801c013944202a0007f804058070044219c0a80000414816020070044202a00000016020070044a0800a7000e7058cd020070044202a000498040580801c011080a80001101016020070044202a000010160200700442b500a8
  | 8, 2, 12 => 0xb201016020070044a02a0000101602007090421800a8000040596601c011086702a00001016020d101c011400a8002e601016020070044202a00001016020070074d1080a8000040598b020020044202a00001016020070042b1280a80009201016020070640102a00001016020077ec420286480000001016020011401d029c000101602002004420281380009201016020070044208e000044042581602007004428000000101602007004420e5c000101602007d30011080a8
  | 8, 2, 13 => 0x9201016020011081d02a000000110580801c011082070000405b4f020070044202a0000000402007004501300a70001602007004421802002a0000101635c0801c011400a8000040580801c011080a9be0002c4160200700442028308001490580801c011082002a0000101602007580011080a80001101016020071fc0110a000044040580801c02004428000040580801c190044c02a000c1c1101016020070044280000405880020071080a192000d38040580801c011080a8
  | 8, 2, 14 => 0xb10101602007004420c200001016020070040a09cfc80000405808004420744c02a000010b00580801c421800a800016024080e8070044202a0000000405808310011080a70000402007004421300ac22000000040580801c014a00a7000000101602001108c3029c00044040580801c011082d80000405807090011086702a000774040580801c011080a8000040580801c190042002a0000001602007054011080a700004058086d4070044202a000010160201b01c011400a8
  | 8, 2, 15 => 0x405808004420742002a000010160220401c011080a8000112c8040580801c0110a0002480402007004421300a80000413416020071080a19200001016020070044a0286480001602007005fb1082002a000010160200726c011080a8000040240801c6a0044202a000010160200700442029c28000040580801c011097502a0000000405808088011080a7000040580801f500044202a00001016020070044a19c0a80001101016020070042b10a0000580801c0110820b180a8
  | 8, 3, 0 => 0x10160208a00442029c000101602002a08011080a8000040580801c010740a2120000101602001538420740a8000040580801d580044202a000010165980801c011280a80000473416020070044202a0002c4040580801c010288480000439c0801c011080a09e00001016020070045a028848000162000801c011082002a0000101602001394420740a8000040580801c011400a0c2000010b0058070044219c0a800004059ca020070044202a00001016020071080a09c648
  | 8, 3, 1 => 0x4020070054e1084c02a0007500402007004421300a800011010160200700442192000010160203a01c190040a8000040580801c240044a02a0000100801c01394421300a8000040580800442bec1d02a00005808b1c07004420800a8000117f8040580801c0110a0000101602007004450281380001101016020070044219e00013c0405808008011080a8000040580801c01d484202a0000100801c011084c0800a8000040580801c01d444202a0000101602007004426580a8
  | 8, 3, 2 => 0x40580801c190180102a00004404059660200700442800004058087dc071086002a000000040580801c60028847000040598b021f701c0102a0000101602007004426680a80001602007004420800a09e000000040582601c011080a700004058081e8070044202a000011f90580801c011080a80004d0580801c011082002a0000100806c0700442028278000040580801c011080ad4e0002c4040580801c011080a8000040580801c6a0045002a000000040583a008011080a7
  | 8, 3, 3 => 0x1101016020070900110a000010160214f008011080a800004059f701c011086702a000000040580700467028847000040580801c01108a202a0000000405808064010740a700000010160200711c42029c00010160200700442d500a80000405808780070044202a000010b00580801c011280a800004058080e8011081d02a000000040580801c500286470000439c16020070640102a000010160202400442028138000040580801c191500102a0000101602007004420740a8
  | 8, 3, 4 => 0x9201016020071080a192000010080e807004421300a800004058080f0070044202a000000040580801c0110800700016200080b8070044202a000011300580801c011080a80000439c16020011081d02a0006a4040580801c190040a80000001016020071092b029c00010960580801c011400a80000405979020070044202a000058090200700442028308001e9044040580801c0110a00001016020d101c190040a800004058cd020070044202a000000040580834401108137
  | 8, 3, 5 => 0x405808344011081d02a000044042c01602007004428000040580801c7f0045002a00001016020071084c028648000000101635c0200442029c00010167cc0801c011080a8000040580801c020045002a000000040580801c010285870000405808007111081d02a000010160201b01c190040a8000040580801c0110b5502a0000000402007064011300a700004058d7020070640102a0007241602007004420800a800000010160200710860029c00248040587a01c011080a8
  | 8, 3, 6 => 0x4020071a8011080a09e00000004020011081d1300a700004058d7020011081d02a0000101662c0801c421800a80000405808344070051302a000010160200710820028648000040580801c011400a0b600001016020071086002813800000034160200700442029c0013c040580801c011140a8000044801601c011086702a000010e702007004421300a8000000580801c0114020029c0001016020070044245c0a800004d5816020070044202a00000004058070044219c0a7
  | 8, 3, 7 => 0x9a01016020070040a212000000040580801c190ac0a700004058070044219c0a04e0000100834407004421300a8000040580801c190040a0c2000013060580801c011080a800004058070044219d1f02a00001016020070044202b578000040580801c010ac5002a00001016020070044238c0a8000040580801c011094402a0004980405808008011080a80000405809020070040a212000010160201b004420740a80001101016020020044202a000010160200714c011080a8
  | 8, 3, 8 => 0x44c416020070044202a000010160214f01c011140a80000405809020070044202a000010e70580801c011082780000405808004420740a0c20008c0040580801c011080a80001602007004421302002a00001016020070044202afa8000040201b01c011084c02a000010d702007004421300a80000499c16020070044202a00001016020075b8011080a8000b201016020070045002a0002481602007004420800a8000040598b01c011086702a000010280580801c011080a8
  | 8, 3, 9 => 0x4058080e8071080a1920000101602007004500286480009607816020070044202a0000580801c01394420800a8000dc01016020070044202a00004404058087dc07004428000b201016020072344202a0000001101016020070048470009a01016020070044202a00001016020071a8190040a8000040580801c011800a21200001016020070045019c0a8000040580801c421800a456000d60040580801c011080a80000405aab020011081d02a0000580801c0110820be00a8
  | 8, 3, 10 => 0x40580801c01d684202a000010165980801c011400a800004058081a8011081d02a00052c040580801c011080a80000405b59020070044202a000010e70580801ccc1080a80000405a2f020070044202a00001016020070044a028138000040580801e0a0044202a00001016020070044202823800016020070054e1082002a000000040580801c190286470000402007004421300a0c200001016020011081da8c0a80000407816020070044202a0000100801c011095a1300a8
  | 8, 3, 11 => 0x9a01016020070055702a0000580801e9f004420800a8000040580801c01108ec02a00000004058081081d0286470001602007004429c02002a000010162000801c010288480001101016020070044502a000010960580801c190040a800000044040580801c01109c000101602007a04190040a8000040580801d7c0044202a00000004058a10044219c0a70000439c16020071080a1920000000405808008011140a70004f01016020071086002a0000101602007004429980a8
  | 8, 3, 12 => 0x425816020011081d02a000044040580801c011081380011a01016020070044202a000058080e807004420800a8000b2010160209b0044202a00001016020070647f0040a8000040580801c020640102a000010161240801c011080a8000048e016020070044202a0000100801c6a004421300a8000040580801c0110ac602a00001016020d101c4202864800004200080e0070044202a00013c04058070044219c0a800000010960580200442029c000101602007090011400a8
  | 8, 3, 13 => 0x405880020070044202a0002c40405808008011080a8000b10102a020070044202a00001016020020045a1080a8000040580801c190040a0b60000101602007004420293680000405808d70070044202a000010160201b01c420286480000439c160f0070044202a000044040598b0200700442800000010160200760c01029c0000004020071084c02864700004058d7020071080a1920000001602007064010800a70000405808c4c071080a19200001016020070075b1080a8
  | 8, 3, 14 => 0x4058800208e0044202a00000004058020042b1080a7000042580801c011084c02a0000101601c01108675480a800004058081fc011081d02a00039c1602007004420800a80035d01016020070044202a0000101602002004420740a8000040580801c01028272120000000405802004420282d7000002c41602007004420c1c000104d0580801c01028848000040580853c071086002a0000101602007004421380a80001602007004420829e02a000010b00580801c011400a8
  | 8, 3, 15 => 0x10160200710827191c0001016020077b8011080a800004020071fc011084c02a0000100801c02004421300a800004058080042b1081d02a00013c040580801c011280a8000040580801c42028301920000580834407004420800a800004058070044219d9002a000d78040580801c011080a80000405808b1c070044202a00001016020011081d0282d8000b201016020070640102a0000101653c070044219c0a800000010160200718123029c0000016020011081d0800a7
  | 8, 4, 0 => 0x40580801c190046702a000044040580801c421800a80000402007004421300a0b600001016020070044202a37800004058d101c530044202a0000000439c0801c01108277000160201b01c011082002a0002c80405808004420740a80000405b60020070044202a0000000801c011084c0800a70001635c0801c011082002a00001016020070044202827800000010160200210860029c00010160200700442d7c0a80000413416020070044202a00001016bfc0801c190040a8
  | 8, 4, 1 => 0x40580801c1902c0102a0000444f0101602007004428000b101016020220044202a0002c80402007004421300a8000040580800442074c302a00001016020071a842028648000040580801c011080ad8600004404058070044219c0a80000405808214070044202a0000101602002006681080a800004020070042b1084c02a00000004058020044219c0a7000040580822c070044202a000000040580801c8f1080a7001fe01016020070640102a000010162000801c011082d8
  | 8, 4, 2 => 0x2e60101601c011086702a00001016d880801c011080a800004058070074d1086702a0000101602002064011080a8000b101016020070044502a000010160217701c011080a80000405808004420740a19200001016020070045a1140a80000472416020070044202a0000580801c0110820028308001fe01016020011081d02a000010160214f01c011280a8000045c416020070044202a000010165980801c190040a80000405808004420746702a000010160200700442028698
  | 8, 4, 3 => 0x40580801c011080ac220000101602408008011080a80000413416040070044202a0000100801c011084c028648000040580801c011300a212000010960580801c4202864800016020070054a1082002a0007f80402007004421300a80000405966020011081d02a0000100801c01108671300a800000058cd0200700442029c000101602007090190040a80009201016020070040a2120000101602007004450740a800004058fa020070044202a00001016020070044209c2d8
  | 8, 4, 4 => 0x40580801c7f1080a192000000040580801c451800a70001101016020070044a02a000010160200700442c8c0a8000040580801c021080a192000010b00580801c190040a8000040580801c010800a2120002680405808008011080a80000405808090011081d02a000d8c040580801c011080a800016020071a8011082002a000044040580853c070044280000405808954070640102a0000000405808008011280a70000405a4b020070044202a000000041240801c011080a7
  | 8, 4, 5 => 0x40580801c420282d192000d9c040580801c011080a80031f01016020071080a192000000040580801c8d1080a7000000580801c420800a191c002c4040582601c011080a8000040580801c013940a212000248040580801c011080a8000041341602007004420160000101602007004500281380000405880020070050d02a00001016d980801c011080a8000045980801c011084c02a000010160236501c011080a8000042c016020070059202a00001016020070044202b648
  | 8, 4, 6 => 0x10160200720801029c002581602007004420800a8000040580801c0110827192000010160200700442be00a8000042580806c070044202a0000114905808008011080a8000042c016020011081d02a000013680580801c011080a80000402007090011084c02a0000101602007108606580a8000040580801c011084c02a0002c4040580801c471080a8000000101601c0111467029c005ac040580801c011080a8000160203a01c011080a0c200001016020070054e028848
  | 8, 4, 7 => 0x40580801c015282002a0000580801c7f004420800a8000042c00801c011084c02a000011a80580801c011080a80001602007008011082002a000750040580801c011080a8000b101016020071086002a000010165980801c2b1080a80000405808040070044202a0002c8040580801c42028648000000101602007004a2029c0013c040240801c011080a8000040580801c011082002a000000110101602002004427000002bc040580801c42029c000101602002004421800a8
  | 8, 4, 8 => 0x10160209b00442029c0001016021f701c190040a8000040580801c0110afb02a0000101602007108670286480001602007004420800a0b6000000040580801c481080a7000b10101601c011086702a00001016020070076a1080a800000010160200700585029c00010160200710860d500a800004058070045a1086702a000010160203a01c010288480000405808008017ec4202a000da4040580801c011080a800004134160200c0044202a0000101602007108600740a8
  | 8, 4, 9 => 0x405880020020044202a0007f8040580801c4202864800000010160200700588029c0001016020078c8011080a8
  | 9, 0, 0 => 0x101602007004420282d80001602007004420800a701016020071fc011080a80101602007008011080a8010960580801c011080a8000040580801c4202864701016020071a8011080a8010160200700442028308010160201b01c011080a80000402007004421300a70101635c0801c011080a801016020d101c011080a80000405808004420740a7010e70580801c011080a8000040580801c190040a7010160203a01c011080a8
  | 9, 0, 1 => 0x405808008011080a7010160214f01c011080a813c040580801c011080a80101662c0801c011080a8010160200700442028138000040580801c011080a701016021f701c011080a8000040580801c01028847010b00580801c011080a80101602007090011080a8010165980801c011080a80101602007004420286487f8040580801c011080a801016020070044219c0a82c8040580801c011080a801016020070042b1080a8
  | 9, 0, 2 => 0x10162000801c011080a80101602007005fb1080a80001101016020070044270101602007004421800a8011490580801c011080a8268040580801c011080a8000040580801c011280a7010160240801c011080a80101602007064011080a800004058070044219c0a7000040580801c421800a70101602007004420740a82c4040580801c011080a801016020070045a1080a8000040580801c011140a7044040580801c011080a8
  | 9, 0, 3 => 0x1016020070054e1080a80101602007004e51080a80101602007004420800a80101602007004421300a8248040580801c011080a8000040580801c011400a70101602007004420282780104d0580801c011080a8
  | 10, 0, 0 => 0x40580801c011080a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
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
  | 0, 0 => 0x1cf1f000fe3c301fc7e7fe019bff0000001fbf7fb003fc07bdffff0fc000000007fffffc0000007fffffc0000000066cd400cd9a807f801e00000007800000fcffc0007bde3c60ffc78de7e1ffff003fffffe000000000
  | 0, 1 => 0xe000007f0003cfe00007f8000000fdfb8019b3500cc3fc07bc0000003ffffe6000e00f0007f00180fe3c3ff0000007efdc00fdfb807e1ffffffffffffe000000003fc00000000003fffe0000707f003f801fe7f003ffff
  | 0, 2 => 0x1fffff80fffc301ff86001fe0000ffff801ffff00ff3fffffe000000007f1f8000000f7bf7ee1ffefdfcff31cf1f000fe3c3000000000000000cd9a801fbf700cc00000000000003fffffffff000003f8001e7f003cfff
  | 0, 3 => 0x1ef7fffc3f000000001fffc000000001ffffff0038c383ffc070f3f80e0600000000000000000003c3ffe000007f00000fe00007f8000000fdfb879fbf7f3fcc0337fffbf7cfff7eff7f9ff80003fffe1e000000000
  | 0, 4 => 0xff00007fffc00000000001c1fc00fe007f9fc00ff003fffffe0408ffc0811fe078e78f8000000000fe3f000ffffff80fe3c300000000039e3e001fc78603f8fc0000337fe0000000000000000000003ffffff8000003ff
  | 0, 5 => 0xfdfffefdfff000000001ffffff0000001fc00ff00383f801fc00ff000000000007effc0000007efdffc00000000780003cf00079f87fe0000ffff801ffff000000007bdfbf70fc000000007f80003fffe1e7ffffcfff
  | 0, 6 => 0x1ef7efdc3f000000000000000fdfb801fbf700ff0000001e0000f3c001e7ff8000003c78c007efdc03c000000078f183cf1e379f87c00000fffb801fff700ff0000001f8000f3f001e7f9ffffffc000000000000000
  | 0, 7 => 0xcdfffefdf3fcd9ae5664000000fdfb801e3c600f000000000000003f7ee0000707f003f801fe7f00003fc0001ef7efdc3ff1e379f87c1fc000000001fc00ff003fffffffc00ff0000000007f80003fffe007f00003fc
  | 0, 8 => 0x1ef78f183ff1e37980039e3e001fc78603f800ff3fcc98c64ca334c9946a668f80087c0721e780e7cfc300fd9ce6cd7f2cd9aff7fe019b39cd9ae659b35cacc80007bdfbf70ff366a01980000f7bf7ee1ffef1bcff3
  | 0, 9 => 0xffffffffffc00ffffffff9fe1fffffff87fffff03003fc07bdffff0ffffffe7ff807fffc0001ff80003fc03ff00007fffc000000007f8019b3900000019b35ca003fc000003f8003fffe01fe0000f78078001f8f1bcfc3
  | 0, 10 => 0x7ffffffffffffffe3e03ff01ff807ffffffffc700001fbff003f7fe01fe0060f8007e18180fc3e3f3e0fe007f003fc00007e7fffffc00ffffff9ffff00ff073c7c003f8f0c07f000000000003366a0066cd40330
  | 0, 11 => 0xff00007f00000fe00007f9fffc000000001ffff000000330019b35cc3366b95997e07f83fff01ffffe00c00e0fe0000003c0fe007f800000000f1e3001e3c600f00033001f800cf3f001f7f98066ffff7ef9f800000000
  | 0, 12 => 0x1f01ff80ffc0301ff80001fe0000fe00001ffff00ff00007bdfbc60fff7efe7f98000f7bc78c1f800000000e0fe0000ffc03fe007f800019800cd9ae600000000000336720000000000000007fff0843873e0070e4303c
  | 0, 13 => 0xe0ffef0000000fffbff80001e3c001f878603f0fcffc0307c1fbf7c0ff7eff1f9ff80003fffe0000fe003fc0001ef78f183f01e07878638000001fc00003f800ff3ffc7c1fffff0c000000000e00003c7fc0078ff803fc
  | 0, 14 => 0xfd9ce6cd7f20000000000003defdfb87f9b35c2cc8000001fb350f3f66be7f980780000001e000003f0000000007fffffffe0381ffe000000f000079e3c6f3f0c0007bde3c60fff7efe7e18e00f0007f00180fe003fc
  | 0, 15 => 0xffffffffffffff1e379f86000318cd9a8659b35c2cc80337fffbf7cffc78de7e1807f0840001e0000003000ff01ef7fffc3fffff807f9c1fc000000781fc00ffffffff801fc00ff0000000000066ce7366b9966cd40330
  | 1, 0 => 0xff01ef78f183ffffff9f87fe0000ffff8000000ff00c03c001e000ff3c001ffff8066ce7366b9900000000000000078f183cf1e300780019bfff1e307ffbf7fbf0c0336739b35ccb366b94007ffffffffffffff003ffff
  | 1, 1 => 0x1ef78f183ff00079f8639e3e001fc7860000fcffc0007bde0000f3c78de7e180780000001e00000003fce0fe007f00000fe007fff839e00001fc78003f8fcfff8c383e03f8f0ff80e07ff8066ce7300198000000000
  | 1, 2 => 0x1cf1f07f01c3c01fc7e001fffc00ffffff9ffffffffc0337ff9b35ccbf7eff7990000f7bf7ee1fe6fd7c3f300fe0000003c000007ffffffffff01fc787ffffffffffffffffbf70fffffffff98000f780000007efdfcc00
  | 1, 3 => 0xe0fe007f003fc0000007f9ffffffffffffffbf7f3fcffff8420408f00081018067fff0840811e00000000001cf1f000003c001fc7e7fffffffff1e307ffffffff0c0007bc03f000ff7efe7f98f80ffc07fe01ff003ffff
  | 1, 4 => 0x3f00f8001fc00003fe7fe000000f1e3079e000f3f0c0007bdfbf70ffffffe7fff000f7bff8c1ffff1bcfff0001ef7efdc3fffffffffffe640002041800408040307fc7fe03fff0c07fff9ff8e0000000000000fe00000
  | 1, 5 => 0x1ef78f183fffffffffe019bff0000001ffffff003fffffe0000f00000000000000f7b37ea01fefdfcff3fffff07ffffff000000001c1fc00fe007f9fc000000073c7c003f8f0c0001f8000000003ffffffffffffc00
  | 1, 6 => 0xcd9c80000000198640000003defdfb87ffbf7f3ffc03fffe0000ffc07fffe018000f7bc7ec1ffefdfcff300cdfffffffff000000001fffffffe007f9fffffffffffffffffffffffffffe007ff8f83ffffe1ffffff3ff
  | 1, 7 => 0x1cf1ff7efffff000000000019b39fdfbe65fbf7cafc803ffffffff0000001fffe0000f780780018000000000000007f01c3cffffffffe019800fdfbe79fbf7fbfcc000781e3c00ffc781e7e18000fffffffff8000003ff
  | 1, 8 => 0x1ef780003c0000000000003deffff87ffbf7f3ffffffffe0000003f80000000078f000781e180f03f3ffe00e007f0003cfe00018000003ff0000007fffffffff83ffbdfff7fffffefffff8e78f800001e000fe3f000
  | 1, 9 => 0xff00000000000fffff980001e00000000000000fc003fffffe0000003fffe00000000f7bc78c1ff8f1803c0ffffff800000001fc00001c1fc00fe007f80000fc000000001ffffffc07fe01ff807f087c78de078f1833c0
  | 1, 10 => 0xfcfff07ffe3fffffc7fffe381c1f01fc07803f803ff3fc00000000ffffffe0001ffffffc3873e1870e4303c0001fffefdc3ffdfbf9fe60003defdfb87ff800f3fcfffffffffffffc07f1f9ff8000003c78c1e000000000
  | 1, 11 => 0x1ef7efdc3ffdfbf980039e3fefdffffffbffffffc00078003f000c07e1e1f9f18707ff80e1e7ffffffff1c01ef78ff83ff1ff79ffffffc00ffff801ffffffff003f7fffbf7ffff7efffffff800000000007fffc03fc
  | 1, 12 => 0xfffffffffffffffff807f8019b39fdfbe7dfbf7fbfcc0007bc0000003c78de600000000007fe01fffffffff1fffff80fffff01ffff8060003defdfb87e03f0f0fcc7c07fe03ff00c07fe01ffff80f7bfffe1ff8f1bcfc3
  | 1, 13 => 0xe30e0fff01c3c01fc7e7fe0003defdfb87ffbf7f3cc00007bde3c60fc3872181e0f80fffffffff80ffc03fffffe000000000fe007f801c61fc10fe08061fc1f0f0ffc0001ffff003f8000000007f0840001e07ffffffff
  | 1, 14 => 0xcd9cfffffff00000000039e3fe0000001fbffff003fffffe00000000001f80000780000001e000000000000000066cd400cc0000661c1fc00fe007f803ff000000007bdfb350f3f7efe7f98000f7bf7ee1ffecd7cff3
  | 1, 15 => 0xf0007e003fcfc007fffe0003defc00079fbf7f3fcc0007bc1c39f03c78de61e0000003366a00000000000e0cc007f0033cfe007dfffc00000ffe3001ffc600ff38c383ffc070f3f80e07ff8066ce730019866cd72b32
  | 2, 0 => 0x1e078f183ff1e379f860003defdfb87ffbf7f3f0c7307c003f8c0c07f1f1ff8e78f8007f1e1ff01c0c0000cd9c8000000cc0065000019b3901986059b35caccbffffffffff000000000000fff00007fffe00ffffc03
  | 2, 1 => 0xfffe1081023c0fffffffffc7e3e0fe03f87fc07fc00c0336739b35ccb300195997f80f780000007fffc0000e0ffef7ffdfff000000001ffffff0000000000000ffc0336720330c08000000000000f7bf7ee1ff8fdbcff3
  | 2, 2 => 0xe30e0fffffffffe0381fffffffe00000001ffffff003fff8421c39f00000000000f80ffc07fe0180ffffc0300cd9ce6cd7320198646643e03fffe007f803ff00ffc0007bdfbf70fff7eff7f9f000ffff80001ff00003fc
  | 2, 3 => 0x1f000000ffc0001ff80001fffc210e1cf81ffffffffc03fffe0000003366bfe00006600000000066cd72800fffe1081023c032657f99e01ffff00007ffffffffffc03fffe0000ffffffe01fe0000f7bf7ee1ffefdc03f0
  | 2, 4 => 0xffff9cffffffe000000001ffffff0000781ffffffffc0000019b35003fffe01fe7fe6fffffff9f80000000000cc10860c7000c1884061fffc00ffffff9fc00ffffc03c7800000f000781f9ffff80ffffffe01ffffc03fc
  | 2, 5 => 0xcdffe6cd73200000000001e3e001f878603f0fcffc03f6720000f03366bfdffffffffc0000007fffffc030001ef78f183fc18261604019b39cd9ae640000c8ccbfff8421c39f0030621018007ffff366bffe6cd7ff33
  | 2, 6 => 0xcd9cffcd7fecd9ae57fe39e3fef1ff7fe00000000073c7c003f8f0007f1f9ffff80003fffe0078f1803c000cd9cffcdf3ecd9ae5664019bfff1e307f9b35ca003ff37ffffffcfffffff7ffffff003f801fe7ffffffff
  | 2, 7 => 0xff326301020cd02041a81a0003def1e307fe3c6f3ffffffffe0000f0ffffffe01807ffff366bff80003fc03e0fe007f003fcf00079f860003de000007e0000f300c0336739b35003366b95980000f7bc78c1ffffffffc3
  | 2, 8 => 0xcd9ce6cd732c1826160401fb39cd9ae659b35fecc803367398050c3366b9400007f0000001fe00003fc0300cd9c8000300cd9ae5665fffffffe007f9fc00ffffc0007bdffff0ffc78de7ff8000ffc000001800000000
  | 2, 9 => 0x1cf1ff78ffbfff1ff7fffe0003c001e000603c0f0f0c73c7c003f8f0c07f191ff0066ce7f66b9f00000000000cd9ce6cd732ffffffffe019b39fffffff9b35cafffff3673ffffccbffff95ff0000f0007800180f03c3ff
  | 2, 10 => 0xcd9ce0c1032cd9ae5605c61c1ffe03879fc070300003fe739b35ffb366bff99f07ff780000007ff1bfc00fcfff00000000fffc7f8003803e001fc00603f80000003c0019b35f03366bf9ff8e780000001e000fe3f3ff
  | 2, 11 => 0xf780183cf00301801c1ff39ff9affc00000000073c7c003f8f0c07f1f9fe7ffffffffffffffffc0000ffffef0000000ffffff801ffffffffffffe0000ff00c73f7fe0000003f7fffe00007ffffc78dfff8f1bffc3
  | 2, 12 => 0xff00007fffc03ffff807f9c1ffdeffe37ffffc6ffffc0337fffbf7cfff001f7f98066fe737eb99e6fd7ebf3fffffffffffc30000000000198210c18e0000000000383f8019800cc3f801ff997187f7fff8e1ffff1fcfc3
  | 2, 13 => 0xe0fe007f003fcfe0079ffe01e32001987840330fcffc73c7c1e3f8fffc7f1ffffffffffc0000007fffffc00ffffff80fe3c3ffffff80001ffff01ffffe0000ff00ffc00019bfd003fffe01fe00000000000007ffffffff
  | 2, 14 => 0xfff1f07ffffc301fc7e7fe39ffff01fc7fe03f8ffffc03c7c00000f0c0001f8018000c6000000066cd7080000fd9c8000000cd9aff000019bf901e00079bf5faf0fffc7c003f8f0ffffff9fffffffffffffff80fe003fc
  | 2, 15 => 0xff0063193280d32651899a019b39fffffffffffffffc73c7c003f8f0fffffffff800000000000000fe3f3ff00cd9ce6cd732cdfeff7fe019b39cd9ae65ffffffccb83f801ffffffff801ffff8e78f8007f00180fe3f3ff
  | 3, 0 => 0xff00000000000326500001fe1cdffe6787bfccf03003fc000064ca000c99400660066fffc78c1f80000000000cd9cfecd73efd9afdfe601ffff00007f80000ff00c73c7fc0000003c7fdfe000078f800001e180003f3ff
  | 3, 1 => 0x1ff1ff80fffc301fc7e7fe019b390000001ffffff0000300019b35c03366b9199718707ff80e1e7f01c0000e0ff9cffcd7feff9affffffe0000ffff801fff800ff3ffffffffffffff80001fe7f9931800000019328d400
  | 3, 2 => 0xfffe10870e7c0001c06079c1fc000e007801c000c0f3fc387ffc3f0f3f87e06007f9931801906099328d4cd0001ef78f183ff1e379ffe018320cd9ae059b35c8cc803f001f800ff3f001ffff8000f78078c0180f180000
  | 3, 3 => 0xfd9ce6cd7f200007e7fe39e32001fc78403f8fcffc0006319b350c8000000007f9900008106019328d4cd0001ef78f183ffffff9ffe000000000000003ff00003ffffff9bfdfcc00000000000000006600066cd40330
  | 3, 4 => 0xcdfce6fd73301e078787fe64c6026518204ca04033fcc98c64ca334c8006a66ff80000c99400000000000ff326319000cc32651a99a019b39cd9ae659b35caff803fffffffffff366bffff8000003ffffff80003ffff
  | 3, 5 => 0xe30e0087004000e008000001e3def1e37ffe3c6ffffc0007bde3c60ffc78dffe1f07ffffffefff8000000000001ef78f183ff1ff7fffe019b39cd9ae640000ca00bfffffffbf7cfffffffff9fff8f83ffffe1ffffc03fc
  | 3, 6 => 0xe3fe007f01ffcfe03ffffe019bff00000019b35ca00383f801e0000f3f801ffe1807efe737ebf9e6fd7fbff00cdfffefdf3fffffffffe38000001fc00003f8f0fffffc7fc0000003fffffe00718007bf80e1e7f01c0c00
  | 3, 7 => 0xff00007fffc3cffff807f839fbfffdffffe00000000003ffff9b35ffc000000000f80ffffffe1f80ffc0000ff00007fcd400ffff807f8000000ffffffe000000ff00337fffbf7003f7eff7f87fe6ffc0000007ffffec00
  | 3, 8 => 0xcd9c8000000ffffffffe019bfffdfbe7e03f0f8fcc0007bde3c60ffff8dffff8f80ffc07fe01ffffc0c0000cd9ce6cd732cdffe5665f9ffe0fffc7fe000000003ff3673ffffcc8000000000000003f7ee00000000000
  | 3, 9 => 0xff00007fffc00ffff80661fe0000fffc001ffff00ff3ffffc1fffffffffffffffff99318000000000000000000c0ce6cd430cd9a81661c1fc00ffe37f9ffc6ffffffc0001ffffffffffe01ff8000003fffe000000003fc
  | 3, 10 => 0xff00007fffc00f1ff007f9c1ffdeffe37fe000000000033673e3c6003f7ef95e07fffffc0001ffffffffc0300ffff800000000007f8003fe3e101fcf8603f9fcffc0007bde3ff0ffc78de7e1ffffffffe6bff000000000
  | 3, 11 => 0x19ce6cd402cd9a806600003de0000001e3c6f3f0ffffffe03f8003fffffffe0006ce7366a1966cd40800ff00007fffc00ffff807f9c1fc00fe00781fc00ffffc0000019b35003366a00000066ce7366b997fcd7ffff
  | 3, 12 => 0x1ef000003ff1e379807fffc000e1cf801c390c0f0000001ffff0fc000001ff8e00ff807fc0180ff8000000cd9ce6cd732fdfbfdfe7c1fc00f0007f9fc00ffffffcc98c64ca334000000007e7ff83fff1ff80fe3f3ff
  | 3, 13 => 0xfd9ce6cd7f2cd9ae5665ffffffffffffe0000fcffc0336739b35ccbffff95ff0066ffff7ef9ffefdc03f000cd9ce7cf7f2cd9ae567dfe0000ffff801ffff00f0383f801fc00ff3ffffffff8067cff366b9f66cd72f32
  | 3, 14 => 0x1cfdfce6ff7f3cdfeff7fe000318cd9a8659b3500cc00337fff800cf3f7eff7f98000000000000070e4303cfcfff07f003fcfffc7fffe019b390000001fb35fb00383fffe0000003ffeffe007f80003fffe0000fe00000
  | 3, 15 => 0xff326319328cd306118983ffffffcd9ae65ffffffccbfffffe0000003ff8dfe00007800007f1e180003f3fffffffffffffffcd9ae5665ffe000fffff81fffffcffffc07bdffff003ffffe7fe0000003f66a007ecd403f0
  | 4, 0 => 0xcdffe6fdf33cdfbe5665c1fffffe007fffc00ffffc0000019800003366a0198007e0033001f866003fbffe00e0cff0143cfe0281800019b3900006659b35ca00873c7c003f8f0c07f1f9ff8000003366a007ffffffff
  | 4, 1 => 0xe0fe007f003fcfe00657fc0000000000000000000ffc0007bde3c60fc000001e18066ce7366b9900cd400001cf1f000cc3c201fc7e7ffffffffffffffe03f8fc003fc0001ffff003fffe01fe0000f7bc78c1ff8fffcfc3
  | 4, 2 => 0xcdffe6cd733cd9ae5665c61c00fe03879fc07030038c383ffc070f3f80006007f9900008106000000000000ffff80003ff00007f806019b39cd9ae659b35ffccc0007ffe3c60ffc78de7e18066ce7f7ef9fe6cd72bf3
  | 4, 3 => 0xfffe10870e7c00e1c800780000000000001fffff3ffffffffe0000003ffff94007f99318c9940019328d4cce30fffff01c3ffe038180039e00001fc7800000fcffc00383e00000f0000006000e7800007f1e000fe003fc
  | 4, 4 => 0xff000000fe00001fc007f9fffc210e1cf801c000c0f383f801fc00ff3c001ffff8e78f8007ffe180fe3f3ff0000007ffffffcd9a807fe01ffff00007860000ff00ffcc80064ca33408100866fffffffffffff800000000
  | 4, 5 => 0xffff807f9fe1c1f0000001ffff03003ffffffffffffc000000007fffffc000001ffffffc001cf1f000fe3c301fc7e7fe3fe3ff01fc78603fffcfffffffffffffffff801fe000078003c001fe00003f3ff
  | 4, 6 => 0xe0fe000000000000000000019b39cd9ae659b35fafcc7fc7c003fff0c07fff9ff8066ce7f7ef99000000000ffffef7ffffff0000000003e03fff1ff87fe3fff3f0c033672033500b366b94007f80003fffe007ffffffff
  | 4, 7 => 0xcdfffefdf3ffdfbfd80038000001fc78603f800ffffc0001ffff003fffe07fe7f80003fffe007fffc03fcff00007f00000ffff8000039e3e001fc78603fffcffc73c7fe03f8f0c07f1f9ffffffffffffe007fffc03fc
  | 4, 8 => 0xff000078ff800ffff807f8000000fe0387800000000073f7f39bfdfcc000000000066ce7c0001e7ecd7efc3e0f0007f003fcfe007fffe39e3c001fc78603f8fcffffc0001ffff003fe6a01fe718707ff8001e7f01c0c00
  | 4, 9 => 0xcd9c8000000fdfbe500001e000000078003f8fcfffffffffffffffc00000000007fffc0001ff80003fffffcfe007ffe3fcfffc7fffe01ffff00007ff9b35ff00c03f8000000ff00001ffffff80003fffe007fffc03ff
  | 4, 10 => 0xe30e0fff01c3cfe03ff807fffc210e007801c390c0f073f7fffbffffff7ffffffffffffffff1ff800000000ffffffff003fcffffff8000003c0cdfa8079bf5f0fcf8c383ffc070f3fffe0600007f087ffffff8000033ff
  | 4, 11 => 0x7ffffff0000007fe019b39ffffe659b35caff87c0042003900000720000707f003f801fe7f003ffc3e00e0f7f0183cfe0301800000000ffffffe000000ffffcc80004083003872181e007ffff366bffe6cd72b32
  | 4, 12 => 0xff0e0fffffc3cffff81ff9c60000fe03801fc070000003f7f39b35fcf366bfd998000003fffe0066cd403fce3ffffff01ffffe03ff807ffffff0000001fffffc00003367ffb37cfbf66f97990f80ffc07f00180ffc0000
  | 4, 13 => 0x7ffffff00000000001ffff00007fe0000fc00c03fffffbf7ffff7effff9807ffff366b9966cd7ff321cffff80fe3c301fc7fffe019bff01f8607fbf7fbfcc0007bdffc70ffc78de7e1800000000000000003c3c3
  | 4, 14 => 0x1f01ff80ffc030000000000003def1e307fe7cef7f3c0337ff9b35cff366bf7998000003fffffe0000003ffff326319328cd00641a19a019b39cdfefe79b35caffc7c07fe000000007fe00007ffffffffffff8000003ff
  | 4, 15 => 0x1ef78f183f000079807ffffff0000001ffffff0000337fe0000003c78de600707f003f801fe7f003f3ff0001ef78f183fffe3f9f860003decd9a801fbf7f3cc3fc00000408000081000067ffffffffffff80ffc0000
  | 5, 0 => 0xf1e000f03c300007e7fe019bf9cdfae660000000000007bde3c60fc078c00007fffffc0000007ffffcc000000000000000fe007fffe0000000000000000000ff3ffffffffffffff7eff7f9f07f003f801fe7f003ffff
  | 5, 1 => 0xe0fe007f003fcfe007fffe01e00001e078003c0fcffffffffe000000337fbfc007f80003fffe1fffffc03ffffffff8000000ff9aff801fe64000204181ffffffffc0337ff9b35ccbc78de6000066ffffffffffefdfefff
  | 5, 2 => 0xe0fe10ff003fcfe007fffffe04c6326501a64ca010000336739b35ccb3e7b9d9f0066fe400000066fd7e800ffff9c8000000ffffff80039e3e000007800000fcffc0c003e0007000000e00007fffffc07f1e180fe3f3ff
  | 5, 3 => 0x1ef7fffffff1e379ffe000000f1e307e000000f0ffffffe0000003fff1fe000066ce7366bffe6cd72b33ffffff8000000f1ff7f80000000000000019b3500000033673ffffffc000001ff8066ce7ffffffe6cd72b32
  | 5, 4 => 0xe0fe007f003fcfe03ffffffe64c6326519a64ca35003fcc8000000000081008007fffffff80e1e7fffffc00e30e0f8000000fe0381801ffffff0000781ffffff00383f8000000f000001f9ff8000003366b9966cd40332
  | 5, 5 => 0xffffff8000000ffffff80039e3e001fc78603f8f0ffffc0001ffff003ff8c01fe7f80f03fffe01fffffc3ffe3fe0fff01ffcfe03fffffffffffffe37fe00000000073c7c003f8f0c07f1f9ffff99018c8146619028140c
  | 5, 6 => 0xcd9ce0c1032cd9ae5001fe64c6306101a64ca353047c07fe03ff00c07fe00000000f7bc78c1f80003c3c300ffffe6cd7ffffffffffffe0000ffe3001ffff00ff3ffffffe3feffc000000000066ce7f66b9f78003cfc3
  | 5, 7 => 0xfffe10870e7c00e1c860000000000000001fffffffff83f801fc00ff3f801fffe00000000000007f01c0c00e0fe007f003fcfe007fe65fe67def1e307fe7cef7f0ffffffffc00003fffffffe7fffffffffffe000000000
  | 5, 8 => 0x1cf1f07ffffff01fc7e7fe00000001fc786000000fffffffffffff003fffffe000066ce7366b9966cd72bffe0fe007f003fccc0065665f9ffe001fc787fff8ffffffcc18064ca304c99468668e78f8007f1e180fe3ffff
  | 5, 9 => 0xff3200070e7c00204020783e03de01ff80603ff0000073c7fc03fef0c07fdf9ffffffffc0001e07fffffc00e3fe1fff01ffcfe03878000000000e1cf800000000f383f801fc000f3f801ffff800000000000078f1bcfc3
  | 5, 10 => 0x7f806019b39cd9ae65ff37cbccb83f801fc00ff33001fdff800000007fe01800000000fcfff07ffe3fffe007fffe000000cdfa8019bf500fc38c383fffff0fff80e06000e78f800781e180fe3f3ff
  | 5, 11 => 0xffff80003ff00007f8003e03ff01ff80603ff000000336739b35ccb300a0400007fffff80fff80003fc031cf1f000fe3c30000007f9c1fc00cc007e1fc00ffffc03ffffffffffc0001ffff807fffc0001ffff01ffc03
  | 5, 12 => 0xcd9ce6cd732000000665ffffff01ff807ffffff003fcc801ffffffc081009ffffffffffffe1f80000000000cd9c8000000cd9a80001fe0000ffff8019bfd00ff3fccfbde7ce3ffc78de7e180000000000007ffffffff
  | 5, 13 => 0x1ef78f183ff00301801c7fc01fe00ff9fc01fffffffffffffffffc000018007f87ffc3ffe0187ffc0000ff000000fe000ffff80001c1ffc0ffe07ffffc0ffffc73c7c003f8f0c07f1f9e1f07f003f801fe7f003ffff
  | 5, 14 => 0x66cd400cd9ae566401e0000000781e000ffffc03f673fb35ffbf66bffff8e78f8007f1e180f03f3ff00000066cd400019800661fe03def3e707fe7cef3f3c033673fbf7ccbc78c01e0707f003f80ffe7f003ffff
  | 5, 15 => 0xe0fffffffdffffffbffffffe6400326519864ca353340336739bffccf366b95990066ce400000066cd72b32ffffffffffffffe0381801c61c1ffe03878000000003fff8420038f003872181e0000003f801fe0000003ff
  | 6, 0 => 0xffffff8000000ffffffffe0000000000001ffffff00003fe739b35fcb366b9d9900000000001ff8000000031cf1f000fe3c301987e7fffe64c6326519a64ca0033073c7c003f8f0c07f1f9990ff8f9807f5e180febf3ff
  | 6, 1 => 0x1cf1f000cc30201fc7e665ffffffcd9ae64000000003833673ff35ccbfe6b95ff0e7efe7366b9966ff7fb321cfff080fe3c301fc7e7fe3e03ff01ff80603f800003ffc7fdffffffc00000000007fffc0001ff800000000
  | 6, 2 => 0xe0ffef7f003fcffe37fffe000000326519a0000003340000000000000c9946a66fffff7bfffffffffffffff1cf1ff78ffbff01fc7e7fffffffffffffffe3c6f30038f3e7fff37cfbfe6f97997e7fffbfffdffffffbffff
  | 6, 3 => 0xfffffff8f183fffffff801ffff39ffffffdfffffffff800001fc00000000000007fffffffffffffffff2bfefffffffffffff01e078787fffc2100000001c390c003ffffffe3c60ffc78de7e18e78f8007800180fe3f3c3
  | 6, 4 => 0xfffffffffffffcdfeff7fe39e3e001fc7860330c8ccbffffffffc6fffffffffffffffffffff1fffffffffffff0000070e4000e1c8007839e3e001fc78603c0f0f0c73c7c1e3fef0fc7fdf9fff000003fe6a007fcd403fc
  | 6, 5 => 0xe0f0007f003c0fe007e7fffe0000f1e3001ffff00f03fffffffffffffffffffffffffffffffffffffffffffe30203190080c320100801c000000000001fc000000383ffbdffc6ffff801fffffe78f83fff1e1fffe3f3ff
  | 6, 6 => 0xfff1ff7fffffffffffffffff9b390000001ffffca00073064003f8c0807f191ff7ff8f83fffe007fffff3fcffffffffffc3fffffffffe39e3fef1e307fe3fefff0fffffffffffccbffffffff7fe6ce7366b997ffff2b32
  | 6, 7 => 0xffffffffcd7fefffffffffffffff0000001e3c6f3003ffffff9bfdfcffffffffffffffffffffffffcd7ffffffffffffffffff1e30078039e3e001fc00003f8fcff073f7f2000000337fbfc00707fce7366b997fcd7ff32
  | 6, 8 => 0xfffdfcffffff3ffffff7fffffffff000079fffffff0ffffffffffffffffffff997fffffffffffffffffcfffe0cc007f00330fe00657fdfffffffffffffe3feffffc7c018c00ca004019400000e0000337fa0066ff403fc
  | 6, 9 => 0xfffffffffffffffe37ffffffffffffffff9ffffffffc7f37ff9bffccf37ff9599707ff7bff8dfff8f1bcfc300326300000cd00001a803ffe3e00000001fffffc003fc00019b35003fffe01987e00003fff0007ffe003fc
  | 6, 10 => 0x1cf1f00000000000000001ffffffffffffffffffcffffc0001ffff003366a01980e780800071e0000e0303cff0000000000000000000039fbf9cdfefe79b35caccbfffffffffffffc001e7e18e78ffbc7fdfff8f1bcfc3
  | 6, 11 => 0xffffff8000000cd9ae5001fffffff1e3001fffffff03ffffffe3fefffffffffff8e78ff807f1e1f8ffbffffe0ff9cffcd7fecd9ae5665ffffffcd9ae659b35caccbffffffffffffffff1fffffffffffffffffffffffffc
  | 6, 12 => 0xfffffffffffc3fffffffffc1ff390000001ff35ff0007336739bfdccb37fb95ff0e0000007f000000000000ffffff80f0003fffffff87f9fff9fffeffffffdfffffffffffe3c60fc00000000707ff7bc78c1ffff1bffc3
  | 6, 13 => 0x1ff9b39ffffe659b35caccbfffffffffffffffffffe1ffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9cf1f02bfe3d757fc7e7fedfbfffa953851fbf7fb543ffffffffffffea54f4755ffffffea54e147fffffd54b5a918efdf680dfbeae7f921e14056ac7aead58fcffd295fbde3c65ffc78de7e1fffffffffffffd4a9e8eab
  | 0, 1 => 0xf0fea57f563fffeac7fffedf12b5fdfbc01dbb748ec3ffffff52a70a3fffffeaa4e78f815ff1ebabfe3f3ff6f895afefde00fdfbac7e1fffffffffffff52a7a3aaffea56b52a7003fffeb8aa787f52bfab1ffff563ffff
  | 0, 2 => 0xf015a80a9c00015380001ff52b5ffffd01ffff5cff3ffffff52a70a3fffffeaa37efffff7efbffefdfeff39cf1f02bfe3d7015050556df12b5eddbc01fbf758dc000000000000015ab0b8aa787f52bfab1ffff563ffff
  | 0, 3 => 0x6fdffffffffffa953d1d57ffffffa953851ffffff5518c383f50070a2a00e060048785015ab1ebab563f3fff0a8007f56280feac2e7f8dfbffffdfbefffbf7fbfcdbf7ffffbf7dfff7eff7f9fffffffffffffd4a9e8eab
  | 0, 4 => 0xffa95affffe80a95380551e1fd4afeac7fffd58ffffe41da9404087fc08114e07ce78f800540002bfe3f154fffffffffffffa953d1d5739e3e057fc7aeaff8fcffdbf7fff52a70a2a54f460000000015ab1eb8000002ab
  | 0, 5 => 0xfffffffffffffa953d1d57ffffffa953851ffffff553c3fa95fd58ffea0014755ffffffea54e147fffffd544056a5785017ff0a079f87ff52b5ffffd01ffff5cff1bf7ffffbf7dfea54f4751ffffffffffffffffffffff
  | 0, 6 => 0xfffffffffffffa953d1d57ff52b5ffffd01ffff5cff343da95ed58fffdab1ffffb7c4ad7e7ce007efdd63d04a57ef78f197ff1e379f87ff52b5ffffd01ffff5cff1837a95f950dfff2a1f7f9ffffffea54e1454a9e8c00
  | 0, 7 => 0x6fdffffefdf7feddbf5f66df12b5fdfbc01f3e750f81be256b52a7003f7eeb0a8787f52bfab1ffff563ffff6fdffffefdf7ff9f3f9fc7e1fd4aa800051fd58ff553ffffffffffffea54f4755ffd4ad7ffff407fffd73fc
  | 0, 8 => 0x4a57ef78f197ff1e379f8739e3e057fc7aeaff8fcfff68c98c64ca334c9946a66a2ab5afc2c2bff8587cfc3b5fdbcefdf7f7dfbeff7fe4b9b39cd9ae659b35cacc9bf7ffffbf7dffb76fd7d9b7efffff7efbffefdfeff3
  | 0, 9 => 0xffffffffffea8ffffffff8de1ebfa95385152a703003fffffffffffffffffffff802b5280000bf800028c03ffa95affffe80ffffae7f84b9b3989128419b35ca443fea56bffffa03fffeb9fe252bf7bc78cbff8f1bcfc3
  | 0, 10 => 0x2b563d756ac2e7fe1e02b50153800afff5c553fea56bffffa03fffeb9fe0668f8157e1abaafc3e3f3f0fea57f563fffeac7fffffffffffffffffffffffffe73c7c0aff8f5d5ff1f9ff92c48c7366b0066cd52330
  | 0, 11 => 0xffa95affffe80ffffae7f9ffffffa953851ffffff5509736739b35ccb366b95993607aaaa5401454a800c00f0fea57f563fffeac7fffe940294f1e3001e3c650f01837a95f950dfff2a1f7f9b7efffff7efbfd4a9e8ea3
  | 0, 12 => 0xf015a80a9c00015380001ff52b5ffffd01ffff5cff1bf7ffffbf7dfff7eff7f9a52bf7bc78cbfd0a1a8e83f0fea55400028feac7faa84b9b39cd9ae651225828889736731225082244b04005ad4084387340070e4303c
  | 0, 13 => 0xffffffd4a9c28ffffffaa939e3e057fc7aeaff8fcffdbf67ebfbf7d5ff7eff1f9ffd4ad7ffff407fffd73fc4a57ef78f197ff1e379f873942a057fc500aff85cff3ffe7ebfffff5ea54f4155ef50ad3dffd407bff973fc
  | 0, 14 => 0xb5fdbcefdf7f78912d1556dfbffffdfbeffdbb7ebecd977ef7fb75dfff6ebf7f9c8785015ab1ebab563f3ff0000002b563d700000055694afdef1e32ffe3c6f3f0dbf7ffff3e75fff7eff7e9ce78f815ff1ebabfe3f3ff
  | 0, 15 => 0xffffffffffffff9f3f9fd64b9b39cd9ae659b35cacc9bf7ffffbf7dffe7cfe7f18000000000000000000000ffffffffffffffffffffffe1fd4afeac7fffd58fffffffffffffffffea54f475592e6ce7366b9966cd72b32
  | 1, 0 => 0xfffffffcf9d7ffffffffafff52b5ffffd0152a700aa343da95ed58fffdab1ffff92e6ce7366b99448960a224a57ef78f197ff1e379f86dfbffff9f3afffbf7fbf4c9736739b35ccb366b95997fffffffffffffffffffff
  | 1, 1 => 0x4a57ef78f197ff1e379f8739e3e057fc7aeaff8fcffd295fbde3c65ffc78de7e1c8785015ab1ebab563f3fff0fea57f562a8feac7fff939e3e057fc7aeaff8fcffd8c383ffd5fffea00e075592e6ce7366b99448960a22
  | 1, 2 => 0x9cf1f000a800057fc7e2a9fffffffffffffffffffffdbf7fffdbb7cebf7eff7b937efffff7efbffefdfeff390f6a52b563ff56ac7fffffffffffffffffffffffffffffffffbf7dfffffffffbb7efffea54e147efdfed50
  | 1, 3 => 0xf0fea57f563fffeac7ffffffffffffffffffbf7fbfee40800004082000810080648100000810400000000089cf1f02bfe3d757fc7e7fffffffff9f3afffffffff5dbf7ffffbf7dfff7eff7f98780ad4054e002bffd7154
  | 1, 4 => 0x93f0aaab57fd756affe7fe94afdef1e32ffe3c6f3f0dbf7ffffbf7dfffffffffbfd7ff7bffbdfffff7bffff6fdffffefdf7ffffffffef20400002041000408040327fc7eaaffff5d5ffff9ffce50a800540002bfe17154
  | 1, 5 => 0x4a57ef78f197ff7ef7ffaedfbfffa953851ffffff553ffffffffffffea54f4755b7efffff7efbffefdfeff3fffffffffffffa953d1d57e1fd4afeac7fffd58ffffe73c7c0aff8f5d5ff1f9ff80000015ab1ebab56173ff
  | 1, 6 => 0x25cd9cc489420cd9ae5221fffffffffffffffffffffc015a9400005fc00014601b7efffff7efbffefdfeff36fdffffffffffa953d1d57ffffffffffffffffffffffffffffffffffffffffffffffcfd7ffffebffffff3ff
  | 1, 7 => 0xfffffffffffffa953d1d56df9bbdfdfbe65fbf7dafc8015a94ad58aa000014754252bf7bc78cbfd0a1a8e83000000000000056ac2e2a8dfbffffdfbefffbf7fbfcd215f95e3c05ffc781e7e180000015ab1eb8000002ab
  | 1, 8 => 0x4a57ef78f197fa14351d06dfbfffffffffffbf7fbfefffffff52a70a3fffffeaa4c78f015fb1ebabf63f3ff600e055400028a800018000000000000000ad585c553fffffffffffffffffffffce78f815ff1ebabfe3f3ff
  | 1, 9 => 0xffffffd4a9c28ffffffaa921e1400000000ad58fc553ffffff52a70a3fffffeaa252bf7bc78cbff8f1bcfc3ffffffd4a9c28ffffffaa9e1fd4afeac7fffd58ffffc000000ad58f5c00000155a500a53c78c0078f1943c0
  | 1, 10 => 0xfcfff57ffe3fffffc7ffff394eaa57fc550aff85fff3fea56b52a755ffffeb8abdad4084387340070e4303c6fdffffefdf7ffdfbfdfe6dfbffffdfbefffbf7fbfcffffffffffffffffffffffa52bf7bc78cbfd0a1a8e83
  | 1, 11 => 0x6fdffffefdf7ffdfbfdfe7fffffffffffffffffffffc3347c0abf0d5d57e1f1f9b18707ea00e147f57d7d54def7ff7bffbfff7ff7ffffffffffffffd51ffffffff3fffffffffffffffffffffffd4ad7ffff407fffd73fc
  | 1, 12 => 0xfffffffffffffffffffffedfbffffdfbefffbf7fbfcd295fbd42860a3c78de6a000000000000002b56171540f57ff80a9d7f0153d1806dfbffffdfbefffbf7fbfcc3c056a02a7000054e00007fffffffffffffcf9fcfeb
  | 1, 13 => 0x630e0fd401c28feafafaa8dfbffffdfbefffbf7fbfcd295fbde3c65fe9d3d5f4b8780ad55fffeb80a9c02abffffffd4a9c28ffffffaa852b3c159e0aaeb3c1f0f0ffea56bffffa03fffeb9fe00000000000002b5617154
  | 1, 14 => 0x25cd9cefdf7f78912c1557ffffffa953851ffffff553ffffff52a70a3fffffeaa48785015ab1eb8000282ab258918e6cd600cd9aa4661e1fd4afeac7ff5000a3aadbf7ffffbf7dfff7eff7f9b7efffff7efbffefdfeff3
  | 1, 15 => 0xf0fea57f563fffeac7fffedfbffffdfbefffbf7fbfcd295fbd4e9eaa3c78de6b412c48c7366b00448940220f0fea57f563fffeac7fffff55294ffef501ffde5cff18c383f50070a2a00e060012e6ce7366b9966cd72b32
  | 2, 0 => 0x4a57ef78f197ff1e379f86dfbffffdfbefffbf7fbfce73c7c0aff8f5d5ff1f9ffce78f815ff1eb80a8282ab25cd9cc489420cd9ae52204b9b39cd9ae659b35caccbffffffffffaa2a54f475407abffc054ebf80a9e8c03
  | 2, 1 => 0x902000010208056ac2e2b8c6b155a803aaf5007a000c9736739b35ccb366b95997fffffea54e147fffffd54fffffffffffffa953d1d57ffffffa95385152a7a30009736739b35cca244b051137efffff7efbffefdfeff3
  | 2, 2 => 0x630e0fff57fffa80381d57ffffffa953851ffffff552d6a0421c39a00204200140780ad4054e0000a9c000025cd9ce6cd732cd9ae56641e02b557fffae02a700aadbf7ffffbf7dfff7eff7f9f854003fab1407f56173fc
  | 2, 3 => 0xf015a80a9c000153800016b50210e1cd00bd795c5f0977ef712250a3366bd68812e6ce6244a1066cd72910902000010208012240a09800ad4a00002fead58ff55c015a9400005fd5ab1feabb7efffff7efbffefdfeff3
  | 2, 4 => 0xfffffffffffffa953d1d57fffffffffffffffffffffc9624639b358037efab9ba7ffffffffffffd4a9e8eab258810860c6000c1884061fffffffffffffffffffffe63c780afd8f5d5fb1f9ffffd4ad7ffff407fffd73fc
  | 2, 5 => 0x6fdffff6edf3aa953d1c4539e3e057fc7aeaff8fcffed7f6f3bf7dfdf7efbfdffffffffea54e147fffffd544a57ef78f197fe1c371f064b9b39cd9ae659b35caccad6a0421c39a003062101c12efdef366bbfe6cd7af33
  | 2, 6 => 0x25cd9cefdf7f7cd9ae5777bdeffef7ff7ff42a6a3aae73c7c0aff8f5d5ff1f9ffffd4ad7ffff407cf9d43e825cd9ce6cd732cd9ae5664dfbffff9f3affdbb7ebe4ffffffffffffffffffffffffffffffffffffffffffff
  | 2, 7 => 0x90322101020cd02041281a94afdef1e32ffe3c6f3f0fffffff52a75fffffffeab92efdef366bbfc48968e23f0fea57f563fff8a079fd600ad4a00002fe0000a300c9736739b35883366b9598252bf7bc78cbffbf7bffd7
  | 2, 8 => 0x25cd9ce6cd732c992e16456bfb79cd9ae65bf7dfedd89736731225083366b9488002b5280000bf800028c0325cd9ce6cd732cd9ae5665fffffffffffffffffffffd295fbdefdefffc78de7f58000000000000000000000
  | 2, 9 => 0xdef7ff7bffbfff7ff7fffe10a3c051e02aea3c0f0f0e73c7c0aff8f5d5ff1f9ffb2efdeff6ebbfd48968ea325cd9ce6cd732dfbeef6ec4b9b39dfbefef9b35caeefffb77bffffecbffffbdff4c78f015fb1ebabf63f3ff
  | 2, 10 => 0x25cd9ce4c9532cd9ae5624c61c1fa803851500703000977ef79b35dff366bd799fd7ff7aa50c147ff7bfd54fcfff554a8028fffc7faa81802a0015000002a000002d7e6e3bf7df5f7efbf9ffce78f815ff1ebabfe3f3ff
  | 2, 11 => 0x42060f5001828a00301801ebff7bffbefff5225a3aae73c7c0aff8f5d5ff1f9ffffffffffffffffffffffffffffffd4a9c28ffffffaa9fffffffffffff52a7a3aafffffff52a70a3fffffeaa252bf7bc78cbff8f1bcfc3
  | 2, 12 => 0xffa95affffe80ffffae7f9f5ffdeffef7ffffdeffffdbf7ffffbf7dfff7eff7f996eefe777ebbbeefd7ebf3fffffffffffffa953d1d564b10210c18c00102100083c3fa95d910cebfab1ffbb35aff7fe78ebffcf1fcfc3
  | 2, 13 => 0xf0fea57f563fffeac7ffff29e36057bc7aeaf78fcfff73dfd5eff8fffdff1ffffffffffea54e147fffffd54fffffffffffffffffffffe00ad4a00002fe0000a300ffea56bffffa03fffeb9fe00000000000002b5617154
  | 2, 14 => 0xfff9fafffffd7fffffe7ff39efea57fc7feaff8ffffc014280000055c0001400192e6ce6244a1066cd72910b5fdbcc489420dfbeff2a85bbbf9d9f2aefbbf5faf4fffe7ebfffff5ffffff9ffffffffffffffffffffffff
  | 2, 15 => 0xda326319328cd32651a99a4b9b39dfbefefbf7ddeffe73c7c0aff8f5d5ff1f9ff80000000000002b561715425cd9ce6cd732dfbeef6ec4b9b39cd9ae65bf7ddeddbc3fa95fd58ffffab1ffffce78f815ff1ebabfe3f3ff
  | 3, 0 => 0xda2042102080032650a088d61c9fa84385150870300368810864ca200c994286637effffe7cebfd4a9e8e8365dfbdfedd77ffdbafdfe600ad4a00002fe0000a300f7bdffd42a60a3dffdfeaa48785015ab1ebab563f3ff
  | 3, 1 => 0x9ff1faabfffd757fffe7fe4b9b398912841bf7dde5509726639b35c4b366b9199318707ea00e145401c0c00f5ffbdffdf7ffffbefffffff52b5ffffd01ffff5cff3fffffffffffffffffffffed1931881040419328d444
  | 3, 2 => 0xb5a810870e6800e1c860796150000e0c5001c180c0f19c387f50270a2a04e06006d19318c9946699328d4cddaf7ef7bf7bfff7ef7fffe4b9331cd9ae259b35c8ccbc3fa95fd58ffffab1ffff8500a50050c0000a180000
  | 3, 3 => 0xb5fdbcefdf7f7dfbeff7ff39e3e057fc7aeaff8fcffc9736739b35cca244b0511481000008104009120504c4a57ef78f197ff7ef7ffae0000000000000000000003ffffffffffffea54f475592c48c7366b0066cd52330
  | 3, 4 => 0x2dddfceefd777d9f2f97c73440840245100048a0403368c98c64ca334c9946a66ed10210c99440102080088da326319328cd32651a99b6bdb39dfbef65bf7ddeff8977ef7bf7dfff366bd7dd80000015ab1eb8000002ab
  | 3, 5 => 0x2108008400400080080001b5efdef7ef7ffefdeffffd295fbde3c65ffc78de7e1fffffffffffffd4a9e8eab4a57ef78f197ff7ef7ffae4b9b39cd9ae6512258288bfffffffbf7dfffffffffbfffcfd7ffffebffffff3ff
  | 3, 6 => 0xf3feafff57ffffeafffffedfbfffa953851dbb7eb443c3fa95f1405fffab1ffebdefefe77ffbfbefff7fbff6fdffffefdf7ffffffffef39e3e057fc7aeaff8fcfffffffff52a70a3fffffeaa318707ea00e145401c0c00
  | 3, 7 => 0xffa95affffe80ffffae7f9fffffffffffff52a7a3aac977ef79b35dfe244b47118780ad4054e0000a9c0000ffa95affffe80ffffae7f800000056ac7ae000000aadbf7ffffbf78a3f7eff7f87fffffea54e147fffffd54
  | 3, 8 => 0x25cd9cc489420dfbeef2a8dfbffffdfbefffbf7fbfcd295fbde3c65ffdfbdffeb8780ad4054e0000a9c000025cd9ce6cd732cd9ae5665f9ffeafffc7ff52a0a3aafffb77bffffecaa54f055537c4ad7f7ef0054a9c02a0
  | 3, 9 => 0xffa95affffe80ffffae7f9ff52b5ffffd01ffff5cff3fffffffffffffffffffffed19318810404102088400258d1ce6cd620cd9aa5661f5ffdeffef7ffffdeffffffea56bfffff5ffffeb9ff80000015ab1400000002a8
  | 3, 10 => 0xffa95affffe80ffffae7f9f5ffdeffef7ff5286a3aadbf377bf3e7083f7efb5e87fffffea54ebfffffffd570056a500000280000518013be3e157fcfaeaff9fcffd295fbde3c65ffc78de7e1fffffffffffffd4a9e8eab
  | 3, 11 => 0x258918e6cd600cd9aa466094afdef1e32ffe3c6f3f0fffffffffffaa3fffffffe12868e6244a10448940800ffa95affffe80ffffae7f9e1fd4afeac7fffd58ffffc9624639b35803366a919812e6ce7366b996fdf77b76
  | 3, 12 => 0x4a57ef50a197ff1e379a876b50210e1cd001c390c0f0000000ad58f5c000001558700ad0054c0000a98000025cd9ce6cd732ddbaed6e5e1fd4afeac7fffd58fffff68c98c64ca33481044244fe7ffabfff1fffffe3ffff
  | 3, 13 => 0xb5fdbcefdf7f7cd9af5777fffffffffffffffffffffc9736739b35ccb7efbbdbb37efffff7efbffefdfeff325cd9ce7cf7b2cd9ae5675ff52b5ffffd01ffff5cff3c3fa95fd58ffffab1ffff92e7cef366b9d66cd72f32
  | 3, 14 => 0xbdfdfcefff7f7dffeff7fe4b9b39cd9ae659b35cacc9bf7ffffbf7dfff7eff7f98000000000000030603014fcfff57ffe3fffffc7fffecbbf7ba912851fb75fb543ffffff52a70a3fffffeaa7fd4ad7ffff407fffd73fc
  | 3, 15 => 0xda326319328cd306118993ffffffeddbe75ffffffddbffffff52a70a3fffffeaa48785015ab1ebab563f3fffffffffffffffeddbf5f77fff3f5fffffaffffffcfffffffffffffaa3fffffffe32c48c7f6eb007edd563f0
  | 4, 0 => 0x2fcddee6edf32cddbe5665e1fd4afeac7fffd58ffffc9624639b35803366a9198587e5237ab1fbef563fbff610e0dd401428a802818004b9b398912a659b35ca44a73c7c0aff8f5d5ff1f9ff92c48c7366b006fdf57374
  | 4, 1 => 0xf0fea57f563fffeac7fffe0000000000000000000001295fbde3c65fe850d474192e6ce7366b99448960a229cf1f02bfe3d757fc7e7fffffffffffffffffffffffffea56bffffa03fffeb9fe252bf7bc78cbff8f1bcfc3
  | 4, 2 => 0x25cd9ce6cd732cd9ae5664c61c1fa8038515007030018c383f50070a2a00e060048100000810400000000080056a5000017f0000518064b9b39cd9ae659b35cacc9295fbde3c65ffc78de7e192e6ce776ebbbe6cd72bb3
  | 4, 3 => 0xb5a810870e6800e1c860780000000000000ad585c553ffffff52a70a3fffffeaa6d19318c9944419328d4cc630e0fd401c28a8038180139e3e057fc7aeaff8fcffc00181400000a0000006004e78f815ff1ebabfe3f3ff
  | 4, 4 => 0xffa95affffe80ffffae7f96b50210e1cd001c390c0f3c3fa95fd58ffffab1ffffce78f815ff1ebabfe3f3ff258918efdf7d7cd9aa477600ad4a00002fe0000a300e408000244831408100846fffffffffffffd4a9e8eab
  | 4, 5 => 0x56ac2e2a9ff5ebfa953851ffff5f553ffffffffffffea54f4755ffffffea54e147fffffd549cf1f02bfe3d757fc7e7ff3fe3f557fffaeaffffcffffffffffffffffffffffffe87b52bdab1fffb563ffff
  | 4, 6 => 0xf0fea55400028a800518004bbb79ddbaeefbb75fafce7fc7eaaffff5d5ffff9ffb7e6ef7f7ef9954a9e0aa2fffffffffffffa953d1d569eaffff1f3affe3e7f3f0c9736731225083366b94887fd4ad7ffff407fffd73fc
  | 4, 7 => 0x6fdffffefdf7ffdfbfdfe73942a057fc7aeaff85cffffea56bffffa03fffeb9fe7fd4ad7ffff407fffd73fcffa95affffe80ffffae7f939e3e057fc7aeaff8fcffe73c7c0aff8f5d5ff1f9fffffffffffff547fffffffc
  | 4, 8 => 0xffa95affffe80ffffae7f80000000000000000000002f7f7f3bffdfde254b4555b2efdefe6cabffedd7efd3f0fea57f563fffeac7ffff39e3e057fc7aeaff8fcffffea56bffffa03fffeb9fe318707ea00e145401c0c00
  | 4, 9 => 0x6fcdded4a9c20fdfbed2a121e14056ac7aead58fcfffffffffffffffea54f4755802b5280000bf800028c03fcfff57ffe3fffffc7fffe4bbf7b8912aff9b35eb44e43da94ad58ffd5ab1ffffffd4ad7ffff407fffd73fc
  | 4, 10 => 0x630e0fd401c28a803818016b50210e1cd001c390c0f3ffffffffffffffffffffffffffffffffffd4a9e8eabfffffffffffffffffffffe5bb3f1ddfaeafbbf5f8fcd8c383f50070a2a00e060000000015ab1eb8000002ab
  | 4, 11 => 0x2b563d70000005564b9b39dfbef659b35caee8140042002100000420000787f52bfab1ffff563ffff620e0f5401828a8030180000000056ac7ae000000aae40800004082001830180e12efdef366bbfe6cd7af33
  | 4, 12 => 0xffaf5fffffea8ffffafff8c61015a8038015007000009776f39b35ddf366bd59992c48c77efb4066cd523b8635eafd401d7fa803d1807ffffffa953851ffffff5519f3e7fdb37cebb66f97990780ad4054e0000a9c0000
  | 4, 13 => 0x2b563d700000055600ad4a00002fe0000a300dbf7ffffbf7dfff7eff7f992efdef366b9d66cd7af329cf7f52bfe3ff57fc7fffedfbffffdfbefffbf7fbfcd295fbde3c65ffc78de7e180285014280aba8503c3c3
  | 4, 14 => 0xf015a80a9c0001538000094afdef1e32ffe7cef7f1c977ef79b35dff366bd79980000015ab1eb8000002abda326319328cd32651a99a4b9b39dfbefef9b35caeec3c056a02a7000054e00007ffffffffffffd4a9e8eab
  | 4, 15 => 0x4a57ef78f197fa14351d07ffffffa953851ffffff551bf7fff52a70a3e7cfe6a0787f52bfab1ffff563ffff4a57ef78f197ff1e379f86dfbfffeddbc51fbf7fbdc24080000408200081008067ffffffffffffd4a9e8eab
  | 5, 0 => 0x98f1e02bf63d757ec7e7fe5bbbf9ddfaeef12a5a2a8d295fbde3c65fe850d4741ffffffea54e147fffffd54000000000000056ac2e2a921400056ac500ad585cff3ffffffffffffff7eff7fdf87f52bfab1ffff563ffff
  | 5, 1 => 0xf0fea57f563fffeac7ffff31e3c057ec7aeafd8fcfffffffff52a70a3fffffeaa7fd4ad7ffffebffffd73ffffffffd4a9c28ffffffaa92040000204100ad585c571bf7fffdbb7cebe7cfe7b137efffffffffffefdfeffb
  | 5, 2 => 0xf0fea57f563fffeac7fffe94048620410104082010009736739b35ccb3e7b9d9b16eefe6254a106efd7e950ffffffd4a9c28ffffffaa939e3e057fc7aeaff8fcffc0c002a0007000000e00007fffffffffffffffffffff
  | 5, 3 => 0x4a57ef7bf7bfff1e379fd600000050a02ae000000a0fffffff52a70a3fffffeaa12e6ce7366bbbe6cd72b33ffffffd4a9c28ffffffaa84b123189128019b3548440973673bf7dfde244b055592e6ce77efbfbe6cd72bbb
  | 5, 4 => 0xf0fea57f563fffeac7ffffb464c6326519a64ca353364080000000000081008027fffffea54e147fffffd54630e0fd401c28a80381801ffffffffffffffffffffffc3fa95fd58ffffab1ffff92c48c7366b8966cd52332
  | 5, 5 => 0xffffffd4a9c28ffffffaa939e3e057fc7aeaff8fcffffea56bffffa03fffeb9fe7ffcfd7ffffebffffff3fff3feafff57ffffeafffffffffffffffffff52a7a3aae73c7c0aff8f5d5ff1f9ffe91101888144411028140c
  | 5, 6 => 0x25cd9ce4c9532cd9ae5625b464c6306109a64ca353143c056a02a7000054e0000252bf7bc78cbff8f1bcfc325dfbde6cd77fdfbeffeefff52b5ffffd01ffff5cff3ffffffffffffea54f4755b2efdeff6ebbffcd97cfe3
  | 5, 7 => 0xb5a810870e6800e1c860780000000000000ad585c553c3fa95fd58ffffab1ffff8000000000000000000000f0fea57f563fffeac7ffffb4efdef1e32ffe7cef7f1fffffffffffaa3fffffffe7ffffffffffffd4a9e8eab
  | 5, 8 => 0x9cf1f02bfe3d757fc7e7fe00000056ac7ae000000aafffffffffffaa3fffffffe12e6ce7366b9966cd72b32f0fea57f563ffec8875f77f9ffeafffc7fffff8fffff68c18864ca314c9946866ce78f815ff1ebabfe3f3ff
  | 5, 9 => 0x90200003062800204020581e02b5015380002a7000027bc7e8affef5d5ffdf9ffffffffea54e147fffffd54630e0fd401c28a80381800000000060c5000000000a3c3fa95fd58ffffab1ffff8000000000000285014140
  | 5, 10 => 0x4b9b39cd9ae659b35caccbc3fa95fd58ffffab1ffff8000000000000000000000fcfff57ffe3fffffc7fffe5b12b1ddfac01bbf558fc18c383f50070a2a00e06004e78f815ff1ebabfe3f3ff
  | 5, 11 => 0x56a5000017f0000518061e02b5015380002a7000009736739b35cca244b0511002b5280000bf800028c039cf1f02bfe3d757fc7e7ffe1fd4afeac7fffd58ffffc015a94ad58ffc00014755802b5280000bf800028c03
  | 5, 12 => 0x25cd9ce6cd7328912c1445ffffffa953851ffffff552408000ad58f5c08100957fffffffffffffd4a9e8eab25cd9cc489420cd9ae5221ff52b5ffffd01ffff5cff369dfbde7ce7ffc78de7e580000000000002b5617154
  | 5, 13 => 0x4a57ef78f197fa14351d07e3fd4bfeacffffd59fffffffffffffffffea54f47559784ad4254e0004a9c0000ffa95affffe80ffffae7f9f1ffcaffec7ffffd8ffffe73c7c0aff8f5d5ff1f9fff87f52bfab1ffff563ffff
  | 5, 14 => 0x258918e6cd600cd9aa4661a1ed4af6ac7ffed58fffffd7fef7ff7dffffefbffffce78f815ff1ebabfe3f3ff258918e6cd600cd9aa4661b4efdef3e73ffe7cef7f3dbf377bfbf7ccbe7cfa5f1787f52bfab1ffff563ffff
  | 5, 15 => 0xffffffffffffffffffffffb464c6326519a64ca353349736739b35ccb366b959912e6ce6244a1066cd72910fffffffffffffa953d1d56c61c1fa803851500703002d6a0421c39a003872181e00000015ab1eb8000002ab
  | 6, 0 => 0xffffffd4a9c28ffffffaa80000000000000ad585c5509736739b35ccb366b959900000000000ab8000000039cf1f02bfe3d757fc7e7ffb464c6326519a64ca3533673c7c0aff8f5d5ff1f9ffcf78f915ff5ebabfebf3ff
  | 6, 1 => 0x9cf1f022ec31257fc7e6edffffffeddbe7552a7a388bd7b673ff7decbfefbbdff5efefe7376b996fff7fb769cf1f02bfe3d757fc7e7fe1e02b5015380002a700003ffffffffffffea54f4755802b5280000bf800028c03
  | 6, 2 => 0xfaffef7ff7bffffef7fffe000000122418a0000002240000000000000489028227fffffffffffffffffffffdef7ff7bffbfff7ff7ffffffffffffffffff3e7f3fad9f3e7fdb37cebb66f97997f7fffbfffdffffffbffff
  | 6, 3 => 0xfffffffcf9d7ffffffffafffffffffffffffffffffffc2a001fd58a02a00001547fffffffffffffffffffffffffffffffffff9f3f9fd76b502108108001c390c053fffffff3e75ffe7cfe7e1ce78f8147c0ababfe3f3d7
  | 6, 4 => 0xffffffffffffffffffffff39e3e057fc7ae8bb0e8eeffffffffffffffffffffffffffffffffffffffffffffb5a810870e6800e1c8607939e3e057fc7aea3e0f0faf7bc7e9effef5fdffdf9fffad48c7fefb407fdf573fc
  | 6, 5 => 0xf0f8a07f563d7feac7e7ffff52b5f9f3801ffff5cf53fffffffffffffffffffffffffffffffffffffffffff4202031000808200100801e15000a800001fd585c553ebffbdffdefffffbdfffffe7cf83fff1ebfffe3f3ff
  | 6, 6 => 0xffffffffffffffffffffffffdbbda953841ffffde552738740aff8e495ff1b9ff7ffcfd7ffff407fffff3fcffffffffffffffffffffffbdeffef1f32ffeffefff5fffffffffffeebffffffff7ff6ef7b76f997ffff7b76
  | 6, 7 => 0xffffffffffffffffffffffffffffa953851f3e7f3503fffffffffffffffffffffffffffffffffffffffffffffffffffffffff9f3f9fd739e3e057fc500aff8fcff2f7f7f312a50837ffbfcaa7affdefb66b9d7fdf7ff76
  | 6, 8 => 0xfffdfeffffff7ffffff7fffffffff9f3afffffffff5fffffffffffffffffffffffffffffffffffffffffffff0ec847f563b2feac6f7fdfffffffffffffffffffffc2801080082000010400005ed4ac77ffb406fff573fc
  | 6, 9 => 0xfffffffffffffffffffffffffffffffffffffffffffcbf377b9bb7ccb376f95997d7ff7bffbdfffcf1bcfeb001221000004d000010803fff3f5a953801fffffc553fea56bdbb7803fffeb9ba7e54a83fff1407ffe173fc
  | 6, 10 => 0x9cf1f000a8000015050001fffffffffffffffffffffffea56bffffa03b76e91dc4a50080187140030e0303cffa95ad4a9c00a953800017bfbf9dffefef9bb5eaeeffffffffffffffe7cfe7f5ef7bffbdffdfff8f9bcfeb
  | 6, 11 => 0xffffffd4a9c28eddbf5a21fffffff9f3851fffffff53fffffffffffffffffffffef7bffbdffdfffbffbfffff5ffbdffdf7ffed9af5f77ffffffeddbe75dbb7ebccbfffffffffffffffffffffffffffffffffffffffffff
  | 6, 12 => 0xffffffffffffffffffffffebff7ba912851ff7dff552f7b773bffdecb7ffbbdff4e50a815ff14000a8002a8fffffffcf9d7ffffffffaffbfffbfffeffffffdffffffffffff3e75fea54f4741fd7ff7be78cbffff7bffd7
  | 6, 13 => 0x1ffdbbdfffff65dbb7caeebfffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 87 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 87 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 875 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 875 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 875 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 875 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 12
  | 7 => 484
  | 8 => 312
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xedc00496eab64c2edeca941dd5ffd130ae89f7feac5d0db2760c0be671166b1659de83933c6736602e4448f119c06377
  | 7, 0 => 0x236221852272cfa3221f48e121fa927021811b9d20e552501f88a60e1ec5cdd51e9c7e4d1de9b2d51dd37b561d5ce7251d54a8761c9b82401a7d1fc81935201218780cfb17d0b1b8172286eb170a4a6016fee69616d9da46164f3e2815bdb96714c20e4a14a7a45913f1825713b0044512e1a7ed12344f221221086011ed677b0fd0eae90f3ad1d20c7697f70b9cd77b0b20270b0ae507220ac65b250a6e173a0a4627ff0a04f85209f9386e09c4832209380fd407f001d107c3285f079798d6074f518406e2624606b831c805c9aa8f0508f76c04f27c6e04bc783904b784ae048b09aa039d8bc80285c8da0195f83c00fe0bba00ddacaa00d8554d009cca1d
  | 7, 1 => 0x411cef86406abf2a4062af313fa462ac3f565a033e2400eb3e06d4c33da1925e3d7fd1de3d79f0be3d53b7463d459d153c6736603c1d7d8b3b772aa23aafa0d53a67503839b588833804dfb936e9b4de347febe2343e2e1c3431acea341521d8330fd5ca3293c93d32607e9c3254bfcc313a5c5430fdb59830cc821c30166e862fab20bf2f2ce4cc2e51cea52df7d7e62dc2dfc42dc2b55f2d964cd22d3c4e342d1f897c2ba14e5f2b6264c42a9d14172a52b62929cd4a9828f77bf628ba9061283e128927b71d7426cf67d326bde4b6262854bf26256a522616ccf425b09a1425952790254d36b024e08d72249f76b324122c4323d66c0123bd7fd623a126b0
  | 7, 2 => 0x62ccf2c46220231a60c7496560633bfc5fc444005f4ccf1d5f1c13215d9fa41b5d41aa925d2738d75d2251fb5ce7a7d85c33a1f05c19f3645bf685265b5bdba75aa9b1995991bd9f5991b0c858e63e39577cac46566fec93566cd1dc55d71e3d556324d555601229553a35f4551bf51d543f07e9540e4a0053f4d42853d69f4a53877f1852d7e4e851b27c0b511a28bf50d3f889508cb8124f794c924f3dc68f4f29e0d14f10b6a24ddd2f934dcababa4d029df44cbfb1264c76b6584bf172314be2eb4c4b01ae4b4982a83a490b66d848fa8fba48eba98648d1af47487e9e8f487a726247b8accd47227eea470492d145f0d752449cab7f43c02be142281bed
  | 7, 3 => 0x85325e8684408b8683f258eb83d55b4e82c7909582bdd06b82af60f1829bc4ac800163fe7fd5d1077f7740317f1ebabe7f16c98d7e1a41d17dfe23147dcbe3de7d3698b97bda2cbb7b694c667b3c6fc47a7d51517a4dbe1a7a36134c79f6d0847843119678273e627752afe97609b9cf74faee9b749cf5a0744b2fc6740f8717739dd0d77399d7b672f059f3728c1df77265fc277261ed79722a8a6e71b92228717cb6c06fea429c6def1a866d9071996d3548756d0f56f16cd6c8606caaddd26c85ab036b71051d6a77f3216a73980169745b966889e0736770f19466ea559366dbb401668d86cd65cee4de6458954e640b0b2163e67dd563e0daa362e15165
  | 7, 4 => 0xa728727da6daaecca6a46309a630e44ea5b70c88a596f8baa56db6dba49e2640a46037bda28f9fb3a1e27e3aa144e972a11191f4a0fd57dfa0d8e4b1a00a0aa49fdbda659ee8402f9e937c8b9ddb5bdd9d693aad9d66ebda9c6c5b109c542b6c9b53d81d9ad295079a9a9c9d9a8f70539a5a1d339a3a2cdd99eba47298d5e95c97acbdb1973c9ebe96d95f659699d7ee95b92b569574a0109430861d923e8a8f9117501e9085ce4d9066cae39058f42f8ff1716e8faa386b8f9cdb348f0439188eec82708da15e9c8d6196138c5bedf68bcf54e98b4205528afb01f28a6c67b389aaf21e89a81592882df26787e6404786a9c1b586a6bff6868e9052860986fd
  | 7, 5 => 0xca8e7499ca6dabcfca0578e5c9c41893c994b0ecc9234adcc887f139c76e04fac6adc326c654369ac57678aac4a68e92c49e94e4c45af3f8c454b06bc4484cb1c439c78cc219a844c1816788c11c134cc07bc497c03691f8bdb64b1ebda4d002bd0f724abcce58e0bbacd4a2ba417da3ba28122bb99d2edcb98de3f4b93a8390b89cf869b89c9b0fb7599c14b678c9cab5f8e53db5f12616b5c738d6b5c72fceb3a760c3b398956eb2de4f3db2ab3aa7b28eac9cb288bb04b14d27d4b1209a82b03607c1afb0dd90af18598aaf12edf9ae42d19aad8f2f48acf9655dac93430fac52b293ac013418abd1ae2fab658904aac1d3c5a8a488f4a84c7657a7d3d57b
  | 7, 6 => 0xef505835eec995ddee4b3756ec95637bec22759aebf8487bebbf6fd7eb5b6847eb51c987eab87239ea86bbdde804970ae7aefbcee772088ce6d02b6de5fdd998e5d574bbe59e1bbbe4fd9b43e4cb9d88e453c108e4428f14e3d1af63e1f6455ae13c0a65e123dac1e11b01c6dfcc4edcdf005d97debbf3e3ddac1979dc2f9540dc1e7956dbb068d3db89aee9db80ec10db640746db126aabda208f12d962ace9d902d596d7c9d0fdd71e4fb4d5f55755d53a5323d4faffb6d4f9c91cd4a27a0dd3e96be5d3014440d1f036bad146970ad09f043ed09a36e9cfd87c68cf380029cdb5eb8acdb430fbccf611f9cc76e58bcbc0b069cba16045cb503a95cae3e5e9
  | 7, 7 => 0xfff9a920ffed5e5cffdf9f6affd52eb8ffa51c9eff6babe3fefc7330fe2600bafde618fefd9364acfd5d2f32fcef2995fb9b0fd5fb48ea22fb3647f0fb1d43cff9fde3c6f8b10098f783d16bf76ac41ff72cb833f5aa601df55246cef4df953bf4c76597f4a87c20f3c280c9f35e7998f323f456f29d48ebf22a66b7f0efa983f0c94cbff0af8180efc8a02fefb97255
  | 8, 0 => 0x35758c3a353ad8eb34fa3e95343d60ba330fd5ca32f7a62632ebe77731cd2cc22eada9342e4d59812dbc729b2c1b908a2b745f432a709c1529c14690298a64c9281f5435254a64ef24ebbc022406283b23ba19b02337f35b2272cfa31e6c691a1cca14431c4f9d401aea0a4d1a3c9bce1795e89715d5932113753dcd12dcf80211f56dd8113370610fccaf800fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0ebc67fb0dd52f760c773f860c61d3620c0d30c80a318f1508f35af2089092cb0833f08107c4f17b074f616d074f5184069910f8068a02260611f02b060e4837053879fc04d9263802aad2c502364b0c00e490f200e34df100ddf2a3
  | 8, 1 => 0x687be4eb6820446d670c27f96673a3f3658d4dec653f837664fe0ced64ea79b163e0daa3632cf89862fdb38362df2e2261ea5a3f61acaf40611f4c95610435b360e2837260b4fdac60800df65f0070025d9313835c4f4d0e5c19f3645b642e405a718fc2586cdc5d57071c3855ca6f1f548865cf547a381d53f2a6e153a138d55146eedb4ddd2f934ceeee9e4b8bd0864b68370a493fdda948729a874732c7a146710d2045f211654518904744bce07c4127055141063c8740656172404f1c0b3f2081f13ef803273e050c1e3dd5d1c13d79f0be3d64d1663d4653de3cecc7523c5a87423a93fdb639b58883378e462f375cae6736a4a3bc36749073360eea82
  | 8, 2 => 0x9f1e214a9ea809f79e937c8b9e87d3649e2ebeaa9d88b8ae9c5f7a039c2db8489a2e810c9980045f96d0746a9676bde995cf9faa95a5e4029510fdda9501a08593ed392e92e93b1e923e8a8f9222e77090bdf7528ed83cbc8e6174548dbb17a38d6196138c564a1f89aaf21e878bfb7786ca8c49847d64f5847427a684515c6283f51b8582fcaaae8162dfe38065600a800163fe7fd0a08c7f3218677e1a41d17df89e587d7af2fe7cd1c3137ba115fd7b9511f57b42f7367b06891277e7dc9d769239d87583527674c2d76b74b531aa73f5bfea73d8428570c409cc6ff842d26fdfd4706fdeeb236dbc6b376d9071996be756ea6aa615616a43e066696c7d4d
  | 8, 3 => 0xd292fa8ed20732cdd12c9509d037d80ccfa4eee7cf2bfc21cdaa8891cd087d4bccf7257bccf611f9cbf8a2e1cbc2a3a1cb4cccc0caff024acad798a1cacc134fc8d4d1d4c7b2b977c6961c3bc5b466f5c439c78cc401c7bcc3fbbc62c319c056c28895cfc2838668c23db30dc1c961a3c1a17268c11ea7c2c0847af0bf932072bf203be4beaa9bedbe46a967be137c31bd803bb0bcb2b5c1bca839f7bbe65413bb57e24fb8d96746b8acea46b893fc46b87c35b6b64c94f2b2f317fab1c03c6db1209a82b074c118af18598aaec60e88ad2b887fac03c689ab658904aa179779a854886da8249728a7d6ccb2a624e046a445f1fca390573ea31aba40a11191f4
  | 8, 4 => 0xff4ee851fbb07c3ffb7f6cb6fb443382fad91c3efa8ae9a3f9cf5244f98822def76ac41ff6b1a46cf6288c93f60d202bf4d53b27f3f7ad9df3b5d1abf3481209f2d294c6f2d2750bf284aa95f2721ab8f110d2ecedd61869ed407379ecdca221ebbf6fd7eb937f53ea52f08fe87f2d23e79942e3e682d354e5b9d19ce4f1973be42de242e2b31bb3e2a438f4e1f7d916e1daa23be052c65fdf752a01ddcd5c28dd82e64bdd4e61d9da3e4308d9ce1a0cd8a178c2d85ec19bd7a55292d714b7dfd70629ebd6d9413cd544fd3ed4faffb6d3803890d3360f72d2ef6187d2cc32a8
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x141010e10112101161010a101061018410102101000000000184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1110
  | 7, 0 => 0x11211227943287421210211652241132
  | 7, 1 => 0x111411a41a112275162342417231a112
  | 7, 2 => 0x13132172227619801213012225215212
  | 7, 3 => 0x2972622811121235a11191221a242222
  | 7, 4 => 0x22222229221149122650277821352121
  | 7, 5 => 0x147a198401222146295232a102071a15
  | 7, 6 => 0x2aa292321281a115182221242110221a
  | 7, 7 => 0x92253232125421811021222282162122
  | 7, 8 => 0x1121225181206122191271111115466a
  | 7, 9 => 0x12447912224a1222511211774081419a
  | 7, 10 => 0x8819092212822a1156112a028231a122
  | 7, 11 => 0x2122a422227a3638121231121411111a
  | 7, 12 => 0x14151173012421182122922621121415
  | 7, 13 => 0x8432aa112291021262752a1399212222
  | 7, 14 => 0x1162112171131911226aa6142261362a
  | 7, 15 => 0x2878
  | 8, 0 => 0x22212111921712212212196111232115
  | 8, 1 => 0x111211111111489118152211171a2111
  | 8, 2 => 0x912522822111214921411a2215121111
  | 8, 3 => 0x1161311a1311219211181115112116a1
  | 8, 4 => 0x242118711271111221a2211821112126
  | 8, 5 => 0x22121222211112112111321211121111
  | 8, 6 => 0x11512415221121111211161273142211
  | 8, 7 => 0x1121a642112131111211191121279222
  | 8, 8 => 0x1212126718123811425112a211a12112
  | 8, 9 => 0x227122221612111223111121
  | 9, 0 => 0x1111111
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 60 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 60 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 599 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 599 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2294 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 2288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2294 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))) (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 (range_split z7_1696 z7_1712)))))) (range_split (range_split (range_split (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)) (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 (range_split z7_1840 z7_1856)))) (range_split (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))))) (range_split (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 z7_2064)) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144)))) (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 z7_2208)) (range_split (range_split z7_2224 z7_2240) (range_split z7_2256 (range_split z7_2272 z7_2288))))))))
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
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1172 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 1168 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1172 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576)))))) (range_split (range_split (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720)))) (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))))) (range_split (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928)) (range_split (range_split z8_944 z8_960) (range_split z8_976 (range_split z8_992 z8_1008)))) (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (338863815267536374702705086711755440128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112382__k11_aux

theorem PEqualNP.Outside.V_meta_112382__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338863815267536374702705086711755440128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338863815267536374702705086711755440128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112382__k11_aux.upper, PEqualNP.Outside.V_meta_112382__k11_aux.lower⟩
