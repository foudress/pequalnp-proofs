import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131949__k11_aux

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

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x3333888833338888333388883333888833338888333388883333888833338888
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xbbbbbbbb88888888bbbbbbbb88888888bbbbbbbb88888888bbbbbbbb88888888
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xc808c808c808c808c808c808c808c808c808c808c808c808c808c808c808c808
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x3333080833330808333308083333080833330808333308083333080833330808
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xff338888ff338888ff338888ff338888ff338888ff338888ff338888ff338888
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xff33c000ff33c000ff33c000ff33c000ff33c000ff33c000ff33c000ff33c000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x3b3b3b3b080808083b3b3b3b080808083b3b3b3b080808083b3b3b3b08080808
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaabbaabb88888888aabbaabb88888888aabbaabb88888888aabbaabb88888888
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf033f033c000c000f033f033c000c000f033f033c000c000f033f033c000c000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x3333bbbb333388883333bbbb333388883333bbbb333388883333bbbb33338888
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff330033ff330000ff330033ff330000ff330033ff330000ff330033ff330000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xff33c808ff33c808ff33c808ff33c808ff33c808ff33c808ff33c808ff33c808
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfa3bfa3bc808c808fa3bfa3bc808c808fa3bfa3bc808c808fa3bfa3bc808c808
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x33333b3b3333080833333b3b3333080833333b3b3333080833333b3b33330808
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff33aabbff338888ff33aabbff338888ff33aabbff338888ff33aabbff338888
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff33f033ff33c000ff33f033ff33c000ff33f033ff33c000ff33f033ff33c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff33fa3bff33c808ff33fa3bff33c808ff33fa3bff33c808ff33fa3bff33c808
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_19
def pairsG : List (Nat × Nat) := [(0, 16), (1, 3), (1, 17), (2, 3), (19, 3), (18, 16), (19, 17)]
def r1sG : List Nat := [0, 1, 1, 2, 19, 18, 19]
def r2sG : List Nat := [16, 3, 17, 3, 3, 16, 17]
def mpG : Nat := 0x7f
def pool6G : List Nat := [20972645126160]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x39776525
  | 3, 0 => 0xee7bbcbb7b147c0a59ab6d0b29373b812468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30003f000a80008c000ca000a0000ff0000c0008
  | 0, 1 => 0x50005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148313736143145314334323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfda878ac3f870
  | 0, 1 => 0x29
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcbfcd1abc6b29a
  | 0, 1 => 0x21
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 32), (1, 3), (1, 33), (2, 3), (34, 32), (34, 35)]
def r1sG : List Nat := [0, 1, 1, 2, 34, 34]
def r2sG : List Nat := [32, 3, 33, 3, 32, 35]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37529996763168]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000c0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35aae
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 4 := by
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

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (7, 3), (6, 14), (7, 15), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15)]
def r1sG : List Nat := [1, 2, 7, 6, 7, 9, 10, 10, 12, 13]
def r2sG : List Nat := [3, 3, 3, 14, 15, 11, 11, 14, 14, 15]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [7726763803395]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831c37a35
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe398ffe77
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_19

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 18, 26)] (by decide +kernel) (by decide +kernel) low_19

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 16), (4, 20), (6, 14), (8, 24), (10, 14), (10, 26), (12, 14), (12, 28), (18, 16), (18, 26), (22, 20), (22, 30)]
def r1sG : List Nat := [0, 4, 6, 8, 10, 10, 12, 12, 18, 18, 22, 22]
def r2sG : List Nat := [16, 20, 14, 24, 14, 26, 14, 28, 16, 26, 20, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24284115243024]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000f8cc6f34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfabafccd6a74
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 32), (1, 3), (1, 33), (2, 3), (7, 3), (4, 36), (5, 37), (34, 32), (34, 35), (39, 35), (38, 36), (39, 37)]
def r1sG : List Nat := [0, 1, 1, 2, 7, 4, 5, 34, 34, 39, 38, 39]
def r2sG : List Nat := [32, 3, 33, 3, 3, 36, 37, 32, 35, 35, 36, 37]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049113624608]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd63df4c5
  | 4, 0 => 0xb8e17c76a71197399b5b93193e9727f529f1a578
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000055aa000000aa00000000fff0000000f08800000088ff00000000f5000000f5cc000000cc
  | 0, 1 => 0xff000000cc3300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x9406424684240744065424034
  | 5, 0, 0 => 0x24064
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5a9a5607fe70a10f80ff9f98
  | 0, 1 => 0xf98067
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4a1b5e01ac6031afe5ce131a
  | 0, 1 => 0xfffce5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe8dbe48cc694e452b6f5a4a5a0788b9776e5fe7b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00, 32, 40)] (by decide +kernel) (by decide +kernel) low_35

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 32), (4, 36), (6, 14), (10, 14), (12, 14), (12, 44), (34, 32), (40, 32), (38, 36), (38, 46), (40, 44), (42, 46)]
def r1sG : List Nat := [0, 4, 6, 10, 12, 12, 34, 40, 38, 38, 40, 42]
def r2sG : List Nat := [32, 36, 14, 14, 14, 44, 32, 32, 36, 46, 44, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [41945290252320]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdbeeb815d9456f18c59b7b697bc1298c528307633677dc1a2cf1c653
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000001555682800002828005500000055aaaa0000000154000001540280000002800444400004444
  | 0, 1 => 0x2aaa80002222111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x92504325843250432074250643504432104
  | 5, 0, 0 => 0x32504
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc903f336347fc0cb8030b4c
  | 0, 1 => 0xfcc4b3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc101cf3e1c3fe3e3ce3ca1c
  | 0, 1 => 0xfff5e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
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

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 3), (1, 17), (1, 33), (2, 3), (19, 3), (18, 16), (19, 17), (34, 32), (34, 35), (51, 35), (50, 48), (51, 49)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 19, 18, 19, 34, 34, 51, 50, 51]
def r2sG : List Nat := [16, 32, 3, 17, 33, 3, 3, 16, 17, 32, 35, 35, 48, 49]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294993039376]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 2
  | 4 => 30
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f65905612358432
  | 4, 0 => 0xf15dcd35e699bededcde0887db7298d8d78967f2d6f10ce6d27acdbaca590136bfdf271ebd24869cb6e75c00afd44010aedbda01a1339b28a0f48bed983bd00a937271818c28266382ae15677316d6a0621d603f61cab86f56db41cb520f28c84de376ad474c420c3bb626921c64d09610e45b99077cdff9
  | 5, 0 => 0xdc4a32a1d90fca06a79123efa20b34f19e9958d15da7211357b2db944213af592e5ade2926366b08236823630dda68c009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000000f00005000500050005f000f000f0000f0005000f0005f000f00000000f0004000f0004c000c000c000c
  | 0, 1 => 0x7000700070007f0008000f0008800080008000800005000000050000f0000000ff000f000c000c3000300030003a000a000a000a
  | 0, 2 => 0xf000a000f000ac0008000c0008a0008000a000840004000400040000000030003f000f00080008e000e000e000eb000b000b000b
  | 0, 3 => 0xf000c000f000cf000f000f000ca000a00080008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830188203
  | 4, 0, 0 => 0x118144118a943011349180d421909411a2d41181041180f45180d4138c04119a941180c4100ab4519094301074218054
  | 4, 0, 1 => 0x101ab4c9808491808455cc0451818411a09415cc941181645010b42180d41212b411815410cc04518054
  | 5, 0, 0 => 0x2b98085008c06a0146021046020aa011909400ae60208c0435402021682344085168c0428046015004301082301095
  | 6, 0, 0 => 0x118084
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff9c05a8ffc0ff8fe00ff83fe0
  | 0, 1 => 0x5aff9c0a50062318fffe0007e95c
  | 0, 2 => 0xe7739c0a5016a0007ff40fff295f
  | 0, 3 => 0x3fe0ff82940
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1931894a0ff9bce2fe12c624c64
  | 0, 1 => 0xce6fded319020239dbe76ce6ed7c
  | 0, 2 => 0xf7f4c64b5b00000627e76b5f3fff
  | 0, 3 => 0x3dedfffec74
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 17
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe48ad369d9ab9915cc90d529c5df4773b38cfa0daa0605f47cc41cd67b86ee1675f5244241bbdda941107ce12bddbc3229c5ac2a2860a6b426286bef0a1d94d3001e4523
  | 5, 0 => 0xe49a92e5cc3cd03a9e4f78d69c3a66817edf20c877ee62684b5405dd4ae3d7b6459eb59a29c5ac2a18e3986409463f30
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21010a1014010100001061010000081101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5273a6128b448
  | 5, 0 => 0x6d96cb2db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (8, 24), (10, 26), (18, 16), (18, 26), (34, 32), (40, 32), (40, 56), (42, 58), (50, 48), (50, 58)]
def r1sG : List Nat := [0, 0, 8, 10, 18, 18, 34, 40, 40, 42, 50, 50]
def r2sG : List Nat := [16, 32, 24, 26, 16, 26, 32, 32, 56, 58, 48, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [215454588944]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553fb7bbcbdfa2d69ab987ff54453292ae142ed1435e1d5f388d1bd657a30d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa080a080a080a0801400140014001682800002828000000000005050505a0a0a0a0000000140014001400140202020202020202000050500000505
  | 0, 1 => 0xa0a0a0a0a000a0141414141010101080808080808080d05050505050000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x35214b5214a5214352948521435724351645214432104
  | 5, 0, 0 => 0x35214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffcc73c3003ffc038ce783cf
  | 0, 1 => 0xfccff8187ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb2c4d3f3d03dfc2b2ca280c2
  | 0, 1 => 0xfeefea5d7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 16), (1, 3), (1, 17), (2, 3), (7, 3), (19, 3), (4, 20), (5, 21), (6, 14), (7, 15), (8, 24), (9, 11), (9, 25), (10, 11), (10, 14), (10, 26), (12, 14), (12, 28), (13, 15), (13, 29), (18, 16), (19, 17), (18, 26), (19, 27), (22, 20), (23, 21), (22, 30), (23, 31)]
def r1sG : List Nat := [0, 1, 1, 2, 7, 19, 4, 5, 6, 7, 8, 9, 9, 10, 10, 10, 12, 12, 13, 13, 18, 19, 18, 19, 22, 23, 22, 23]
def r2sG : List Nat := [16, 3, 17, 3, 3, 3, 20, 21, 14, 15, 24, 11, 25, 11, 14, 26, 14, 28, 15, 29, 16, 17, 26, 27, 20, 21, 30, 31]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387938615312]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 23
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7062e6e6
  | 4, 0 => 0xe8741dab91653db0487b4f311f8dd9c4
  | 5, 0 => 0xffd187def14c2e50c08c85f6a9e72701a3ecdfd3a0a9a5ce9faf90669bc8334f9036e5af8c33a7a08aaaef80887f5fa964ff95c964d175ab581c1fef2c11b02827b9bfe11f770f191e7c3eae1c99057112b3f5a80b8737db09767475
  | 6, 0 => 0xe39fa026b98e8086b41bdfa3aade5e7092b4184b7f5dffb97dae4e12170d0f4214e17f6b0d59fc0a
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffccccaaaaaaaafffff0f0ffff0000ccccc8c8ffff8888ff00ff00ccccc0c0
  | 0, 1 => 0xcccc8888ff33ff3333333333f3f3f3f30000fffff0f0f0f0cccccccc88888888
  | 0, 2 => 0xeeeeeeeefffffafa44444444bbbbbbbbffffaaaa5555555500000f0f00005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x288294204084384064290234
  | 5, 0, 0 => 0x20549aa902c3354815268b32054d5205526a90293454815260a40a92f5239493285466ad481480ca5204cd52058932854942d4440a92a5205285
  | 5, 0, 1 => 0x102aa35481521aa53852650a9325ad8a40a54a40a64a4728cd5
  | 6, 0, 0 => 0x3902a499a640a92660054932d4052052650102a335481524cd60102a4a14132054950102a4c948155d266
  | 7, 0, 0 => 0x40a9265
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0e338aac1ab6fff03f0ff00020ff00330ff0023000ffc00ff00330
  | 0, 1 => 0xff0023000ffcc700f1cc7f0f1fd700fffdff0f03d0ff0e338aa00230
  | 0, 2 => 0xffcfbbefff1bf6550e108aaf1ef7ffc1ab6553e549000fc0f003e549
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffaac3abefffd7c5ffa94c5cc5eb3affebeffccfff00cc5c300
  | 0, 1 => 0xcc4aa3afffffc533a14c5f3f57c50056b3af0f43c0cc5eb3a8842a3a
  | 0, 2 => 0xeedfbbefffffff441c100bbe3effffebeff553c541000283a0014100
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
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
  | 4 => 3
  | 5 => 44
  | 6 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x4ad21f26138ca19605caa416
  | 5, 0 => 0xfd51d08bf8373a24eea19148e2870527e0c3f1ace05b7550d8f0e129d50d9a65cd39c9f0bf277857bcfbe880b833ffb7b1657ad7af39eb00ac12b6d8a4249164a2d535a59188df508b2aac9d7f95d5887f482aa17bcf2fcb76bb625776585455678271715e2e0e305c3648b85192c0e74f6731104e744b384bb984cd492843f7472e25f7466d415d4536ca053fe406063ace81602d0c83e025c8b7271f16380d1eb997e31824b9701806b9a7083a5e55
  | 6, 0 => 0xea902df2e269044ad5d7a2ceceef2316c730a122c3e14ac6b96ea3a2b762f0afaacb8ff0a78f08149dcd98c6974979bd8fd54a8789b3f04d62f72036599be9b2569c8b90564c935634b0cb8f2c356191258c480e21a8620b202fbf561f16380d1e29e5df09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc11010000420200000004000708080002100001922020000000c000308000006101000802000003840000608800004010100000004000000020860900410c1201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x820
  | 5, 0 => 0x83d4251dcd1a8cb1a0c5635845096a4a0e231483
  | 5, 1 => 0x4acd073c6349587
  | 6, 0 => 0x384e7084e1b84e10c4a1084e13843129c2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 32), (1, 3), (1, 33), (2, 3), (7, 3), (4, 36), (5, 37), (6, 14), (7, 15), (9, 11), (9, 41), (10, 11), (10, 14), (12, 14), (12, 44), (13, 15), (13, 45), (34, 32), (40, 32), (34, 35), (39, 35), (38, 36), (39, 37), (38, 46), (39, 47), (40, 41), (40, 44), (42, 43), (42, 46)]
def r1sG : List Nat := [0, 1, 1, 2, 7, 4, 5, 6, 7, 9, 9, 10, 10, 12, 12, 13, 13, 34, 40, 34, 39, 38, 39, 38, 39, 40, 40, 42, 42]
def r2sG : List Nat := [32, 3, 33, 3, 3, 36, 37, 14, 15, 11, 41, 11, 14, 14, 44, 15, 45, 32, 32, 35, 35, 36, 37, 46, 47, 41, 44, 43, 46]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [43049113624608]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 4
  | 5 => 222
  | 6 => 205
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7b4404de77182d48f29bfa856
  | 5, 0 => 0x47ed608b465417d646443aa945bf42a244a5354c44363c4042aa1bc240ad272b407739ff3e56338c3e31d42e3d11e3c83c689edb3ba04c273a9251ee39685de5371896cc363c0fb135a2d593350a50a032d171dc30a9892e2fc8e6642de2532f2d7670822ca4a0512b3ae9632a1e13e32a156ae129d8db79284887fc27a6c794230353b71f9721ad1a53dce419fcdcbd19a50bc1186b468a1811eb5b17ee37b116ef7ae016c3b206169e63a515994b1114fc8c911265ac1711fb318c111f5dfb0f8615460f527b160f49110e0e10540d0db932610d7c2e290b871e88078830fc0715b17205fe0fbf05bb4e1705934920056b8507038961d701e8c12e016b8641
  | 5, 1 => 0x8c0fe4ea8bf7a0a68bb319d68b9a07e18b7d4dd3876feb4b871c102285d467c0811014b37fa6dc4d7e356b377cbc1f9c7bde9db279d81b2479aaad7776397b3875a765f0759e8293741dbda073d0b54572939c637208514670b0f4006ec688d96e46a12a6ce020e06c6d4c3e6b3fdad06b133dfb6a9c9a1a68cfb73568bae2d4688b6ab8682df6cd6813567f6762bdb16595dacc658da4eb6407865b62e890cc61df72e560bf0e135e495eb15ce592ca5b27b0ba5a017e9159ba30df5999a61a59045b7258f275c3573bf773572592de56e596d5562cb367555eabc154cc055154070b6752ff226c527452c151a0f26b4f39491a4b51d0164a5e251048dd25c2
  | 5, 2 => 0xd836bafed82c6218d73226bed6da55c2d5c7d25ad5560022d5506f78d18d0444d01309cbce4803d2cd3c6ef5ccbb5f47cc7bf048cc0a4118caee7c62c8caa0a3c5880267c44398a1c3943823c33359c0c27db233c16a58aec07fa09ebe3c19d8bca2d123bc33177bbbb2fb58b70a2e66b69b6b44b4d30745b4a4ecd9b4a0e42eb1ef0574b1803c73b16b1070b05a8f3fb022228faf55a416af38023daeffca5faed9a988ad675019ab9a6d34aaa492c5a866ffeda8446f49a225fb69a16a9caaa0e6a185a039c5659e30c0419e184a1e9dfda4ce9c2757e19bdc6e86982961c096aaf78595e5dafa958e356c946677cf92abfe9190c6f8258fc078538ef3028e
  | 5, 3 => 0xfed4d303fe7db157fe461d0efd07f01efc23210dfb8d4e71f9be67b3f8f81847f804a027f77ae0edf5b4e078f44de0cdf4410484efb81920ef0a9c04ec99d77fec6eee8ce951ac40e8bd0804e6fc3c38e69f2c6ee43552a9e24e2be1e1be5abce0ed3e26dea72485ddb8521adc867b60dafa6559d98186fa
  | 6, 0 => 0x4630b0084617139e45e89c56449ae7594088e57a3f42ac8c3eeadb903c6da0a33adc66a73950ebeb36b08dcd3654b14c35ad773a348c761633ec86d532acd74430db26712ece6e812d532f8b2ca0dbd52ba0e59d2a8e38012a156ae129ce8d86284887fc26cd203e26aa7e1223f7e92423941d5b237793bd21de4b08204879841f7033c91e8492181bd883b61b5a941e19fcdcbd19e066be187d2c3917fe1360176629e416b4c83a14bc681a140214ae137fdc2e12ef853512a2c9fe125502071119c33210d5e7190f49110e0e7023560d7c2e290bde243f0bca58cb09e86dfb097b227806a6168f0641460f0628cfec05616d1d053fdb7b0514ee4f0352024a
  | 6, 1 => 0x958f6af294ef92c1934b6f31928d035a915af28d8f1eaed38db76d598a37eba789bd03a788ec114188a6b89787ba674d87659d5886e3004085a5f0788500d32e84ed1f227ffebd7f7df175d97db4ea9f7cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27b86ccb67ae4eec479baf3737620d9db7533efca7436c2fc741dbda07167d63b6f9af3566e5a50326dfce96c6cee0d7a6ce020e06c512b576b6a5fa76b4aab856b133dfb6975341167dfd0b46743c27a66e558d1651875ec60e36d7160b4f6296068775b605f724c5ec168625cf4857d5cb65ad25ac8c95f555eabc155070633532edde452708fe250d3c3544f36a8fa4c7768a74970cc8e476d35a8
  | 6, 2 => 0xefb05c7be951ac40e645f105e4de95fbe3be9f8ae1e8a0f2e1ccd6d3df139509dd60eb97dcbcbfbbdca57dcadc5b3683da8bdfaeda270f2ed975ad84d8bda17ad73226bed628af5ad3f84a55d2ad1fe8d1e22b2cd0e03d03d08351f3cfd813ffcf99e309cf73437fcec1e1d5ce0b311acda6609accf4fef0cb56f506c71db7fcc68e8239c6174aa0c5880267c275257cc1d923f7c16191f5bfbf85dbb98a0a69b7e37ecfb6f3b1b4b656a56fb6522288b4931f91b37fd439ac515e29aa0e7879a835d8cba8076183a7a8cba9a617fd35a3ae2370a37fac28a145a79a9dfb7ec59db35b619a96359898fa57c198cbe07998c5d9dc975c592f96fefd9496aaf785
  | 6, 3 => 0xff34a24cfd67bf67fd31b98dfb2154dffa8c0fccfa0b22b5f8bf2ce7f7665bf7f71d06d6f69f542df389fb4df365579cf34f8eab
  | 7, 0 => 0xec19ac9ce9475e4dddfd62dfd975ad84d37ae575cec1e1d5ccf4fef0cb56f506bcaa8a549836724196aaf7858151f4be7f3856a27bde9db26bca2ef067219c703f42ac8c3c6da0a33c08d0233b576e792c66de410bf0396e058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc3c30000c3c3ff000000ff00f0f000000f0faaaa0000aaaaffff00000000ff0c0000ff0cfafa0000fafacccc0000cccc
  | 0, 1 => 0x55550000555500ff000000ffcccc0000ffff333300003333ffff0000ccccf0a00000f0a0f0f00000f0f0cccc00003333
  | 0, 2 => 0xaa880000aa88ffff0000c0c00f0f00000f0f0a0a00000a0a00000000ffff000000003333ff000000fc00f0f00000f3f3
  | 0, 3 => 0x333300000000fafa0000eaeaf0f00000c0c0f0f30000f0f3cccc0000cc88ff000000cc00cccc00000000f0c00000f0c0
  | 0, 4 => 0x50500000505cccc0000c8c8aaaa00008888fcfc0000fcfcc0c00000c0c0fafa0000f8f8cccc0000c0c0ff000000f000
  | 0, 5 => 0xffff0000cc88fafa0000c8c8ffff0000fafafafa00000000fff00000fff0fefe0000fefec8c80000c8c8cccc0000cc00
  | 0, 6 => 0xf0f000000000fac80000fac8ffff0000fcfc303000003030ffff0000c8c8555500004444f3f300000000f3f30000f3f3
  | 0, 7 => 0xffcc0000ffccffff00000c0cbaba0000babaf0f50000f0f5050500005555eaea0000eaeaff000000ff33ffff0000f0f0
  | 0, 8 => 0xffff00003333aaaa0000bbbbf3000000f300554400005544aaaa0000aa8800ff000000f0aabb0000aabb030300000303
  | 0, 9 => 0xaaaa0000fafa00ff000000cccccc00008888fafa0000aaaa000000000f0f0c0c00000c0c0f0f00000c0cff330000ff33
  | 0, 10 => 0xffcc0000ff00bbbb000000000033000000330f0f00003f3ff0f00000f0c00f0a00000f0aeeee0000eeeeff000000ff0f
  | 0, 11 => 0xf0f00000e0e0151500001515ff300000ff30ff000000ee000f0c00000f0cff3300000000aaaa0000a8a8000000003f3f
  | 0, 12 => 0xfffc0000fffcffff0000ff00000000005555fffa0000fffa00000000ccccffff0000aaaaffaa0000ffaaffff0000eeee
  | 0, 13 => 0xcc880000cc8800000000f0f00f0f00000000111100001111ffff0000ffccbbbb0000bbbb005500000055eeee0000aaaa
  | 0, 14 => 0xfcfc0000cccc0000000000ffffff0000fff0ffee0000ffeeffff0000ffaafcfc0000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc244044061838440c14004406080804
  | 5, 0, 0 => 0x10a8e26a2cd01120141860830aa8b126420e5022400e26a0c301123141863000ba860010a9252c1848418a18015284d43011200928b22240045061880008a2c4801e3943091a10628b0c280045
  | 5, 0, 1 => 0x6184a608a2c31d003d41863a012a86121061350c9118426a180043e5545864424028b0c250845168048008a240041c4943011200fa8b0c78e805061848c28a0c31c00114186126c228b34002155
  | 5, 0, 2 => 0xc0079526a0c3016031458612647aaf0c2400450c7400424a2c32e120145861200a2ad0cb0480506ac3004ea0c32a12a5458612a0228b0c74c84516180042aa0c309189d4586022402890010f8e5
  | 5, 0, 3 => 0x16684801ea2400f1c4d5a863a0022830c9118f516184804ea18500084d419a12012a830cc02345661808900a184801e4943100010928b0c2403251668e8008a0c00f2a3941863a106286622420c5
  | 5, 0, 4 => 0x6184ba18a1820c3e55418630106286022461f51618f0900a0dc89001145863a0022861a0021557019b8418a180891a01459a12642283561808c50c2400f3ea0c336120145860094aa8612642125
  | 5, 0, 5 => 0x61848082a2420c3e3941864612028b7e18215516fc30112af83090011448d00107283342420c506184bd18a2c31000114186780022830c011a75342400424a0c30900ed500900109a8b120128e5
  | 5, 0, 6 => 0x1618e804aa0e289083143090010928b0c25d0050c2401426a2c31800114186125c62830c240445161848086a180042a4d45ab0c040283120024250c0448026a2c304185545860224628304002155
  | 5, 0, 7 => 0xcdc00496a0c4804e39458612652a86123400f516184802ea184804e4d418602025283402400f506180a318a0c300092545c80c2422830c00aa75061848418a2c484183963861210fa830c240465
  | 5, 0, 8 => 0x61808c2aa0c480093945bf0c247a8b0c26684516684804aa0c3094a31458602011a863a002135161848008a2c31d08314186982462861201292516fc31d08a58309003d43091e30fab912002125
  | 5, 0, 9 => 0x6106151ca2dc8900115f861210928b0d304805060448c1ca2df863011558602009a8612023125661848008a1820c2a4d430112309a830c268a95061861528a0e80900114309013c9a8b0c2478c5
  | 5, 0, 10 => 0xc2420c3ea0c31d003d4186005caa8b0c00a9451618484aaa2c30009514d0900109a8b342420c5121060e26a2c353001145860200aa830c0025250c25d0026a18c00084d4309083092830c044a65
  | 5, 0, 11 => 0x177048008a0c300096d45861210628b0c911845b41848418a0c32e120141821200228b0c2404651618480b2a184802e4d43090012c28b0010a8e5175c30908a184d6083145811200728b7e184975
  | 5, 0, 12 => 0x6180252aa0cd09003d41861202f2830c240275062478c1ca2c3013a01418614106286123c6135077448418a0c30900c9418630007a86020119357019b801ea1848d0849458600124a830c3c6155
  | 5, 0, 13 => 0x5863210aa860200a93506240251ca2c301126541a01210628b120024e50c2402526af83000855459d0010728b0c2528c506180b000a2c3001e5545bf0c252a8b0d7c0045
  | 6, 0, 0 => 0xd5860201418602240136000c30418557103120020e6000c30112314186482420c606180804611b1061200213606184801e3185830c2400f606fc309003d818612026846700c3090011b08612002136c00c3090011818654240046
  | 6, 0, 1 => 0xc26880084d8003121060e5061848418d181e40c0448060018484184d418612002126000c309740145ab0c24004606fc318001180030c600045061a88008558186126420c600e0337001141860226880606180042a4d830900109e36
  | 6, 0, 2 => 0x6fc309005d85861200c8466a0c30900118186128c20c606180800855818612002556002c300085573030c2420c6002c301120141c80c2420c6161920900118189a20020e60618480099585833424004606240041c4d818698240046
  | 6, 0, 3 => 0x618089009d80030c2478c5700c3090831b30b0c240046000c301008d4186120020c60619200461185830c24004606044800839800b120020e506184e80011830112002136079c309001181d70c2400468e0c30908318186120024a6
  | 6, 0, 4 => 0x702c3090011b00b0c240046000c30100554186480021560619201120185830c2402565618480084d800b0c740045000c34c12014186120026c6d62c3090011818612035046061848009a581861210615606184801e4d858612011846
  | 6, 0, 5 => 0xc0042a394003022400e55a0c301120181a4120020e606184b7083180060010a9352c0c3090011800b0c24c8450618484187d8006022401350c90480084d80030c00a9451618480085581860064215606180890065800b0c2400f5
  | 6, 0, 6 => 0x61808900a58186120108460618480092d800b34240045160c3090831b3030c00215606fc3090831800900107135000c309083140030c911845cc0c301120185837e184846062401908398586120021260618480098d800612002125
  | 6, 0, 7 => 0x619209003d8186540448060618480501185861274004606184ea0831818602b0480606180042bb58309008c2136079030900118309001061f66a2c3090011858612dc0046cc18480084d81ab0c2400f6700d00900118006120021f5
  | 6, 0, 8 => 0xc4801e395c03120020e60784309083180030c28004500184801e4d5c0612002136061980900118186120378460618480323d8586120020c6000c3001e555c030c0021560c2400427b985bf0c240046700c3011201800b0c240045
  | 6, 0, 9 => 0x58309001141860010aca60018484187d45e10c24004606184d108318006123400450618484184db8830c24004606184800901800b0c240255061b80900118186120118f60618480089db3030c2400f6c40c309083183090010a936
  | 6, 0, 10 => 0x2c3090831418612007956002df861211418600106156078430a00118186022400c607c8309001185830c002156700c309003d81bf0c002156000c300085545830c04480606fc301120180030c0448050619209001185e20c240046
  | 6, 0, 11 => 0x61848009d180030c24027507203090011b9830c24004606184ba00118189001060e6061980908318583120020e60c24004184d96830c24004616184d1001181ab0c0400461618480084d9f86120021360018480084d4186022420c6
  | 6, 0, 12 => 0x31030c002156c40c301120181ab0c2420c6160c31d001181e10c002156000c31d001141e10c044806061ba890011b5830c24004606184b7003d8586022400468e0c3090011818612014846
  | 7, 0, 0 => 0x6ac3090011818602240046002c30900114186134400460618480084d80030c2420c5c40c309001181e10c2400460618480083185830c24004606fc309001180030c24004506184b70011818612002156000c309003d5c030c240046
  | 7, 0, 1 => 0x6184804611b3030c240046000c48008394006120021350618480321180030c002155000c3011201418648240046
  | 8, 0, 0 => 0x30c240045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fa03cbf817f8003e03c1e1518756fff0000783ff8203e3cfed9fa1998
  | 0, 1 => 0xf573c5487e807ff3f7fffe605e667fff0ccc054785403e3c3e19fbe667
  | 0, 2 => 0xa8c3887ff80643c1c3c1e0000606000ffff8007999fc0bf0001f1e7f7
  | 0, 3 => 0x302000007c61f583e003201f1e1f7cfd0c88781060033f400001f1e190
  | 0, 4 => 0xf070c04e7e806402a002219fbf9f80f800c807c787c33f40321e05e000
  | 0, 5 => 0xfff0c8807c00643fffcfec1f00000ffafff867effff83e003219fa1800
  | 0, 6 => 0xf8000007c79e43ffff3f0001e060fff00c87ab86220fe800007f5e7f7
  | 0, 7 => 0xfffffcc7ff860202a3ceec1fbe1f9f073c5487c61f5bc0bfccffffe1f0
  | 0, 8 => 0xffff33385479ddcc0bcc01eae78880a8c38807e807c02a30eee6040607
  | 0, 9 => 0xa8f3fb07e806633f402201f187560000f07e0286023c1c3011e05fe67
  | 0, 10 => 0xfffff001d50000000000cfe0ffe6f0f8f0c87810781b3f73fbde05fe0f
  | 0, 11 => 0xf8c0e87839e0a7c0bfcc1e059e00f070f04781000002a302a0001fe6f
  | 0, 12 => 0xffffffc7ffff800000f153ff5fff60000ccc7ffe1d5beabfeadfff9fde
  | 0, 13 => 0xca80c88000787c3c1c00006046021fffffcc1d579ddc15401539fb8756
  | 0, 14 => 0x33f4333000001ffffffff87fffff7bffffead9fbe1f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9c35ac2fe07fe02bc294f4b598f5efffa232fe67fe6bff3fffd998bb9a
  | 0, 1 => 0xa53385081f801ff33177346674465fffffffd707c702bc3e3c19980000
  | 0, 2 => 0x58cc78d7fffd79543c1c3ea180e1e0005dcd00000003f03ff015e1f1e0
  | 0, 3 => 0x333a232ffe7fffabc3e3c15e7f1e5ccc5dcd7e07fe033300001581f180
  | 0, 4 => 0x30000e662ee696b31ebddf9fbfa8c058c07fe7fffb3316301f81f580
  | 0, 5 => 0xfffffffffe7fffbfffffffff94464ff0fff07fe7fffb3317735998bb80
  | 0, 6 => 0xaf0a0307e67fe6bffffffe4614060fffffffd299c286fce88cb7e7f5e5
  | 0, 7 => 0xfccffcd7ffd39fdef39efd5e7f1e10031840ef66ff7bf03ff01ffff5e5
  | 0, 8 => 0xfffa232ad663d7af03eb0148070805acc7af01f801956ff1efe2060405
  | 0, 9 => 0x5acdfef01f801ff3311635ff9cf7e000050d2060286943c1c3ffe7ffe5
  | 0, 10 => 0xfccffc03dfd11940cc00caa1e0e1faf0f8f02860387b7b37fbdf81ff9a
  | 0, 11 => 0xaf0f8f010990087fc3ffc1f81ff8050c070d7f9d11956b31ebc0000a1a
  | 0, 12 => 0xffcfffd7fffff940006101ff9fffe0005dcd7fff3dfffb3ffbdfffffff
  | 0, 13 => 0xccc5dcd0002c60143c080a4264021fffffffbdff3dfc04c0043bd98f5e
  | 0, 14 => 0x3bf3f7f4000001affffff2ff67ff7bfffffffdf9f1e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 118 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 118 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 118 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 118 then wireAt i else 0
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
  | 5 => 194
  | 6 => 225
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5e81c4ba5cb4e1d55ba028a859f8f59558ac8a7658771c2f582c12b057708a5757063b51550706334f0665304de326814d39824b4bfc22cd4a24966349b63bc448d063d348bdf19b4617139e4088e57a40116d303c16750c3b576e793950ebeb386450d237b58dac36dcd79e3517535a34f80ddb308ecb702f4da7ab2d2f73e82bf6e8582b74ad992a8ea8492786fa2a266ada6a2634fc9c2261619321cebffc1e8492181e52783b1e2cc11c1e0a5f821c3786351c25ddd2187d2c39171b592b159fa1db14ef6d5d137fdc2e12f3181e1119c3320e35ff030d245d2d0c678d7c0a85c51a09d10638084b91cd06bde076058fe46503c3dc72035bd33d030566b2
  | 5, 1 => 0xaa491925aa3fc014a85258b1a79633a7a75cf192a674ab1fa62ccca0a57aa85ca51d6ca5a3ae2370a1b2f6e69e105a449cc5f8c49cb1171b9c2082a89b6e96af98fa57c1954fc74a9540a3219464901493c45f89928514f28fa7c7938c322c8f8ba8b32c8b8311df8af2fe8985564996854236758500d32e828b68037f9aff607db4ea9f7ce331f27c1ba1ea7b86ccb67a6f9a68770e328a769e3ebb74bf80bf74b2041f73dc82a672e5213a7167d63b705073217026a4b66f9af3566ed965846b6a5fa76a51b0296a11d464693590696934769f67dfd0b467d2b1806616cfa265a59d67638c5347611226aa60e36d7160df8e6f605f724c5faeb4635f9de47a
  | 5, 2 => 0xfa0b22b5f91010c3f8e12eacf7acfa99f7740bb4f4260987f325453eef0954bded4bf6bfe871798fe7b08ef1e6504001e3bda8dce32ed9e0e20c0fa5e11515cfde7dfeceddfd62dfdb53cc3bdb3fa983d975ad84d685c607d51358c8d4755d58d4683811d450a32cd3f84a55d24569e3cec1e1d5cdbdb488ccf4fef0cbbff93acaa5aecfc89aecbdc68e8239c68b9890c444ff07c2b2f67ec16191f5c0f92673c0734fb0bfe9a7acbe6689a5bcefc264bb9bf1d4bb23209fbb023d6fba45c205b99cb93cb9844959b95abca0b6f3b1b4b625d094b6089c1ab5cbd4efb50644dfb3fef20ab3bfb798b2213450b00afe4fae73dcb9abe79f95ab9fb0c7ab8006af
  | 5, 3 => 0xff13b545fc8a108e
  | 6, 0 => 0x5580c95555659c3d53e31fd350ae33c75014fdb04ff25d8b4e481acb4d81105f4b8a6aaa49ad0c0e4775d636461675fb460f770545dc8d81443e8d7143aa6ef042be05b740f974af3d88d41d3d6e2c573c78bddf3c08d0233b576e793b388eb53b28c1d23aad9414395bdeed3752c90a37397a4e3683c5ab3645a9003602a4dc3478c61b33214405315a125c30d6ffe23029c4c72f9f757d2c66de412c24e0c22ac37c4c26e19bf922bc7a4a2261619321c36011210abe041facb8561db20a241bb76bd814f99a1c14de6d04117b9b0a115886ef112d08c50ffda3820f1d1a690bf0396e09c790d609bd6021058fe465058847cc05427a1e0311d78203015179
  | 6, 1 => 0x8f977ff88f6d2d8d8ebfa1028eb098a68e7b60388d9cd6c78bf6bb2a8bed52b38aafbc5e8a2872cb8a253087870a39e1855cdd6b8235250582168d298151f4be80538a1c7fec20777fa40e6c7f841ff87f3856a27df55b907dd631057db73d137b34c34d7a2ae742794e7baa791c2e5678fd1a207750c05c759fbe6d73d2db8873774c1c735d5bff71f6c46271992480704d23287031f6106eef96c16e9aaffb6d13ab906ccdcd166bf371d96bca2ef06a6fe81767cd6ed167918a2c67243b1367219c7065a59d67643bcb12626ee82d6199633c60e5074d60dbd0d8604338f95f507eba5e850c2e5ba028a85929e4ca5916ad99578aea25573077e955d9e047
  | 6, 2 => 0xd3ae3228d37ae575d0d157b6cfc0bdb8cf0cd2a7cef53eedcd6708c2cc33711ecb17515ecaa52767ca851d4cc93f6a5cc8a5e75ac13068fdc066cd23bfeb6912bfd1519dbe046eb8bdcaf761bdc60a32bd1a7810bcaa8a54bb9bf1d4b9c6c625b9942c85b942854cb8b5244fb83c4765b79f8e82b784616ab751b9acb317d927b2fcac0fb2de7331b0b497b9b0165ac6ae962dd4ae223ad8ab6c1705ab087c5aa892be35a8640d78a848e060a7be4e76a6972a93a67bfd7ba58c2fe5a50e284da426fadaa3e855aea3a686d7a2db35a49ffac4cb9fb6d0a99fa9b1759d8dc9e59d0893a99bc5e50598f2bb28983672419812195e9774e46f9725d84394d83cf5
  | 6, 3 => 0xfe2ebeb0fd811e5cfb6b3818fb1f86a4fae0e8cefaa79ad1fa4cf9fdf5a92930f3adac55f1ebed43ec8120f5ec224d2aec19ac9ceb7fc965eaf55d81e9475e4de9287a9ce8457dafe412e5d9e36264dde35cd0e7e34654cee2354b11e14790c3deaec489ddfd62dfdbed0874db51547ddb303c9fd7c2ee4fd70574bbd4755d58d4683e24
  | 7, 0 => 0xe2354b11db303c9fd0d157b6a7be4e76a2db35a4578aea2514f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42080804010180144020120404042080000a1010004202002040400000180c1100018a2020018404007080800210001022020018400000000800a100000000400384000000000000004
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 27 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x18cac594aa50c09194620206139c660148308820
  | 5, 1 => 0x81c231a86118c03019e53b9030b42b58da558da3
  | 5, 2 => 0x5952319161834f08a0e468869018c309c8c18ca6
  | 5, 3 => 0x946304901188c8680a733da300c621b5811b4ac
  | 5, 4 => 0x18c61435ac5516d281635224c00c1301c2608c0f
  | 5, 5 => 0x199a0585ac70d21880605940b480a15b16418823
  | 5, 6 => 0x1a3
  | 6, 0 => 0x398250846c6850579da54042d434a5194212b561
  | 6, 1 => 0x4206300c0109563524220a58129423814e31b201
  | 6, 2 => 0x235ed63046784a11b4ad084c1185632b42129401
  | 6, 3 => 0x940528c65094652b001114236a0835045508cc1
  | 6, 4 => 0x12dad01465098c50842368d251842329601504e5
  | 6, 5 => 0x6b42f02481295a3081a118da0294a52b461210a2
  | 6, 6 => 0x684211b5232c0a32c0a750543184a52b46108c21
  | 6, 7 => 0xb
  | 7, 0 => 0x1084a528425
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 222 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 222 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 205 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 205 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_51

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 3), (1, 17), (1, 33), (2, 3), (19, 3), (8, 24), (9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (18, 16), (19, 17), (18, 26), (19, 27), (34, 32), (40, 32), (34, 35), (51, 35), (40, 41), (40, 56), (42, 43), (42, 58), (50, 48), (51, 49), (50, 58), (51, 59)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 19, 8, 9, 9, 9, 10, 10, 18, 19, 18, 19, 34, 40, 34, 51, 40, 40, 42, 42, 50, 51, 50, 51]
def r2sG : List Nat := [16, 32, 3, 17, 33, 3, 3, 24, 11, 25, 41, 11, 26, 16, 17, 26, 27, 32, 32, 35, 35, 41, 56, 43, 58, 48, 49, 58, 59]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [56294993039376]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 4
  | 5 => 121
  | 6 => 114
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7c05570c3d78aad9f652da352b7e1d1
  | 5, 0 => 0x867228478515a6e08469bcaa829d838f7daeae6a7bf4df697a2f5a5a78d9023f765a7387728a884f7155830370b427ba6f02bcd46e552a7a6c3a7a6566878c34619488de61226b2c5c5b867e5bf860c45b8025f35b794efd5987b9e854379c63524200b15027bbbb4ed988dd482cc1fa47fa179c467be4b74603a9e6442637c943382a503e40bc233dff0b223d65b1c93d034b433b4e9bb93aab3fae39ce784a390d231e38685b0e3440e58e303772052d3f5296296f675e28158c9e255950ac1df278fd1d69f25819308bb1187b460916e1e88814dac1cf135e132a12948b9b0e60bc6f0db4d2390d84a7430a3946ef0875fcf0078a5091071215c0053ff4f8
  | 5, 1 => 0xff38ff98fbb9ab88fb266f2bfa7aba5bf8e44062f4e3ea31f223f341ea8e91b8e88cecfce80a6d74e64a2043e5f2232de3ac8f3ddc94c9cfda5625b6d91be07fd32e1e8cd31070efd0f9fb18d020af71cf4ebf75cbbfa0dec98468cac6dca62cc64e60d2c619ea27c53539a8c499b148bdddf961bc4281a4b9f2ac3cb9131867b706c3d2b6bc4bceb49efd4fb3325f1bb24a49d8a952a3d9a9267feda8a5ac96a786c670a63505baa3ceff7ea07b4c549bf082a39b5d21a298f4c05b94a7636e941edcc99375e46c9329308991715b768f0b79c88cff25338a975eb089eb17d9883a0366
  | 6, 0 => 0x903d756d8ef90e758b8e7110883e11d28663251d8587c4927f60166a7bb003667b7480207a2f5a5a795292f6734caeea7218fd217130ad8f6d380ad06b7b97566b26dd0e69e39a5d696d0a13672e3a6966851349604c94185e119dbf5dd032dd5cf4d2525c79341b5af908cd5a1c091959ec11cf58550ce054a8fd2553660379519c681a4a5987c1493f3d6247fa179c477190f744c40fa441a37f503f6479383c55fb0538685b0e3746d54d3452812731a80ded2f4793972c4877812af206371f67255c1ede9eb71c2b91e01afd6b9b19da406217a8273f1550288014fef9e0134e83c412948b9b0fd568ce0ed2da2109c863000931029207e169e40657c985
  | 6, 1 => 0xfdd207b7fb2b1550f9565e14f61500dbf43b0172f1474e22f055ff71efa8af33eea14fe7ecb12e3cea01995be8c92918e63fe7e1e3671ea8e25f6bebe021f484dd39fdbadd36efa1dceac13fdc502ae6dc3b20a1d9df5e0ed64c046bd33fcd0fd2ad4b35d0c36bd4cc833fdfca1aedeac72c658fc6ba47ddc60e5da7c4539c56bff5ee17bee07391bd4cc0b8bb78fa15ba64c9eeb453c10ca745ba1ea60b8ae6a576a76fa30732c0a15648f7a01711039d1f6fec9bdfa12a9b5d21a296800abe961dd61191d1d7ae
  | 7, 0 => 0xe4fac21bdf9b2bafcf7e460ec5e73fc9bb341e12a967b5099d544d899374a8b2908cb1e87d6da2186ecbae435bafac8c3d56226338da78c0104786800d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000f000f000f030f03a0a0a0a08080808303030303030303f0f0a0a0f0f0a0af0f03030f0f0000f000f000f000f00c0c0c0c0c0c0c0c
  | 0, 1 => 0x303030300000000f0f0f0f0f0f00005050505050505050000f0f00000f0f00000000f0f0f0ff0f0f0f00000000c0c03030c0c0303a0a0a0a0a0a0a0a
  | 0, 2 => 0xc0c0c0c0c0c0000a0a0a0a0b0b0b0b0000a0a00000a0af0f0f0f0c0c0c0c000000003030303f000f000f000f0ff0f0f0f00000c0cf0f0f0f0f0f0c0c
  | 0, 3 => 0xf0fa0a0a0a0a0a0808f0f0c0c0f0f0c0cc0c00000c0c0000505050504040404e0e0a0a0e0e0a0af0f0f0f0c0c08080000f0f00000000
  | 0, 4 => 0x101050501010505b0b0b0b00000000f0f0f0f0c0c0000000030300000303303030303030000000050500000505000000000000303f0f0a0a0c0c0808
  | 0, 5 => 0xf0f0a0a0e0e0a0ae0e0e0e0e0e0e0ec0c08080c0c0808f0f0a0a0f0f0808f0f00000c0c0000c0c0c0c0c0c0808f0f030300000000b0b0a0a0b0b0a0a
  | 0, 6 => 0xf0f0f0f03030000f030f000f030f00000000003030f0ff0f03030f0f0303303000003030000f0f00000f0f03030000f0f00000c0cf000f0c0f000f0c
  | 0, 7 => 0xf0f0f0f03030303f0f0f0f0f0f0a0af0f0f0f0a0a0a0a0000c0c00000c0cc0c0c0c0c0c0f0fc0c0c0c08080808f0f0e0e0f0f0e0ec0c0f0f0c0c0c0c
  | 0, 8 => 0x5050505101010101010101b0b0b0b0b0b0b0bf0f0f0f0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x140448840e1800540608084406080804
  | 5, 0, 0 => 0x200400818a50181003140880830c2820e044045281c09710a2838100594a010030aa940e044045020040c26a280800a31470724004291020040c5201c0801aa0c381003d47030e042281003460b5
  | 5, 0, 1 => 0xe0440430a1c0802c4d45200e0402940e040155061c08416a503810a1143810034fa8a3a04e0d51c1c0803ca1c080104d4887020042943a04e085281c08036a5038600214a0702680299061c0805
  | 5, 0, 2 => 0x1c1c0800aa1c0800a4d4a0100346281002078c51c0440418a2809c1091438100211a830e0420f5281c08044a04008187d43920020fa900e0401e5201c08010a1c0801a3d47070234228702004215
  | 5, 0, 3 => 0x28b038100a1c088084d45070214229056040085141c0aa10a1c08d082d43810020faa90e044045141c08036a2838600214501003112900e040055141c0a808a28381009d43814c2022a50e044045
  | 5, 0, 4 => 0xe0440446a643810021453402219a870c004135141c08044a403812e21480702202294061c0845641c08010a1c08d083d408808305a8100206315020068c30a2980010314a2f0e04028a0e0572d5
  | 5, 0, 5 => 0x281c0803ca3838100894a010014628a0e04d045020061516a0c381004d438100218a8702006985141db0808a283b000214503021062903a04e0850e040086aa2808418554088083c628e0e055085
  | 5, 0, 6 => 0x141c08444a1c0802a2d45390e056a8a0e48008502e000818a9438100354e8138205a8a0e042155281c08d08a1c09a002d5b870220228e020068c5281c0802ca40187020143811010fa83020060b5
  | 5, 0, 7 => 0xa061c0aa5061c0803ea1c080442d43817600428702006935288038100a2808d08314a0702e84294022020c5
  | 6, 0, 0 => 0x202838100218a0a061c080600283811a114381007040b6009438100215f0a061c0806141c08074219e8a061c08061404008083180140e044045141c080104d800e020040c5140c38100898e87020040b6141c09c10118507020043c6
  | 6, 0, 1 => 0x141c080107d8a3d0e0400862038381002180100e040085005018702014001002060b5141c0802e218381002060b614d038110118007020041351c1c0ae00218a030e040086002808808314007020068b5141c0880831851d061c0806
  | 6, 0, 2 => 0x14e43810021851d0e0400d67a280801031870702004046002818100314a1d0e040086141c09a00218a0a0e0400d61c283811011800a0200615514740803821850702b84046805038100218507020168867e2838100218503020040c6
  | 6, 0, 3 => 0x141c080822185030e057006141c080109185070200422600503810035400e0e0440451474080103185070200e0d61c1c080107d8007020041f50028e8138214a0a020040c6281c0803821800a0e04d0050e05700102d87070200b886
  | 6, 0, 4 => 0x1cf438100218007022020b5003818702014381002020f61c0c381002185070200442600280801a31600a0e0400867e2838110118507020068c60e04008082d8014020040c5002838100894a07020040c67c283810021870a061c0806
  | 6, 0, 5 => 0x141c0c110118501002063c6141c080110d85030e0402d620503810021871d0e040086001c088083d470a0e0400d60004008186145030e0440461c5038100218a0702004136282838100158a0702b800867c38381002185030e040046
  | 6, 0, 6 => 0x383810035451d0e044046281c0801011928a0e040086000c381002d45340e040086005038100154539061c0806282838110118507022023361c28080103185015c0040c6207438100219e8a0e044046002818702114187020040b6
  | 6, 0, 7 => 0x141c0801a118a0756040086
  | 7, 0, 0 => 0x2808010314507020040c60028381003540140e040085141c0803821851d0e040086282838100219e8a0e0400860028187020145030e040086001c080102d400a0e044045141c0801011800e0e0400851c283810021850702b80086
  | 8, 0, 0 => 0xa0e040085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf08f02007907e7e8228080064079ff08f3ae79d781003c83f01f9bf860
  | 0, 1 => 0x3200007fff81017dd71461ee1fbf000fffffff80003cebcfbf411475c
  | 0, 2 => 0xfcdf02050451f7c0000e39ffff86000003cf87907effffc3041ffff860
  | 0, 3 => 0xfdfd0450103f37f0c1e11e0405f75c1078479d73fffc0801ee0000
  | 0, 4 => 0xf70c51d1d00003fffc080064079f032000007b8628c0000f3fe11e040
  | 0, 5 => 0xf08f3ae7e6ffdf3c23c081e11e040f08f0207e6f8103ce80001411475c
  | 0, 6 => 0xfff000007907e000003f7fe75e7df000000078479f7c3dc30401ee1fa0
  | 0, 7 => 0xfff03cfffff9d73ffe8eb818a1820fcdfffffe6d0103f37fef9ffff860
  | 0, 8 => 0x5c518190020e8ea8fbffffff7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa0f944e787fe269721ae8666669bffcfffefd9fda6f3c33f019999964
  | 0, 1 => 0x33302097fffda6d68d61060be0d76000fdf6fff8104b24f28254b94f7c
  | 0, 2 => 0xcccc80052e5bff41701ae9fff9d760003144e7867f93ffc1aedfffffff
  | 0, 3 => 0x4b252e53df3fb3f7db90190005a3480176e77df3fff3aec0be0412
  | 0, 4 => 0x1231041dbf8104bfff28240260412333334d801800080000001ff99d74
  | 0, 5 => 0xffcefbe76e77df333332c9ff9fffdfa0c80066666593ecc08256f96ffd
  | 0, 6 => 0xfff334dff87fe24000d7dbf67f69b3203144fd07ca2417c1aed9f99fe4
  | 0, 7 => 0xfff334dffffffffffe9efc0980964cccccb266642593ff3fffb9bf9d76
  | 0, 8 => 0x58408918820edfedffffffdf7e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 68 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 68 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 68 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 177
  | 6 => 236
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x650179d464d62f566183fb34612788fb5f4b82435c79341b5bafac8c5b2582da5870f53354becfbe54abd7a951cc39014f5722484e94c4684e0d910d4c7753274c1250dc4bab0cee47290ef04681cc064401b1df42a684663d8a7e9e3c764e7739b5098c38da78c032cc371632ab765b30720a492c2bb66d29b329ba28a5e31327c49a6227882bf826221f2b257f0a4224c9c9ba200908151fc687291f8d2e931df125b31d6ea62b1cbc75591c33eeb41b0163da19da406219cf690416211b5915c7fb3812481e5510ea060d0f350b180f0260ba0ec24c770d9cd67d0d41ff6d0d2ab8cb0cb978c80c7ece950ba204d108f8d7720874a9a60799491b04d80430
  | 5, 1 => 0xba506588b9bd1fd8b937cce5b82ab85eb599bd5db3e937b8b3b99276b1591820b0c9d09db0b95f43ab4b065ba9d72ef8a536e968a440a3cba41a51c6a32de262a32aaafc9eff4f509e7984d39e3d16699bebc4eb9b6491909b08c59599c5d6cd9949e20c967b719a9532a94894a6102492949db791f36c5790e45eaa908cb1e8905d2b4f8e9d80018e2319bf8df49cd18bc1a5578a730b7f8680d2ba86514c2185ffff63854857cb84e5d0f2842a729e80cc048b7b798c6d7b67e29d7b5ed16278d05f0e78a69db277bb413d73ebf787737de4b3726783fa722c56147130ad8f70b2d47070a1fee77059e40c6eecf4856ecbae436bf61db268a4bde0654f0fa5
  | 5, 2 => 0xfdb042dffd2f9ab0fc40dee3fbcc9ab7fb776ba3fb64177ffadce424fa4baa84f9a4f99bf945d06af68ade7ef630f00ff4d6245ef454351ef3423218efef908cefd2a1c3ea0025f7e97dba26e89697d2e778ff23e756e958e4fac21be4c1ab10e4287d8ee0ff092fdf8ac222de8ab8a4dc63e951db80dfcbdb4acbd3d7574a9bd3568a2fd2ad4b35cfcce195cf7e460ecc833fdfca0b9c25c99564e5c9831580c6d5942dc5e73fc9c4b95c39c3e5d254c363ada4c24164b4bd2a8a7aba79df97ba543c44
  | 6, 0 => 0x3cfbeaba3cbe6f403a9ef4f83a3666343983e33f396d0f6e38c9eb16385ec8e537bc70d8378eeb79377b0f9036af15f834c5507734996d143483af6e3107eeb32fd609292df7e5342d2ec19c2cc19fda2c72e1272b7939922b11d46e2aeca92929dfe903295980a828ec0a70257f0a4224bd8a78249d61082407673223ac983a2397bb5722e0944b213b33881f65d2121d626ae71c311d641c2d5a561c2883c71bc5544f1a7060ed19c45e5415ba0beb1589951915862d3b14ecd21f129e36711036f8d60f0260ba0e6d31dd0e5af45c0e310d2b0b342cee097343b5091720e50911589f090c8210070ab53706b4a15706a72c5f0620e99a02ba013b029e0a34
  | 6, 1 => 0x810bb9d0809e43987f95e64c766ca3b675b96b537493c4e073f2fc8a7361c2ea7348ebdc7344154d72aca5707216ab467010d4096eaf9cda6da414f96d3bce416cd59d7168420393670c46a4641c84cb640fd9c6629c355a61acb03861257cdd5fa23d215f90f1ee5f5742815f4ab62b5edd3ff35ebcee5f5e63dae35d6d0d235d0e41fb5d06a59a58f63c6557199daf564af92d53f08e0653de0391523241d651cc3901518fca9750fd74fb501b71054ee98b7b4d0b67864c2eb4744bc13e3c4a002b7b49ce25c8495a244b48d48d6a47f8c4524638bc034446364143e5a6ea4370c8e142ab7d4b42ab3da9408ebacf3dee5dfb3de9876c3d5622633d45a29b
  | 6, 2 => 0xcdf7ec3ecdef792acdeaa29bc7c30d31c723a973c6d05b76c60bfdbac59e75ecc5564e21c3c051f7c1a9de74c0b515ecbffd4df6bf67a6ecbc5f363ebaebfd49b960281ab8ac1506b82ab85eb66647b1b5f8d179b3e83135b381f3c6b32afe92b1857134b0895a51b038cdb0ac2d6267aa1a58f5a828d88ca5a38837a4a5e337a3fb27aaa3f04d9fa3954a7ca2c94220a2965c22a0eb1e2b9ddfe2209c1bdd469aa99d86968af44e94177c4092e607d592cc13e3925c6e2e92590b099257979f921a1b99912c7f73907948c58feb42498f8041d08d6399e48be91fc38b2f279a8a001e73895ee1208902944a8715e09a8680d2ba85ffff6381729c498114018c
  | 6, 3 => 0xff7f26a1fd61eb87fd1d9b12fc9147a8fbad60d2fb19a5fafaca85f9fab971d8fab0dc02fa7b7b48f9d48034f89d5753f68ade7ef61e160ef5921b48f33df63bf0dd32ccf0dc2aa3ef6113a7ee3d2d76ec490353e7ec2142e63c24d3e6374e44e515d30ce50c3618e3c4be77dfee2c11dfc8d668df9b2bafddc13115db824017da90f8f0d9ec5d2dd929f383d6dc53aed6572792d57ca830d579ca03d50c53cbd3d117a3d2dbdfc6d0b1d339ce10085d
  | 7, 0 => 0xff8168a2ff13f26aebb17d13dd329d31bc640ccdbc5f363eb5f0be629113e54389a9dbc07a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf30f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4080c400d0018801a0051000000e1020301c400123248020a649003140620000182206020288010264900404c920000014204c50288002440900424c5200001822040000000c000108180000001000000000003840d9262900344852000918a400813148020062900000c910200000004c5008801920310000006103
  | 1 => 0x108200000084000007080000c910000182200002044000020880000c51000010a200000284000003080214842008090840081028802026290024406200030144000203880004031003448420064814400100288019201100344812004081c40000008408140710000040103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2963835544ce4914063cc38430d3032ca2481c61440c2040
  | 5, 1 => 0x68e8127d36c239e0ce11d3047023013106d55da64e60e5cb
  | 5, 2 => 0x30b2842ce98c79c88c39795538d90332388c15205384c346
  | 5, 3 => 0x95230e645aea8890285424cf30b029a0c30a0e21587139e3
  | 5, 4 => 0xaba26210e532d98f32c017027a8a20c1a11c87054d81d7
  | 5, 5 => 0x739a3d3c0c0e735d2c03ef0cc
  | 6, 0 => 0xd0c0f430a71cdcecb9e373b638b3b50c33348a210dccecb1
  | 6, 1 => 0x70ce9728d3b10fad830f1eb43b4e8be333b48b8e03383378
  | 6, 2 => 0x3032cce030cb3ba0f22b2c71c834c3d39334e4cc8f0c3c7b
  | 6, 3 => 0xdb63ba0f63033cf1343b3e36d0bc83ef4c8c4c3cb9e432ce
  | 6, 4 => 0xe0ae4ed38e0cd383c00d3e13e0cc4ed4ecb433238c0ce8b9
  | 6, 5 => 0x3830d7331300db1cb1eb1eb8c4e3b4d1c1130cc03a00ec4b
  | 6, 6 => 0x3b6d8ee7a3b60f11045cc2f6e32c4f3390f988bcb2e4330b
  | 6, 7 => 0xdba38bdb8d0cd172f6
  | 7, 0 => 0x2cb2c30c32cb0cb38b2cb38e2cb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 121 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 121 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 114 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (4, 20), (4, 36), (6, 14), (8, 24), (10, 14), (10, 26), (12, 14), (12, 28), (12, 44), (18, 16), (18, 26), (22, 20), (22, 30), (34, 32), (40, 32), (38, 36), (38, 46), (40, 44), (40, 56), (42, 46), (42, 58), (50, 48), (50, 58), (54, 52), (54, 62)]
def r1sG : List Nat := [0, 0, 4, 4, 6, 8, 10, 10, 12, 12, 12, 18, 18, 22, 22, 34, 40, 38, 38, 40, 40, 42, 42, 50, 50, 54, 54]
def r2sG : List Nat := [16, 32, 20, 36, 14, 24, 14, 26, 14, 28, 44, 16, 26, 20, 30, 32, 32, 36, 46, 44, 56, 46, 58, 48, 58, 52, 62]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [4630680969232]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 14
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfddc0404c6330426bcda4e93ac1fffb2a786054f6936b5164a70dfc0439e009f35f97a182649f46325727a2f234829b506e69028039a4885
  | 6, 0 => 0xf438b0cec872f5e8b88e7d9fb0c2758f9e7b792b616ad6cd4a8681081a3d9d9115a3a32e01faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa8888888954015401100110022222222222222225555000055550000aa00aa00aa00aa0141414141414141408888888888888889111111100000000
  | 0, 1 => 0x8800880088008801555555551001100000000002aaaaaaad555555500000000a0aaa0aaa0aaa0aa0000000044444446aa22aa22aa22aa20055005500550055
  | 0, 2 => 0x5555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x184308aa41150d5611227ab0820a14e41882ae20c45520c416ab08b2a15841acaa4188aa539123129c822a14e4308aa4188205
  | 6, 0, 0 => 0x610622bd98448c456010622b560c20c45603083105584188a866106228580c208a8501c831154ec20c456
  | 7, 0, 0 => 0xc20c455
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff1a01e40303f37c6878078000f20fc18199c700c83978190000
  | 0, 1 => 0xc00181ffe0300003ffffff8000f0dfe3e0001cbffffff8786f81f
  | 0, 2 => 0x7ff87e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffabb55f15742b228e87d07aa5af8afe18b99d714dd717a9b840a
  | 0, 1 => 0xac8a3a1fff5768003dfafff840ad5fdebe000a896be2bf8283a80f
  | 0, 2 => 0x7ffd7fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
  | 5 => 29
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf424b3c6ede81514e48dcfadb6cffbabb563c73fb511f2abb2360148add811b09e703c399b50c2cb93c50d3c93787a54915cd8778ede7ff180f700db71b7e6645520dbb94c93db9b3b0dd74531c95a6222ae17d317b655ee1712e7311278ecce0f8731a20c99170a0aed373f09f7137200ec874e
  | 6, 0 => 0xfd6d7d12f9219bcdef945754e96adfead1229a47b9f5ec8ea92b7524a4e5cfaca21300479c08994090cbb5b285d3f3cd8159b5297d2307bf5f32b75e4a759e843ee011902957f7c720b8053b1a38d81412ad22850c99170a096e60aa02274ca801e2ab1b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20e10100000021010e102021020a102c110206101c110100001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8026319457483689876554320110
  | 6, 0 => 0xa080a008aaaaaa0a008000a00
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 3), (1, 17), (1, 33), (2, 3), (7, 3), (19, 3), (4, 20), (4, 36), (5, 21), (5, 37), (6, 14), (7, 15), (8, 24), (9, 11), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (18, 16), (19, 17), (18, 26), (19, 27), (22, 20), (23, 21), (22, 30), (23, 31), (34, 32), (40, 32), (34, 35), (39, 35), (51, 35), (38, 36), (39, 37), (38, 46), (39, 47), (40, 41), (40, 44), (40, 56), (42, 43), (42, 46), (42, 58), (50, 48), (51, 49), (50, 58), (51, 59), (54, 52), (55, 53), (54, 62), (55, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 7, 19, 4, 4, 5, 5, 6, 7, 8, 9, 9, 9, 10, 10, 10, 12, 12, 12, 13, 13, 13, 18, 19, 18, 19, 22, 23, 22, 23, 34, 40, 34, 39, 51, 38, 39, 38, 39, 40, 40, 40, 42, 42, 42, 50, 51, 50, 51, 54, 55, 54, 55]
def r2sG : List Nat := [16, 32, 3, 17, 33, 3, 3, 3, 20, 36, 21, 37, 14, 15, 24, 11, 25, 41, 11, 14, 26, 14, 28, 44, 15, 29, 45, 16, 17, 26, 27, 20, 21, 30, 31, 32, 32, 35, 35, 35, 36, 37, 46, 47, 41, 44, 56, 43, 46, 58, 48, 49, 58, 59, 52, 53, 62, 63]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [60710286528528]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 3
  | 6 => 175
  | 7 => 282
  | 8 => 93
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9cbcd697727eaddc1636bfec
  | 6, 0 => 0x5d6f028e5bb980515b3aef9159356f4c53d496df50d144ef4fddb0254dbd4db74b5428634b5105aa4a5305234a4de9fd4902b15c484290cf47eb6a7f4719dff346d6aacf45d333c3446df824433f33df40dbc20f3f98aa6b3dc217533c1ddeae3bd2c6a83b0eb3d937e6b8f73214d5bf319bf51e3100160f2ffc9f032f1e7d5a2b533c942a7f82772a39884f287b697b26eaec7526b622e023827435235d55c422fe4cef21c5254820689d7c1db090fd1cad19f11c4808bc1b985a41173c46f8172ffd65161b3db515110aa01314630812e50413126e9ef41060ff8e0fa8b30d0d1acb270d15d59f0aed696c084d6b1c04f0fd1a044044e1027b87e4022429e4
  | 6, 1 => 0xbabdaedfba93e4dbb9da0cfab626a68bb4c201a3b33c1df8b312af53b0edc9aab0a989ffadbf016cad40cc1bab70ad1eab0b9df2a9c359c0a8f475d2a59807d0a4bd501ba46aa1a0a392878b9eeb6ce39d3c1a939d13f6189b76d3f89a6688a6980c8b64976a375b95fc171095a4f0c0938cba0492b43b51916dcb0990590b598e0f9d788b5c39fe8a8728218983b11588b592c988b09a71849836268406948983db04768332da6582027b8d7c855f017aea538578e4d34078da8d1b75feb9f57414c77973972a6e7288729171c7943e6e2223bd6c3f291b6b673c5e6ac08e316a465eb66995a67d68a7a118687961cf63d5173f633f58a960a1c77c5e75c0ef
  | 6, 2 => 0xfe44622dfde9f70dfdced138fd977f69fd06e326f789c69af6c32ca5f44ac958eb63a465ea6c5cdee9ed97c2e8e62ca1e7c0eaa9e757a0c9e6525352e4fda387e4f88861e03fb521de7a6e86dde9d243da4348cfd86cb5b7d5b9523dd2592edbd1948ab7d12f78e9d0bc9dfaced57ba7ced06081cec39741cdfd02b4cd75d79dcd06e6beccdc124fcc469382c9c91bbec4e426b3c4297eebc32607dfc2c7ab7fc2a09641c16f359ec10ee1edbf6144e6bda8eb53bce9b56cbac2ca05
  | 7, 0 => 0x3efbbcfe3d10b9f73cb6f6cd3a47db573944644b390162f838591bb5380acf45374100aa34f2ac5c3403b3df33e9102333c747bf32db49ce327951d131ed32dd31297e2c2ff39f242cf712082c002f4b2bf39afc2ab7661a28d4763b284533b426bca99926b622e025dda42d25c5372925651281240878052399309c237396c42304dae02139065420814bc41ec106fc1e85a2da1df67a381df3a9141bb6643c1b01564c1a56956619dc4f5a18917f9417e17fa417be0f8e135a76ff12d6319e108dfb000fcf05c80fb57c4d0e82fdc10de050250d8893c70d2f75e70c25eeff0c1f09b30c1b94cd0a431c93092822d107885541052b2327032dcdad020b38b5
  | 7, 1 => 0x7162bd457155f4057152b6dd7111845170be6121700464d16f987e2f6f29ed786e7d846d6c9372ab6b5844706a29d57f68badc8d68832f49680b95b367d19928672c0964658297b76506604861eeb4f560057b2b5d500ba35cc01deb5b3aef915a208e0a5a107d7559d88ff459cc583a590cacf0565e118d5522f61054a3717e54695ccf53b9ba095240edf251f4736e4f968dac4f5a6fd74eac20194dbd4db74d20604a4d19e5974d0375d64cad02654b59e9114b2460544acc8af24a5305234a4de9fd4a4cd7ba48ee84d048b2d4b0484290cf47eb6a7f472aea9146d6aacf461bc70445d333c343f8662a432588e842e48510423413594228572b40561737
  | 7, 2 => 0xa7019598a683dfdba5ff4951a5ca07faa2abc5dda20c5869a17ec228a10922f3a0b1fca39ffa74339f9d3cf39e99c5e79e5912e49df4f9a79c87a5cf9c6b6d939ad9e68b991ca95b97bda31595ab0d5f948722919400e2b090d96db890304c028ead3fb68e6302838e29d7d78cb5433f8c839dfd8c120b358b082b5b8ab32f7689f3be1789d939738998ffc988c3bb4f883ae86487baf9a7878ae525876dd2368737715886bae939868e67f084c8f402844b56f783db047681a29664810bc5d88094d00f8032d8127f7cb5047ee3046d7ea436517e8d0d417de725347c0f957d7b07bd1b79ff987879f15f8f774c34fe7616bf83748943c873b11193717b509b
  | 7, 3 => 0xe379c19ae23a18e3e1783ab4e164f719de7a6e86dc2c1a38da48fb0bd8ec8c0ad8c1b19cd7f0ecd4d7ad4458d7539f65d6827ea1d5220327d4f0f799d4d627a1d31864d9d214edcdd0fa250dcfa8f22eced1b316cd9de1f5cc97d141cb76f68ecb71db68cb5012d4c85246a6c55adcc7c47ed87dc3f04a81c3d045c4c242ca09c1c8d6c0c1a1f633c10f5185becb0a92be4929dbbcf03cf9bbecc5edbb887e76bb2bea28ba93e4dbb9f8d31ab9f6f76eb8cc0d4fb686bea0b58b1f69b4c201a3b486edbeb41d2187b40181b5b312af53b28c1e08b268adf2b23c3b1aaed0eccbaec1c31dae43e66cae051563ad80d002ad40cc1ba944a691a833322ba78974f5
  | 7, 4 => 0xfd977f69fd6ada13fd533e5bfc8a730cfbc1bc8dfba2caabfb3e4a8ffb208967f9552142f9008fb6f86240c3f824c529f585ad9ef46a7c83f23575bcf108aff1f0089112ee64586dee05fc0ded105b43ec5ed828eb4a2b07e8f6de26e7c483fbe6048775e3b7e6a2
  | 8, 0 => 0xb6b375dab35ff266b275c1e6b141b29aae08364cadb8d1c0ad1f9a1cabd3209dab8e1314ab7128a0aabb0592a77db8c7a156df12967edfc890c0e845907613238f9730f68c0b847c895dd9a188c8f860855ede9883490ab0801c3ae37a98c0657a076bf2711184516f36b6b86e04382c6d7263e76482b4d9608a602b5db7a25f5731eb8a56cff38d5619d07f54f23f9c53fb90b353ebb6ee51f4736e509f8ca34eb1e75246cd9c5043cfd0223eca17bc3bcc4b8e3b6b92a3386dc675376a4f6934bca48e32c6a5cf31c32ec32f1583e82ea7d59d2c8995d12c46123722b3913a1972832314352eb40c56f7340801277904be9b5d01dd076b01c0cf2f002f4827
  | 8, 1 => 0xfd533e5bfd1304b1fb34fe8ff8350b36ef2e9b0fece046c1eb8687bae9877a69e72b167be4386609e3cc9162de2570bcda0013abd8fc9c9fd64ef1c4d37f8013d2c7c583d1c37e0ed03a22d3cad7f953c9d81675c638f60bc2d474bfc2157f87c026c9e4bf75efa6be620e8cbd4946fdbb6e9c90
  | 9, 0 => 0xf61649e1ee12c54deab44034ba47a138b749d50ab40748ee62a89ff75d017f513e51fe3b3ba45360358f846f043aed2d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccf0f0f0f0f0f0f0f0aabbaabbaabbaabbffffffffccccccccffff0000ffff0000ff33ff33ff33ff33f0f3f0f3f0f3f0f3aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ee00ee00ff00ff00ff33ff333333333333333333000000003333333300000000ff33ff33ff00ff00ff00ff00fafafafac8c8c8c8f0f0f0f0f3f3f3f3
  | 0, 2 => 0xaa88aa88aa88aa885555555555555555333333330000000000ff00ff00ff00ffffffffff44444444ffffffff00000000ff00ff00cc00cc00aaaaaaaabbbbbbbb
  | 0, 3 => 0xf0f1f0f1f0f1f0f100ff00ff00ee00ee00000000bbbbbbbb00000000337733770033003300330033aaaaaaaa88888888ffccffccffccffcc5555555544444444
  | 0, 4 => 0xbbbbbbbb888888885544554455445544ffffffffcc88cc88aaaaaaaaaabbaabbffffffff00440044f0f0f0f0f0f5f0f5aaaaaaaaaa88aa8800ff00ff00cc00cc
  | 0, 5 => 0xcccccccccc88cc88f0f0f0f0f1f1f1f1ff00ff00ff11ff11ffaaffaaffaaffaafafafafafbfbfbfb00000000ffffffff5555555555445544cccccccc88888888
  | 0, 6 => 0xffbbffbb00000000fafbfafbfafbfafb3322332233223322ff33ff3300000000f0f5f0f5f0f5f0f5f0f4f0f4f0f4f0f4f0f0f0f0f0f3f0f3ffff0044ffff0044
  | 0, 7 => 0xffffffffeeeeeeeeffffffffaaaaaaaaeeeeeeeeeeeeeeeebbbbbbbbbbbbbbbb00550055005500550000000011111111ffccffccff88ff88bbbbbbbb00000000
  | 0, 8 => 0xffffffffffaaffaaffffffff33333333ff11ff11ff11ff111111111111111111ffaaffaacc88cc88ffffffffffccffccffffffffff00ff00ffffffffffeeffee
  | 0, 9 => 0x3333333322222222ffbbffbbffbbffbbffeeffeeffeeffeecc88cc88cc88cc8800000000555555550000000000330033ffffffffff33ff330044004400440044
  | 0, 10 => 0x3377337733773377ffffffff003300330000000000550055ffffffff00550055ccddccddccddccddffffffffbbbbbbbb0000000044444444ffffffff11111111
  | 0, 11 => 0x11001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc509101d420304182a8406080805
  | 6, 0, 0 => 0x80c7060e6981991418d0c6080c106006d89030c686946080cc820c018191101c00c6240c30730518903140439760618b0d2a51898314183806240c8880e01818a0c4068c6080c8860e4182031e1800d606383001a31818a0c1c00b6
  | 6, 0, 1 => 0x240c51f0e01818a101cd0c6240c3070079890314203966240c1010e0182031418b0d6080cc8a0c41818f0c1c00c6240c5080e6982030428316606283070075820332383006080c7060e598203042831a606645062c31818a0c1c01c6
  | 6, 0, 2 => 0x6645060031818a0c1cb0c6080c5060e9189032218b0d6460c5060e0189030c1c8146240c88634358203142000d6240c5220e01890322183986080c5080e4182031c203806240c50642358199142000c606284072c3189030c006a06
  | 6, 0, 3 => 0x6283171aa9820314183a9606284070031818a0ca000c60628327003582030c1cb20606283001a2d820314183906080c307348181860034a0c6240c5060e9989031418385606283003631928314183806080c7060e0181860e40a0c6
  | 6, 0, 4 => 0x80c5065e0182031418b8d6062808700a981910c1c80c606283001a7582031418c0d6080c52e0e01818a562038c6240c8860e4189031e1800d6080d6860e0181991418b8c6080d6020c01890314ac4076080c501006d820332280806
  | 6, 0, 5 => 0x62831a1a31818a0c1cc0c606647060031818e0c1cb0c6240c5320e01820314043806080c5310e01818e0c1cd0c6240c5060e61890304183856240c7060e5989031c1839a6080c407005182030ca0014624c05060e0181910c0068c6
  | 6, 0, 6 => 0x628407203181b41418b0d6080c8865001818e101c00c6240c5080e4181862c34a2a6080c5062035890314cc00d6240c5064c3589031c2038064a0c506003582031c1800d606283161a31818a0c1cb8c6080c7060e418199141880c6
  | 6, 0, 7 => 0x80cc8a0c15818a0c1c80c60608506003189030c1cb2060638307003182030c586946240c5060e4182031418b1b6240c307348182030c686946240c7060e0182031418d1b6080c3073051890314183a4606284001a31820322203806
  | 6, 0, 8 => 0x6283171a5581b7141800d6061839a28318203141908d6080c3001a8182030c1c01e6080cc8a1001820314203966240c5010e59890314d80876240c10600d5890314183a9606183962a518203142039a6080c5060a6d820332283266
  | 6, 0, 9 => 0x80c5060e99820314183856240c407005182030c006946080c8862c3582030c1c8146080c88634358203221839860618396283189031418c0d6062998700a9890314b8380606283074ca9818a0c1c2aa6240c5010e1589035a183806
  | 6, 0, 10 => 0x18e0c1c80c6080c52b101d82031418b9b60618380283181910c1cb0c60644307343189031c183906080cc8a0c61818a0c1d08c6080dc8a0c01890314c438060618380403181880e00a0c6080c5330e01818670006946
  | 7, 0, 0 => 0xc5062c35533e240c3001a51c003141839754c4818a0c1cb9b706b05060035539206383070031c90332283161ae101910cf43807240c5067a1de39206283001aedc203141838074e00203221800d608481991418b38314183b80035c2031c2830700e10903322831a7
  | 7, 0, 1 => 0x240c3077800a380080c5063435a11206283001ae481ac14cc3807001018a0c1cc341080c5060e69c23e06283001ae101910c1c00c70628307780153a506b05060e01c90322183801ae009030c586946804818a0c1c03bf240c8860e01c903141839018efc9031e183807
  | 7, 0, 2 => 0x80c5060ef0038304283001aa9c199141800d2ae0c5060e0222a706283072c34ab8406645067a01c203141839000e001910c1c00c6080e18a0c1c0380080c5062c35800406283072ec481820c1c01b7240c5060e14038406b05060035c903320830700f0420314183967
  | 7, 0, 3 => 0x8c481860e00a3be06283070031e104062830734e10199141800c7080c5060e58638314183bc7001c0030c0069528c481c51418380708481860034a384240c506006dc9030c1c04428e4818a0c1c0357080c5060e68638006283072c55890304283072ce4818a0c1cd0d7
  | 7, 0, 4 => 0x4818a0c1c2b1206283070121df8406283001af1c20314183807009418a0c1c0300080c7060e018212062840700e00199141800c6080c10a0c006b8006283072c318199141839654e0d60a0c1c00c7062830700ed53c2080c5060e59c203141838088e0018a0c1cd0c6
  | 7, 0, 5 => 0x8481991418bb80240c5080e01818214183802ae00203141800d6240c50600365b80061839628a98203142038018e0020314183906091818a0c1c03c2240c5060e85c004060850600c0090314cc3806240c5060e0253c9240c5060035c90314194001ae0090314183a66
  | 7, 0, 6 => 0x240c50698006b80080c3072c518903322830742e10903221800d700101860e68a3040664506006dc23e061838028e0018a101c00c6080cc8a0c1cb39206645062e35c9031419ebc1ae0018a0ce000d6080c5060e01db9206183802831c9039a2834c00e10199141839a7
  | 7, 0, 7 => 0x628307006d53920628087006dc90332083001ae0018a0c1c00c6240c33c0034a3831c283070031c903141838074e481991404380700481910c006b12063c33d0e01c903141800d9ee0c5060e0068c7062833c0035539206385060e01df83141838018e481ce14183807
  | 7, 0, 8 => 0xc5062c34ab1206085062c35c21206283161ae1018a0cf000d7084818a0c1cbb80080c5060e8581ac141800d2ae002030c1c020606d05060e006b84240c5063435e812062830700e10903141839870609a0a0c1c039206b01060e01c1860e0069454e481910cf43807
  | 7, 0, 9 => 0xa44818a0c1c038406183801a51c9030c1d40028e4818a0c1c05178c48199141803bf080c3070051c203141838036e11f03221838078c4818a0c1cb3831419e380035c012062831a1ac4818a0c1d7807240c5060e5c6b80240c5060e618903141800d6ae481910c1c00c7
  | 7, 0, 10 => 0x91818a0c006b9206283073431c20314183a800e0c5060e4000c7240c33d0034a3d4240c5060e01c199141839754e0020322183966240c506a61c03920618380292dc903141839000f189030c006947062833d00355392070c5060e01c18a0c1de002ae00203221839a6
  | 7, 0, 11 => 0x80cc8a0c1cbb84240c5060e41c23e066450600e1090304283007080c5067a006bc2240c5060e69c90314cc38076e9490314183807084818e0c1c038304283001a55c903322830018e4818a0c1cb0c7240e68a0c006b8314183cc00a9c203141838096f04203141800d7
  | 7, 0, 12 => 0x80c8860e006b8406283079801c903142038018e0090314183906801018a0c1c03bf080c8860e01c203141800d18e0c5067a1c015700101991418b33f240c5060035c203141839018efc2031e183807004818e0c1c0300080cc8a0c6982031c1838018f0890314183967
  | 7, 0, 13 => 0x62833d0e00639206283072c6dc2039a6450600e0018a0c0068c608481860e58a38332283001aa9c18a0c1cb0d54f0418a0c1c00c7841018a0c006b80062830720318903322830734f1818a0c1c00c708481860e68a380080c7860e0189039c283001ae0018e0c1c00c6
  | 7, 0, 14 => 0x80cc8a0c006b8406283072c35df84066450600e001b4141800d6ac4818a0c1c039206283070a6dc203141839a1ae4819914183a67240cc8a0c1c2b830cf438028a9c0030c0069454c009030c1cd146240c5060e02ab9206183961a51c18268283001ae481ac041800d7
  | 7, 0, 15 => 0x8481910c1cd383042830700a9c2030cf438028e009030c1c020600101860034a300080c506006da103141838018e009031418b8d6062833c0034ab920628307015de91206283001ae1090314183a17824818a0c586b839a2830700a9e31206283161ae109030c1c0207
  | 7, 1, 0 => 0x80c10a0c1c03a506283079801c01206443072cd089031418397706645060e00638406183802831c012064430734c0020314203806004818a021c033f240c3070051c004062832800c101cd1418380708481910c1cb3c2080c5060e85c203141838094e0c3070034a947
  | 7, 1, 1 => 0x30c1c01418d2490314183807080c5060e006b831419e801a55e39206283001ae00203322831768c481821418039206e45060e01c90314183bc88e4818a0c1c0587
  | 8, 0, 0 => 0x240d60a0c1c00d800109033228300700109031418396708481ac141838087c4818a0c1c00d87ef8903141838080010903141839a7240e6ac14183808004818a0c1e6007001090322183807004819914183977004818a0cf400d7824818a0cf43808004818a0c1c04b70104903141800d70118903141800d7
  | 8, 0, 1 => 0xc5060e006957240c10a0c1c00d8084818a0c1c00d8001018a0cf438077e10903141838088448199141838080000203141800d600481cd1418380701042031418380700481867a1c014700009030c006946000c5067a1c02a7000018a0c006aa6240cc8a0cf438080048199141800d7004818a0c1cb0d7
  | 8, 0, 2 => 0x240c5060ef000d800009031418b0d600481ac141800d701049031418396700101991418380700f8903141800d78e481ac1418380800001860e00a2a68ef890314183808000018a0c1c00c6000cc8a0c1c02a7240cc8a0c1c01b8010820314183807001018a0c1c00c700fc90314183807004818214183807
  | 8, 0, 3 => 0x7c4819914183808240c5067a1c00d80118903141838077e4818a0cf43808011c90314183807084818a0cf43808824818a0c1c00d8000018a0c0069568c4818a0c1c00d80048182141800d70010903141800d7004818a0c1c0447240e68a0cf43808004818a0c1de00700002030c1c0146240d60a0c1c03b8
  | 8, 0, 4 => 0x2031418396600101ac141838070000203141839a6010890314183807240e699141838080011f031418380700009030c1cb146004818a0c1c00c7841090314183808000018a0c1cb2a600f89030c1c0147000d60a0c1c02a7004819914183967004818a0c1c03b7084818a0c1c00c8000020322183806
  | 8, 0, 5 => 0x1018a0c1c00d7004818a0c1d400700fc20314183807240c5067a1c044800481860e006947004818a0c1c01b7240d60a0c1e600800109030c1c0147000c5060e006aa7004818a0cf000d7240cc8a0c1c00d8084819914183808000020332283006
  | 9, 0, 0 => 0x481860e00a300062830700a98903322830700e4818a0cf43807004818a0c006b41240c5060e01c90314183801ae1090314183807004818a0c1cb31206b05060e01df12062830700e0020314183806
  | 10, 0, 0 => 0x90314183806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe3fbfe070c383c00f4787e03f40aa02b155c0ebf7ffffffff81c30e0ff0021fe000020003f01007ffcf1ff003d1e1f80fd7ea80ac55703acdc
  | 0, 1 => 0xfc0401c7e000003f01007ffcf1f001c0401f8f3c7c00000007e3cf1f00000001fff3c7c03f01007ffc000fa03f1f4000c303c00f4787e3ff5f
  | 0, 2 => 0xaa02b155c0e830157f53aa8fc5323001c04000000003fc0feff8003ffffffffeaa0704083fffff80000000000fc04000700002a80ac557e3efdf
  | 0, 3 => 0xf003d1e1f80fd0ffc0feff8003cfc00000155f8fbf7c000002afe3df3f000000000003c7ea80ac5500020c0fffffffffffc38157f53aa81c1020
  | 0, 4 => 0xaa1eb554000830157f53aa8fc5020ffffff540708302a80ac55703afdffffffeaa0004083c00f47afe03f63aa02b155c0e8303fc0feff80030e0
  | 0, 5 => 0xffe3fb540708303c00f4787e07f4300fc0401fff0c0eabfad557ffecdcfa03f1f5f8fff7c000007ffffffff55fd4eaa3f14083ff8fed500020c0
  | 0, 6 => 0xaafeb4000000003e80fc7d7e3bfdf001c0401f8f307003f01000000000f503dbebf80fd8fd40f6fafe03f60f003d1e1f80fd7ffc05aff80010a0
  | 0, 7 => 0xffffffffc7ef3f3fffffd5703acdcffe3fbffc7ef3f2a87ad557e3efdf55014aaa0004c8c00000000e04303ffffff55fff8302a87ad000000000
  | 0, 8 => 0xffffff55fffb373fffff807e3cf1f00fc0401fff0c0c00701000e04303aafeb5540708303fffffffffff0e0fffffe01fff0003fffffffffffcfc
  | 0, 9 => 0x1c0401c0e3072abfad557ffefdfffffffffffff3f2ab8ac5501c20c0000000aa3f14c8c00000000000f1ffffffe01fff3c7d54052aa8001020
  | 0, 10 => 0x551d4eabf8f7cfffffff800000f1f000000aa0004c8ffffffaa8001323ffe3fbfe070cf8ffffffd57e3efdf000000aa0704083fffff800e04303
  | 0, 11 => 0x303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcce339984f2c393c12f0787e83f00bb26ff77c1ebffffffffe65bebaf6ff9001fe9451427ffff1fffffff1bf34bc7e7fa0fc6ea89ae55707acfc
  | 0, 1 => 0xccff0199efec00333fc07fffff509331cc667b0d3c6c0000019a414509000001fedf7d42733fc0667fff000fa6ff9916baebd3c12f079fe97f09
  | 0, 2 => 0x88263911c1e839157651aa8f85303331cc6012082848cc03f998000ffffffffe892e8684bfffff804820a12ccff01996fac002a89ae5df47edfd
  | 0, 3 => 0xf14bc7e3fa0fc0ccc03f910000efe00000176d1797b40000019a4145093300c6660003c6ea89ae44506a8f4ccff3999fffc39157651a20b81202
  | 0, 4 => 0xbb3eff1161aabd913640220f85000ffffff996faebdaa89ae5df07adfdfffffe01208284bc12f078fe83f01aa26b911c1ea3d0cc03f800000af6
  | 0, 5 => 0xcce339984f2c393c12f078fe87f01ccff01bbfffc407bbfee777fffcfcfa6ff9f7fbffff4000007fb7df5ed55d946883e1480b338ce44104a0e4
  | 0, 6 => 0xfffffe01208284bedbfffdfefbfff221c8045b0d3063ffff1804820a12f14bc7e3fa0fc0fc12f0787e83f00f04bc1e7fa0fc27fe4007fa514509
  | 0, 7 => 0xffffffddefefbfbfffffd5787aefeeee7b9ddcfef3f2ecfbfddfc7efff110046220000c0c00000088404101ccff3999fffc392ecfbf804820a12
  | 0, 8 => 0xffffffddffffbfbfffff99ec34f1bddff47bbfffcc0c44611888c04303eeffb9996fae3d3fffffe67fffaf6ffffff99fffe84bffffff77fffefe
  | 0, 9 => 0x331cc645a0c386bffffffffffffffeeffb9ddffff3f3338ce6613cb0e4000000aa1e1440400000198000509ffffffffffffc6c00000000000000
  | 0, 10 => 0x331cc667b0d3c6ffffff99c820f1b000000220000407fffff88c820b13dde37fba4f2cf9ffffffddfc7efff000000880e04003fffff88cc24b13
  | 0, 11 => 0x44011888000303
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 89 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 829
  | 7 => 1654
  | 8 => 579
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x79d850df77ac4a526c52304169e2c41b35be991d
  | 6, 0 => 0x160f9081154d49bf14807fad13eede6713c08bcd13a800fa133635071302971b126de4a91257b2d711dbd35711dad03511739e5d101c7d660f974ba90f5602400f2ae4900f0363210efd143c0eccb7400e3ed3d50da296eb0d5da3e80cea91a60c4fffa70c12d1f90c05aa5d0b551e1d0b1308590b10de740a7f7b2009aef8f3095bf510092822d1087ab52b085d7afa0838a80b0802035c08007da207f2884f07e0875c07d0354107c83147078579de065bdc61061b109e05f692340575d82804a7d899043aed2d0437253903b34bc0035602d302307ac1020cf19702085d5201f0e64e01f08276016aad01013eb27100fffe8f00cc3594007975a800598859
  | 6, 1 => 0x29a54fe42979221b29754268295e5ce72946a229284533b4280fc4af27c58e62276e681227608b4c271008992659a86226237882253e1cb125253c1c24f8fca424ec15a824c1e72e24979b832428335823e22b35233e407022d6e7ce21904d84217d3c74216eb1d7213906542130f67620c3fe2c20a5a69b2099d46d1ff2102c1fd528dc1f9759a01f76141d1f6f63e71f6c39791f575c471f3289d01f1942731e85a2da1e60cfeb1e50bf561e07b74d1dbce7291d0440411c22b9e11ba8fd461b4a9c611b27ef111a8ce08f196bfaf3191ee1e118e3b35f182bdbaa17eb03f117dc1948178723b5170ae50216a59d5516a347751653bfc4164decc8163ab96d
  | 6, 2 => 0x3c307b343c0749913bcc4b8e3bbf824e3baec3f63b9987fe3b87aa843b47be353acdd2a33abded243a532a043a44fff4398e1ff7394f55cd38d4e1af38b5ef203893804938591bb5381d61f0381846ca37dd706d379525d73742c68936b35ea83627f5e5360ced9c35fd50bc35caa1a935c0bca435b5c74c350f260334c76f9934b0c9a334a1079c34702ab83429dcfe339d9090333cb79c3338d294333471313309a5be32fc7e7c32db49ce32b1fb0f31f9e33a31c3429f3177710130856f1a3005149d2f392a532f387eb52ea6c05d2e8e07ac2e841adf2e61000b2e2074042d5e2d422c9e9a992c8673692c48e57a2c2ffff82bfd54cf2b0c564c29bf13b4
  | 6, 3 => 0x545233bf540c113253ed5d7f534cf4845255e37751f4736e50e4481950acd7f9509481e44fd2f0674e0082004dcfd7f84d7fed4c4d0375d64c0f2eef4a9852984a2c9aa849dd534b495c991149541bf5492635e74924a65c48e58c7a48d0dc18487b6dca483c8ea0480951af4796b507475143a246d6520e468652ba467335a84560a695451b360c4503f0ff44af7e1c44890e6a44424cff4419386644141d4043cfd0224396c3e04272fff34266b52c424d984141fc1aa2419239c84129aa494106fdf740b46f8240561737401d29fe3fbed03b3f25fd303f0b3c833eecd2843ee1edc43ea450323e5528a63e2ae8fd3e00db023db59a773d24cca43c8515f0
  | 6, 4 => 0x678e6bf0664d028165f5728065e76d9d6572872265307070647db77863f43fae63d9297a638e5c05634134946306d00062e3072262aea00c61da81d361cdb89361c65e35618e171a60f2110660ab0507607855f4602fe574602dec6e60057b2b5fbd19f75fa1b2065f91754d5f3c4d2a5f0342165edbe11e5e64b6805e199a5c5d5faf5a5d2987025d1f56d55cfc81f05c47e13a5c2eed465bf0e2135b9293105b4592855ab2c8e85a17113859eb36bf59e4d5da5931cf2a58d6770f5814241057d3000357abf56d5738c89657090ffe56e067e756b11b5f566049e35629f48555d759d955cf9c62557e24d65519af9954e3a072549d984f5472f8515467b94e
  | 6, 5 => 0x7b3832d67b17b3837aedaf697a98c0657a8bf7257a5fb4237a56c64c7a35052f7a0824227a01515a79ec39dd79c6eba579861764796887ab794eac6d7915ed69787d8c43785b082d7802a9b3778263f775c0ba6d757092dd756aeb3674c25f4f748b07967458c4bd7449cf1973d25aa7732922157205476b71ed6a2b71e8b54971a561437133c57f71118451707c86c27079ed9e7065cd797017d87b6ef0014a6e5f2cdc6d60f0766c8871c36c576a0e6bdcb9406bdcae0e6b61e2476b41d7796ae8b0ed6a498d116a15855f6a07824369d9f24a69d918fe69904ec9698fa20f698c86d56985dc6c6952047d68b4ea5a68b215506843b7b06841b73f67e3d3ea
  | 6, 6 => 0x8c3ade1b8c0b847c8bec44118be33e2a8b80351b8b486e128b3305c98b083eee8ab32f768a62446c89dc8b888989ed48897d94f489655ea38954326089530e3f892fdab088f90f7f88e97a9b888cdff08888c9e78828c5c388263da48810dd2987e37b98871da21e8700e4cd86e0048c8694e2508626784885cb518684c4c58384acbde3837bf2f38373aa1f833d0a16833bb76a8311509181ff7f2281ef6bed81a085928162e8008151324681307eda809722f18094d00f8085455380850e24807d50ad80549b337fbc515c7f4d607d7f03e94b7eee69037eae86307e3914fb7e1a33e57dfaa8cf7da137b97c81ad3b7c60469e7c0f957d7bc02f887b901b09
  | 6, 7 => 0x9c855dec9c47c05a9c3b77659b161e409b0b28e89a64879f9a456273991e623d989f41049898cd11988e34309807703e97e7643797795a269758a6ba974f44d6970f035e96ad6d339695aad89609bc3396053d6d95dad0b694681b4d9444ff3694425bc59436041793ae436c936a0d26935fc99b9357cffb93267f3092ef6b8a92cf58e091ba993091b8118e916be9ca91605ab690fdd2b990f9298090f8b79390c0e84590a9c2b9908cd9819087dc0390304c02902d5b0c8ff9f3ce8fb7386f8fb21d498f4bc0098f346e288f1475508efab1808eed5e658e9638158e3c10508e0f61bd8d8178658d5c54578cc4c2c48cc3c9ae8c7e01598c4be51e8c3c1b0d
  | 6, 8 => 0xae29a73eadfa0a63acd8e296accd876bac95675fac2d654dabd3209dabb884e8ab8702d6ab004f0daae30d43aa7810b9aa7097a8a9d582f4a9c70650a97f554fa944a691a85e41a8a808424ca7d54439a7b0e629a72dee0ca7215160a706ff5ea6b048c1a62bfff7a5f20faba53bec9da4b0469ba4511b6da33b4640a32b0972a30afc13a303538ba2b12677a2a59e51a29d26b3a28c5e70a28b25c0a2301842a2038509a1e5bd27a1d9e057a1751bcfa173404aa0dd0c20a07725d0a04eccaf9ffc95619f860d459f3f53c49f16853f9e5dea249e4e08259e0b50bc9d8581a49d6f6ec19d3409eb9d32d2099d304e529cd861cf9cb2fbb69c8c1fea9c86a058
  | 6, 9 => 0xc2d474bfc2ba6313c274b871c1ba3796c183f674c120879ac11888b3c0ff096fc0e7f4acc0c18f5dc0920075bf40985bbf3cdef9bf21100abecb0a92be17c171be15a683bdfd6c19bd734efbbd46d507bc9eab44bbf572b2bbeebb1cbbe99ff6bbaf17cbbba36b0ebb6e9c90bb51f8b5bb4472d1bb2cbb75ba39020eba04a7adb96172ceb8cdc631b867858db8031352b7bc51e7b7adadacb749d50ab676f48fb675b79db61ca373b5f53ac5b5285203b4fd3cf9b4f821d3b437a193b3cbed9bb3a6c3cab3253994b2ecc8a5b2d67a0eb295a255b2639f45b21e551ab219bac1b1f2c0d4b1d0120cb180e2a5b0b52a20b07d6b99af2befc1aef48215aeb1faad
  | 6, 10 => 0xd4c88be7d3dffe89d3ddd85ed37f8013d35ca5e7d34f909bd2dcaca9d2b2bf4dd2383ae5d2362317d1c5a1a2d1c4314cd16fb7c8d15dfd0cd0cad6d2d061f1fed02ccf8dcf720dfdcf6ae6fbcf30b26dcf2f53e6cde75600cd88f9a0cd393586ccbb1e59cc93b11bcc540a0fcc488516cc4714c0cc44cb53cbe1d5bbcb91379bcb4ad41ccb362bafcad7f953caafb301ca85d20cca3b337cca01d188c9f67705c9f5edf9c9515ec1c92eb943c90b9e6fc8868ae0c831d37ac73f9da5c71117d1c6f383dec6f04c88c6dd5200c6c1cde3c6b6e8d7c6599fcec63e6243c60066a3c5fd5e6bc5cdb790c537dad7c5127b93c4e6d6e9c4769010c423c07fc3f4328e
  | 6, 11 => 0xebf7e90aeb61dc36eb57765deb3f07e5eae47cdfea9f9574e9cec455e977b87be96d2778e9374517e8ab2064e88391e0e8512f12e7cc2f50e79d158ae736159fe72d5d70e6b9cd53e629949ee6247978e6167ef1e5da6fc0e37b7a7ce3500a6be2ad3a4ae1ef8a58e1b8f913e198f673e1885413e164f719e001ce13dfae8f63df7197cfdf1c4d41de550c59ddd2eddfdd580b4fdd1a7cfcdd115390dcd7c593dc25864bdbbbbc27db2c04c2db2b2a5cda2934f5da17c0ebda0013abd9fd3668d9afbb96d99f30b5d98970eed932fd7dd927bc43d8fc9c9fd83c308dd83bcf6bd75aa907d7328f67d6db1998d6d9003bd6d3e515d6663933d5124ba8d51086b0
  | 6, 12 => 0xffd7db5bffa5f004ffa29200ff764032fefac24ffe5ea468fe5857cdfe0a5a32fd7fd91afd318c36fd03f230fcb35e35fc70fc99fc02cecffbde5336fba2caabfba0b5a4fba0428cfb6ccf39fafa525cfada83d8f9c70b72f9bd7ce9f997bd61f8b52b37f856cc3ff824ba7cf6f27f9ef6cf8829f6c14b66f60c6ffef5f0455cf5e23b1df5ced26cf56c90b3f55d674cf4c1af9cf425f669f3f43942f3eb99b1f3dc6d8ef364c359f2fffaf1f2f600f9f2bec274f18b064bf1750596f1389fc6f13753e9f0d492e9f0d41a31f07a3ac6efef7427efb7a608ef4be0e1ef399985eea8d9ddee853c4cee771cb6ee64586dee2be678
  | 7, 0 => 0x9646595095799bd0945fced0941105008d2006e08cda1a408c04d1d089c4a3d087d4564086df8bb0816162107e5086e07cb813407c8d1c207493bb107417936073cdff006e4120e06d1977a069c91820695ef06067e92390672c3e806528af10620bd3c061d2a770618503a05e596b505c6c8a205a5dd66055450540552f1090544cdf60532d237050cdc2204da22f204a6da7e0499b2c1043d33b9043aed2d03b5ab9d03afd0810335143e0331cac602ec1346028c367e026b43b20248d91c023de7c80229321f02196a2601ff8b8101cd4b6401c75abc01bb2cb6018e690b0129179e00f4ccb100d67cf900b3627700af072100692fd8002f48270008aa45
  | 7, 1 => 0x12976fee12878f391274662d12661cc61249a3621229b7271227f09d1206bfa511e4d9b011d7ef0c1182c6e9117b604711566e1211514c77113c00b6112ec5f51082e40b104dd56b0f7d0cdf0f5e8c8c0f530a9b0f4d50c40f4449ac0f232de10e6e000a0e62c7b30e41de8b0e3cb2ed0e12777a0dfb61f70ded9b600dd3027b0d59cce10d52fdb80d4b6ee40d34cacf0d235c840cfdf2310cf96de80cdeb64a0c8e99850c76b2fc0c4ef20b0c2ff16d0c12d1f90bb355150b8e7acd0b66943c0b2284d00b0d46330b0ab8450ae8e6460ae4e73e0ad0b8df0a9cd3050a5db90d0a5a9dcf0a3643350a01adfb09ca1cde098ff9d7097f42550979da590971ca1b
  | 7, 2 => 0x1c54452b1c166f5f1c12e3771bdc203c1bdb1f341bd07d241ba9074c1b9b06e31b8f4bc21b6d3fbb1b4f49211b47de591b1e11341af0de741a2a4da91a106f041a03d06319ed676819d7f86119bfab7f19729319196c97d4194a9f6819324a8918f8570d18f4e10a18e7236d18b4aa2b18b26e221866712a182bf8cf17f0c40817919cb61747ce40172babbb16e4f06916e3f63b16c7550716c4ecbb167d5873161fa339161b6076161a0e2c15e3d4b915b520c5159b56a615822a4d15653d68154ef37814bc04d614aa2e4d14930b121425a52613eef65413ac2e7a138f9406138eec7e138bc72e1383ce79134ffb8f1338b66612e4a74a12c11e2012a3ba58
  | 7, 3 => 0x2534691c24e4020c24a6134a24770dd02436d282242f2f082352cdb52293a2922217f0e521d0d1c621c871f121701c6821687d402156469b213b829921356e132132e025212bd5322125b1672118d8ca2112506520ea5c4720e11eae20d83d9920d0a9ef20c9b62320c4fae520b6d82820aae1412091029c2085e0ed205e6b15204e5a73202b40b22029d5db1fcef5c61fa9b9161fa76a351f8d8b901f6446f71f3289d01f2f304f1f25bb281ecad99b1ec8714f1eab76571e9a33da1e56cbc31e4d154f1e2327cd1dfff1a51df5c4f81dd645d51dabb3e41d9ebe2f1d7b95001d64beba1d1ff9bc1d1a31a91cf9bf5a1cc80f721cb356241ca711891c92106b
  | 7, 4 => 0x2e34e4e52e11824d2dd5e4112d930dd02d7eac952d6ecb4f2d53d39b2d0b08af2cfda1512cef7ce72ced149b2ceb381e2cc710002cbfb75d2c9474892c8cd9122c60eef42c47cb192c32b39c2c0d24fe2be357312baf016a2babaa682b8962062b55b7142aff1c0f2ae3339f2ad101ba2aca669f2ac1bcd92ab0e0152a9872bc2a71ab6e2a71985b2a20277c2a18d0022a17a32829bfe79b29b3ef0e2996a85b297400f82935e746292d555f290c466228f2496d287632fc28708577286f845227e910d827c003a927872db92756edd526e599cc265099e3263823422634faf4261b69622618d46626144d36260c457a25c7b42e256c718c25613c152534ac36
  | 7, 5 => 0x37515c2036fa94b236f8386a36b4e91d36b4db04369528c336817d763675237c365aa6ae363c2f1835f71da635dc57f135db239335d968a535b913e8358f846f35823129354c0f9d3532e67c34c730bd34ab85473497f91d348ee9a334824e4b347ef3a334753d2f346b68ca34647388340c055d33f8bf9833d8322e33b3dc6c338b14573376f89933102a5c32c69f3432c3ca6c32c20687328aacd03276ea7c32447a0d3233f9b832176792320f04dc319a2cef317771013134e2c2313082ac3119065430f806f0309836c0307a011a303247ff302d9ef330228a3630158f482fff0a342fcef3112f94bfb42f3d7c162f1c546a2ee6a1a12ee11b4d2edd7aa8
  | 7, 6 => 0x417ae7e74173da3e41588a4440f9299a4099c03b4093cf934087a18d400d5dbe3fbed03b3faa646c3f0b3c833eadf8b13e69e9703e682fc53e51fe3b3e45de773e2a98cc3e29b7e93e209aba3de681683dccbcab3dc8296e3daf55993d9603653d71fd593d45bb973d3a9ff23cfa499c3cc1064c3ca8be2b3c928dfb3c7eb0e93c7c441f3c5fea2a3c5d91a83bd23dc43babd8623ba453603b9819453b70a36d3b1ca3af3ae45aa93ac456db3a99cd023a8e31643a7a6f103a5756e83a1fbb533a1289703a046aa139bb472c3964ff5d39123b8938fe2d8738f9f1d0387cf5323865c14c38168c5937f723b837d110cf37c4352237aba67c37789a88376a4f69
  | 7, 7 => 0x4c0c8dca4c034b734bfbeabe4bf51ad84b81ff2c4b72af304b5b0e5c4b3395384b3060ba4b1336884b0c1f604aee95694ae809a44ad4adef4a65bfe64a4cbebc4a0a94454a07ce47499f207948ae4b26489f125c4887d501486b9cc548372cbc4804f0f947f6f312478a6e5d47610a6f473a6d924702e8f446da15bd46b29f8f46b17d454697f60b4673feb84618ecf045f592a445256a4c44fc485744de098744c6720f44aa4b81448b58424489826f44637b7c440bbfca4405b26c43ff470e43fe0bf143c2fb0343bdd24743a70ae543a6d47543662798433fa33f43378a654333308f432c864e42c961c142bc9c69428916d44222f01b41dfcc2541deef1b
  | 7, 8 => 0x55ca845455c913fe55b239a65593c9de55825803555f10de55569f1a553eb09b5539a68b54e3a07254d6209154cda6335466d4b05431b23f53ca2f27533d603a53272c7c530dd6955301c4ca52f219fd52e515da52996d675271f78f525ccee8524d11a651d54e5151cea8ce51bb2a80518acae4509f8ca3509481e450756879506db2785051ca7b5008758d4ffb3acc4fe1f4524fc4320d4fbc89ff4fa34f6f4f7c86694f47ef4c4f2308104f09552f4ee29ddf4ecd1a174eb9b44b4eae3dc24eabf50f4e5a8cf94e54bcf84e4d129b4e2e2ce84e10be834defa2b84da74c4f4da41fa04cf5617a4cc0f5cc4cba213e4cacc4fc4ca4bd904c76263c4c70e47e
  | 7, 9 => 0x6074e69c602ff627601d50b960027a1e5ffed7895fdec53c5fae7b465faaa4325f83829a5f71edf25f4dc09b5f191d155edbe11e5e88f3ec5e7bfcba5e2d18d95e1f89135e199a5c5dbabd995db7a25f5d7bfee25d017f515d0113855cbaa9425c27864b5bfd595f5babf8935b791fcb5b7034a45b4c7f215b3cc0b45b212d615b1bffed5adffc4a5a9cf1fb5a757c235a50936e5a389e075a1bbdf85a10c59a59e7577459d8d2e559a435c55967cb1f5943b16558c18df158bd7e38580aba2258039e4a57cdbfac578a7e97577dd5a2574a3c0757323b6f57321eb55731eb8a5724e19e56d3c255566287ea563d1d97563a36375614d31e55fd98a955f82092
  | 7, 10 => 0x6a161b4269f45ddb69cae70769c50c53699d967b69904ec9698f8f7769548d2468e0d73468dc1bbe68c19547689a1f6f68864bfc68631d32686021f6685d09e4683bb48467fd763167bd3c87679b211f67767087676ae4a96742a7d36722c0136722ad00670425a966f20bdc66860ec366731261666d46b4662362ac65df366565cfb07265ca57fa657bce9e64ef0a7e64e1dc2b64d9641d6482b4d9645671846438e66363f43fae63d45e74639294ee636ea7066361de3f6354dce7634478bb631d02e362d4ecdc62cc084362a89ff762415fa3623567bb61d9161e61c7627361a87c9561a59074616dfee36168968c6116bd49610981d060b1b392608a602b
  | 7, 11 => 0x756aeb3675619d9a7537454074d9759b74b11bcc74a86c3773e5a4f873ad1a2b739d6ef273921489736b23c973293b657328641772f0dfcd72d87a3472ab5f4f728a2c6b724243a372285f1a7225813f71e7d16271d3a02871c921ce71afb552718d56ef7113677d70e8ab9670e3dc6970cd5ae470cbec127043e5d87026e8ed6fc2e2136f2eb18f6f06df946ee55b736edf7c9c6ecf3bf56eacfb596e9f61156e7696f56e6656486e27620a6e09f0ed6e0368886df1abd96d7263e76d0d50876cd1684b6c873f416c6b07056c2048726bbbf1be6b66d87b6b4774866b408f3a6b3555d86b351b416b3017626ad97ffd6ad963c86a9e81306a498d116a38ec4f
  | 7, 12 => 0x8130b34b8119fa02806ded67803070bd7fb7b7577f89bf0c7f7230277f4d070a7f4b1ebb7f18940b7edf668a7ea55dc77e8b45127e51f76b7e151cff7dd1f9c17daa94307d4a419d7d0f3df37cf70da37cca0cc87ca027e27c9b3a417c3f68397b2108ee7af3b7bb7acc1eb87ac9b1e87abbaecc7aa5b5547a9eb29b79d5e14979717365796641d978ebe05e789456f0786dfc59786a66567868b7647862d689785d8f9b782ad91b77f91bf477ef8a5377e5c57477d2564377c666a777496a09772d50a87728366e77012f0a76e3013076d0c1e376abcfae7693552d76828119766a83c47669dadc765f42f57626ff697608c2a77601dd5b75d6a3267579e848
  | 7, 13 => 0x8a3e03258a1656d289fb74e689db7b5689d8eba189c6ccf389ae061d898c341e8945ac3a88c355e788b6d63c8856635b8833f55188320d3f88144a8287f92ca187bb51d9873280ca87276c6e8724adb58710d3768700b65a86f582c486ee80ff86ce2a1686cbc1ca86bddedc86b039ef86ac5f4f865f7def864345b3861a5c81860c2be685eb09f385d1b7bf85b1d8b3857f14668574e5528556d96f8515b8cd850e5d3d8507a47c84b1beab848e7e28845bcf1584493c95841cbaf983b99a7683b631878394a9d48351b4d68346395b83240ce48311509182c9e5be82b6236a828f2ba38277192481ef6bed81957b358193b6ea817e5fd98168451381359b04
  | 7, 14 => 0x96f04a0d96d72ef996d0132196cdfcbd967edfc89677bd2a9669a609965c95899658989d964c72dd9603bfef95fb9509959ee858956f504f955cb4e8954c1bfa954a07bc9548159494e87956949a39c29492ddb29486a72a947cc7b29350940a934f2dc49323bdfe931de90c92e53e3792646ea39244de83923924e791f8bf7991ecb7d991b18ab19133c30e91248d7d911fadd990e8dbaf90d116f79045130b8ff0a8ab8fc281498f98755c8f2f8aec8f14083e8ee69aae8eb3be838e46ca478db72a9c8d8b33df8d82a1278d7aed198d7869e68cd297818c876ad58c3afb688bdc7e198ba1dbf28b7e8f3a8b561e308af426338ab57de38a83e95e8a7a9db8
  | 7, 15 => 0xa03a73baa028cb9ca0279c93a00f51e5a0086c999fdd709b9fd62dfd9fa9c7779f846c869f7eb5b99f4451259f2debc79f0c24059ed42a8b9e7b41be9e672afb9e4ff7719e33d4ec9deb9d439de50c1f9ddcb9209d70dda59d3f16bb9d36d4e29cf047969cd861cf9cd5fbe69ca6bdbc9c6d66999c67c4039c44bee19c14133a9bd293199bb84b249bab3d6d9ba41e079b9d0d329b9190b49b837b049b52b2589af19a239ae530269ab8455a9a67f3379a66c7f69a47073599bcd1b4999d7d6a9995d5b3993b856d993a663298dcf24c98c6cc9598c509b298b7a53898a20661989f4104989a6e7d9885625f9836ef26977aa07e975eaad8974a5a39970c9b36
  | 7, 16 => 0xa8d0e661a89b90c0a8909481a88c9683a862bd1da8614cc7a84a90f6a82d86afa82101fba80cd343a7ce698fa7ca4bdba7a89095a76199bca7352dc1a73369e3a72b3a68a721479da6ff0d79a6f77e31a6768364a66aaf8fa6375980a62bfff7a5f87e3ba5ef21d7a5cc6a95a5ae4bb6a59384aaa58f85a2a53f8738a5375be3a5053c33a4fbd245a4f4b66da48138d5a4626ff5a3f6f2dea3f3bc78a3b71eeaa33be304a317fe4ba2f4105ba2c0b485a27dbf8ba27497a3a26b8c33a265b29da21667e8a215d9eba214873fa1e7ef97a1987d1aa1746973a15def42a143ec0aa101dc92a0e18795a0d84ef7a0a58af5a093d74aa072054ba06bbb55a0401eb3
  | 7, 17 => 0xb275c1e6b274a0a9b26ce6c1b25bf2acb24ac316b22e5d43b21f8971b21e551ab1ce41b3b1cb87d8b177d426b0c888bbb0c810ccb0c57697b0b0c1eab09ed18cb081d339b02cc8b1afedb434afdfdc54afbd2066af7e5c2daf6cfa4baf66a33aaf628e12aeeef475aedee040aeca2e41aeb1faadae7a898cae7a07f8ae5f1706adf126b1adaa3296ad7811c9ad74bff1ad404c73ad1aed5fac9fe50aac749abdac3bf529ac2c6b59ac141842ac0d8531ac08012babd3209daba47bb8ab7128a0ab6e4e8cab4af440ab2d826fab10a136aab60831aa820f7faa6baa8ba9979d70a97755a4a9744f92a9683de2a95b1408a938f95da90d6617a8e1fa7aa8d55660
  | 7, 18 => 0xbb67af18bb5f66ffbb49c479bb067030bb00df80bac6d6c8ba506113ba47a138ba1aa519ba0ea356b9cec865b983113eb95c1f28b944d23eb93c22e9b93a9098b91f90c3b8fa157bb8d9e297b8b4c543b8a25620b8a0635cb85e0dceb8565248b8388016b82841cfb8203568b8111ef0b8031352b7d57de9b7bc51e7b7a27342b7a17b5fb79ae05fb749d50ab7491c53b72f4b60b72a0472b6e02c80b6c4937ab6bbff2ab645a547b5e1844eb5df9bc7b5d1ef57b57ac8adb5784485b55f73d8b4fb1d24b4a3af31b49aea04b48f52dbb45bfcccb437600db41d317db413d836b413c523b40748eeb403b48eb3c24a54b3a27437b392fd0bb2a00218b292ea5e
  | 7, 19 => 0xc7e4a317c7ca7078c7b9162ac7a9a766c771ae64c759b303c71fc81ac6d9a3e1c6c6f96cc6ae140ec69e7be3c61b1e54c5f87b2fc57caec6c553eeacc54585aac532c1fdc524134fc4f3c18dc49e2c96c46a85ffc4194e91c408b5d9c3d7f3c3c3bb639cc39e49b8c39ce7d1c35cbd48c35a0575c3101f35c23b429cc1dc2360c160a78dc149dce0c1438dfbc124aa0ac10c93d2c10246a8c0a94172c0922250c0324461bf9c7772bf851e63bf6dea7dbf4ca0e7befa817ebef99761becb0aa5bec4b84bbea0c900be766b2cbe047fa0bdb59ca2bd16353ebcd904bbbcc92f26bcbad1d2bc9eab44bc878051bbf572b2bbdea910bbdbb2cabbd67396bbaadf54
  | 7, 20 => 0xd0b92cb0d0973915d07fa50ed06fa9abd042ccf9d008a737cff6ae01cff10b82cf73c5f6cf6ae6fbcf2cecafceea398ccebe3fccceb198a2ce9d354ace8a0b2ece5e7ad0ce56e7adce4ad0efce317d5ace2cf911ce0c0558cdfbffc3cdfb0190cdef7705cdbac8c0cdb6c95bcd6e68d0cd43454dcce6e03eccc205f6ccbf29a0cc8df8c6cc67d89bcc634454cc476d78cc09ac2ecc06253ecbbcf5edcb9f0c58cb914436cb69ce5ecb349801cb1fb996cac311e4ca9154bdca799175ca2b492bc9f8ee7ac9f3d846c9bb24ebc999d57cc9515ec1c949a14ac90b667ac90a77fcc8e2cba9c885a4f9c8833829c87c4895c861da35c83dac34c82a76fac8122111
  | 7, 21 => 0xdba270bddb37e26adae3d806dab7fc22dab5fe11daaaa38ed9e0ee8ed984ba31d982c8fbd95b6233d93d87e6d8df48fdd8d69c0bd8cd963cd872c7d2d81c9bbdd80abb2ad77ae2dbd779ba3cd76bb5dbd751d736d734ab98d71e836ad719f753d70860edd7076ef5d6e2b88bd6b9f32fd69eb6ddd679e770d5d51448d5477b7ed5443201d4f57348d4dfb9a3d4da1c51d44455f0d441c802d41890d1d40806fed3d3e2c2d39eec29d39cc05ad394c8cad36d52f2d36c2b26d35f5289d35d4250d34692dad338bdb8d2e347b4d2ca2b1fd2c7c583d2b65212d25644e0d23c3ccad23889ebd206d0f0d202c2d6d1d4b423d1ce3782d130e37ad10ff778d10eeb0e
  | 7, 22 => 0xe6fb3f57e6d3c175e6aaed47e6a67a04e6661804e6156363e57f4c53e542f83be50cd6afe4c791c3e4386609e3e26edde38796e2e34dadace3247725e30df211e2a3a791e290007be27b5cc0e2785dd5e239ef13e1d7b8bde1bb02cce1b96c16e191f63ee17ef874e169b375e162ce29e16004fee143ccc2e1410c7ae0e4ad7be057fc0cdffb16f0dfb245badf99d6a4df6ad04adf56b2f6df3d8bc7df338e5adf138139dee51458dea9e572dea768b3de9849e3de4dbcd2ddfe994cdd580b4fdd4c907edd29ad5edd2587bbdd083698dcf8f7dcdcd63beedcc2d6ebdc960244dc56894adc20a30fdc1426dadc0b8b92dbea5838dbd7e2b5dbbbbc27dba4d6a6
  | 7, 23 => 0xeea09446ee9b0dd6ee343295ee2ae944ee28865dee12c54dedf9a4f4edf34286edc1f2daed8d83bded73f890ed663ec5ed5cd378ed19e3bfec83f7cfec7745f0ec761c1eec64835cec20b13cebffdfebebfd3c28ebdf16d9eba52384eb6d7e7ceb6c59e1eb635f8beb1d9b28eafc68dfeadd617eeadc87a5ead47602eacca4d1eab44034eaa78c21ea9f9574ea8b3a97ea672863ea3d9d77ea302edeea23b2a9e9fa5532e9e08265e9c71409e9c3c2e1e9840b59e9799f20e964c3aee93d90ece9060583e8ff5b5ce8f4ce52e8c7fbc5e8bab8e2e84ebe04e83b9664e80e1a5be7db55e2e78ddb80e784250ce7590b5ae7381f58e72b167be71705cde7047995
  | 7, 24 => 0xf6f5f7dbf6f0fbb0f6d937f4f6cf8829f6bcfca1f6b70efef6b5bc52f68f2ba7f68924aaf67ab570f66671a5f6551701f64a1ac2f642186cf61649e1f5ed84a4f5dbf51af5cb8446f5c1fe84f59ef3f3f579840af53ba919f5373f08f517e2e5f4d2a7daf4cf9093f4b893baf4b303e2f488d54ef46ab02bf42bd9dcf42435d0f4081177f3b82c47f3b09a9bf3a8a818f39b7ee3f396896af3733036f37278b8f3702408f367d1f7f2d802c3f2bfd55cf27dee33f261a728f21bf636f165d328f1411580f1195156f100029ef0e7bbfbf0be3d76f07522b8f03745ccf009166eefe444efefa76438ef95be8def8b2bfcef65afc6ef37a9a1ef2e9b0feea663e9
  | 7, 25 => 0xfffb2a90ffedc60effabd484ff65b8ccff123350ff0402b5fef2921bfee2e0c2fe82066dfe6a482bfe69f639fdcbce57fdc30601fd768b73fd676c26fd59b047fd03f230fd0281dafccebbc2fcbd4b15fcb40c74fcae0856fc99186dfc731467fc510e04fc502ed8fc02cecffbbcb1d0fba57992fba33aaefba0428cfb8746a9fb870272fb6b201bfb50f6a5fb34fe8ffb2e4632fb1696a6fa554296fa2bdd19fa215401fa11d0d1f9f85efff9f57b6af9e89c40f9c5698cf964d1c6f9208f7cf8f580b6f8ec24adf8dbc959f7ae3710f7a72054f7813a1a
  | 8, 0 => 0x1703b38d169f5cd9163ab96d161ad833155b07071512820214f312d414c25be714b7efae147be17a144456111439cce4141f8fdd140ddc3213ec0a3313b478a212fd05a512d88d17128177ed12766fe6126f593f11f546a611c9fc59117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce10af5719108a8de8106602d20f970d4b0f1c517e0eccb7400eb2ba8a0e62c7b30de1f81f0db6ae630cda57470cd4669f0cc838990b203b970b15b6280af1fed60a9f6c030a5133e10a4a180909efeca509d69a71097037230907828d07a3890607852a5a075d3abb06940e55052b8f990499b2c10426a541022dc36b020fff7e00f26ece
  | 8, 1 => 0x35db239335982e95356a86a3352b3a5934bd92e333ac4949327c9e7a3263f9b8315f0dca30797d6f3069bd2d301873802f55b7b22f1086872ee1b4002d7c3bfb2d6782ad2d2b64b72c33b3742c1c5b082aa950482aa4095a2a36041229ac8396296eb02d2900b4f728f2496d28a5bcb427b164f52547379b24f1d90e24c639ab248349f2241a19e72359e13c220a9a9b2205790021f40ce0212bd53220c3fe2c20bd10b4204508b51eb180c41dad523a1d42c60e1d3ebfa81c7f660e1c1160c61b9b06e31b2750f31b22957d1a4426601a3039c419e4b47719b15e68196939d2196926bf18ed5c0818b98c2017c2485d17c02815179ba5681742223f17237154
  | 8, 2 => 0x4f1c75a54f01e97c4cfebf194cae6cf64c8d80f44c50a0f34c034b734b0d46544ae5bac34acbdc1e4a0c99e049e5240849dfd619490e14d748be36e948a30f48482cc71147e5621747aec13b479295b94749554c470ecdb246e757da46d95771455fb1d0452bb7f644aae8624488eff64433319843cc419643cb072843a4cbbe422b9d8a41cd32dd41a234a6417604ab414c634940fa3842408d44063ff1a89f3f1911403ecde4943e22f7d83e0800243da3a9703da141243d41059b3cc117773c847ce43c5cd0913b8c25f93a9cdd1a3a4a87f938f6b3ae38d4e1af3889bf723860df7e3818317e380b1a5e37fc88ca375c328c36fa74a836aa157736209e15
  | 8, 3 => 0x6afb3f026a498d116a20792e6a0e5a8069904ec9690b0d39685bd80f679e3ab867360e8c6722ad006716b47367108e5266ea28f0664b1a33664a2e4d6608c413655e0be164d6e24c64bb1a686438425e63e033f763e020e463ce023662a89ff7621b7fc5620d6f8d61b3740a619f6a4561356e3460f5b64260c081b76091d25860364b425ee65ec95e4e7aea5e199a5c5cfc81f05c6ed33a5bf8a09c5b8a9b545b53dfd65b1760205ad310425a910ab55a24f22f58bcfd2356c7b294563d6c9d555e780a5516b86d54bb1162533d435d5325690852b23514526f455b5223ea5a51bfab7251a2f1b551529dc450c1bb7d5072fcc44f85907a4f4e6d214f1edb8e
  | 8, 4 => 0x8ac1d3288969c3558911bc2488a3b6dc8899f1fd881c49d687a84624877f470c87263362868acfaf868841c18646d6de861b4d85861a5c8185db428985b3ccb185a3bc0f857f37778513d73f84fccbd1836cb1a6836a9b7e82fc9636824f20f6809d616c8077f719807372d080067e947fbb0c1d7f2d59fd7f087fb57dd7bdf57db0481d7d57e2b57c3a52057c1b05047b901b097a7938dc7a51c30479ff8fe978e4f5a2773a3b4c76b0ffbe76abcfae7673e45e76374ac775a3370774e1c74f73e927a172f58c2c7278be2071e3fb2170e422b070227bd66f1f7e7a6f014b916ee55b736ee525036ea16f056d6ed5cb6ce0bd3b6c96dad26bd02c766b3d020a
  | 8, 5 => 0x9deb9d439d3b975e9cee05e09c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a8d182a9a7af97c99f9d8c399d4553f99ca9ecb9941b916991cda3d98e639c898c8770b98a7fe43989ed46797de4ccf97a2ad88979476b89790a9e096ccd29d966e67f0964fc4fc95a70165956af0e495546bd09542aab194ea21509492ddb29452b81d93ffe5d593d86ffd938a468193080b4c92bd460992a93537928a05769244de8392427637923c7675919d2cb59150519690dec3a290943691903af60b902d5b0c8faa1b9f8f66a91b8f0950aa8f0252678e3118c78dbf9f568d4f66ca8cac4f718ca877188c5ba5cf8c27a7848b3305c98b1d15ca
  | 8, 6 => 0xbfa320febed51344bebd2cbbbe2c3e52bd541193bcc844cbbab4727aba7a062eba2b822dba11faf3b9fc0058b9c192a0b940c30cb8b93da7b806c79fb800f691b7acf0edb7794bf6b6e02c80b535655eb41a71fab413c523b40dd47bb401a675b399a266b24f2404b1f1f8aeb158ad0fb14a7c74b1295a81b110084db0b06ff8aff87daeaf8e44b8aef48215ae96a897adf473f8adcd7c31ad8c8e58ac584a90aaea7c7eaa70fe3da9536d8da8fc3611a8aceb64a888922ba811fe05a7e56db2a7de7870a7787976a70cc526a64e8b36a5ef21d7a5dd0329a57263d1a54e664ba51431d7a4c9dd97a3ac4ce7a304b735a1d1a5bba039bc459facb8849ee8568d
  | 8, 7 => 0xddb2f137dd44ebefdc06615adbdd221adb7c6105db2c04c2dabcacbbdab6ff36da70651bda067d68da025fd3d99d6794d963f390d87e9d01d7cf11d9d7b2eb4bd77ae2dbd6494dafd5994774d3ba0645d35f5289d358ca24d271ba71d175aa0ed111535ad0bc3a17d0ab1f49cf7791e2cf54f589ce16f6e3cdef810bcddc3d11cd95c2e0cd79adfbcd52d7cdcb78c448cb694c08cb41d630ca965058ca373dc7c98e47ffc972257ac9123a57c90dcec6c88323f1c82a4e78c7fd48dcc7abb727c66c1ee5c613a061c5ca4838c5af49adc58557c3c5547d17c52d073fc3827a75c3753fb4c242cba7c18ac36bc169a7a0c088584ac02126d4c016ba9bbfd6d0e9
  | 8, 8 => 0xfd76da79fc4e4806fbcfa734fbadfa39fab21684f8f9194ef8efc2edf87f3071f7af6be0f63e7977f4da989ff46969daf26d989ff24622c7f2084b3af20549faf1dccc71f198da04f071128bf029aa86efdc7d24ee9b0dd6ee9a4055ee18b783ecc677f9ec9f0221ec663512ec4ae460ec01c0ebeb7d2b56eb6b0ca8eb5881baeb406b8feac36ef1eaac3b0bea5d0618e9e3dfc4e9b88a37e8f3ed30e8dba282e892c0b4e76e1fb8e68136c5e6527f1ce5856fa9e5685c65e5563db7e50d18f3e4ee680be47a7377e45de151e3e0a6aee3bdeac0e3a3bb46e27df1c3e1f09bdde183f5d5e0b0bd65e042b81ddfcb65f5df9a4d5adf35f6a6df0b1436deae0fc1
  | 8, 9 => 0xff123350feeb374ffdf4a2a0
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b4743d2ab158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec96356820c575aab964e31041e49134c5c46d9577144efaef6448b58423ef2c9303d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3108280c60400000c501881000000a8011020008500812302000002a01c408000000001841000a602c829818018841402302000040301c6060000000000018000020a011000000605905303000000b20240a0000000000010000020a03100001191040a302000000000420200414c5008c0c00a428082981001050180e30300232a21026040062141414c08000c82c829818000045002205000000a80c408000014041480000000040910280000000061010000000000002000001641480300ca20a052012654005905402
  | 1 => 0x8a90040a00001010088140000098201020000000000002002306a80c606000001641480800000980310200105008063030010aa020a6040006416414c0800a020a6298180006028123020018aa020a6060052416414c08004c82c8298180180314063030020a428046040002816414c0800002908090280180414063030000c070246060000000000014008c02a03181801055008530200328828046060046015018c0800c020a071818000045006200000002000c4080000140134810000302c829810000025406204
  | 2 => 0x1320b1826060045540214c08000c82c6298180188454413020020a030146040060115214c0800ca20a0718180119510c1303001b20b20a6060000000404414006282c829818000000105100000004a00440a0041416314c0c008282c42981000001540a205002280100c6060000002018800000001409102800003540620400300a4a0a6040041540314c0c00ca20a011810018021406302000008a808400000004c00881000c020a03181001182540630200328428046040000105100800004c82c82981001180180e303
  | 3 => 0x2020a400000000000000c00000040310200000038062040001c0b20a6060006416214c08000101c0918180109501053020031882804606000009501880000a402c82981001050080630200328628046060050105214c080082a88809810014c50105303000008081440a0026416314c0c000000409100000020590530300000030244000041544404c0c000122803181000000180e204000b28a00c6060060105028c08004080c091810014152105302002800b20a6060063105018c0c006aa0a03181801944140a302
  | 4 => 0x20a010146040000806048c08000018a01102000024500630300300a6a0a60600000c51008100000292809028000010006200001020b20a6040016514018c08000012a0110000181414063020012a8280c6040045002018c0800000040510280149501053020010a0b20a6040061509018c08000102c82981000004048120500004030246060060085048c08000020001102801050080e303002800b20a604000000000841400ca00c09181800001000e204000000000c20000600c5048c0c0000102011028010520406302
  | 5 => 0x20aa090a6040065006048c0800000a801100000004050020500000000000000041515018c080001014091810000005885202000008a80c4000020514018c08000010280902801814140a3020030a4080c6040000015018800008290a031810018c50505303000008001440a0000105104800006c82a03181800005050520000000a018a4080026415018c08008c00c0518100000100122000010a030246040050416414c0800c020a42981000002041220500004030146040062505008c08008c902031810000040412205
  | 6 => 0x82a02406000001630480c000010a011010000005901202000008281440400000000484140000000848828000045006202000008280c404000014c41480c0000082031018000005406202000000b20a4060000105214808000022a03101000004140620300000000802020062505018c080042a280318100000058812020012a828826040021541414c0800caa0a40981000002540220500232428046040000081200814004c88209181000850080630200328829026040000002038810008aa0a409810018540406302
  | 7 => 0x18a208000000604880c000021a01101800000181220200000a020a4060000149414808000000020882000000000210400000808144040000144204808000012a03101000000000a1050000000024200000008104880800000002008200000038122030000005024404000000204880c000029a829018000050505202000008081c4060000002018808000002a031018000000041100000008281c406000014430480c0000182091018000000100105000008a00c4060000148414808000018a0110180000500c5203
  | 8 => 0x42824404000000020041400001aa0310180000104062000000082804404000004103880c000000040882800000080a202000008a9824060000105204808000028a4090100000505052030000020824406000010530480c00000000708200000008062030000082a02404000011531480c000000409101000000180e203000008a9024040000115214808000018a03101800000180a202000000b18a4060000000008400000020a01101800002040620200000a020a404000010531480c000002c20901000000080e203
  | 9 => 0x8090a4040000115008814000022a209010000042402202000006080c4060000105104808000010a031010000040406203000002082440000001010188080000082031010000031412203000008480c404000001640480c000021a03101800000004c10400000000082080000145404808000022a209018000000101100000008080c4000000140214808000012a2090100000425012050000082882406000014440480c00000006088200000354412030000084a0a4040000144404808000021a829018000045406203
  | 10 => 0x14204000000031440c0000000090810000000002103000000020a20400000000084080000000428810000000081102000000020220600000004244080000000828818000000006103000000018220600000004044080000000868818000000041102000000000c204000000010440c000010a20901000001040e204000000009a20800001494048080000212011028000010406204000000000820000000c1018810000000020080000005048520200000208144040000041048808000002c209018000041501200
  | 11 => 0x70818000000012103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4018080200
  | 6, 0 => 0x1007c3c1d0e06c2c110306832180b8582a140984822100403c1c0d0602c14090401c0c05
  | 6, 1 => 0xc8e470371b0d4681a1985c6431180bc5c13168b0562a148a02a16138984a240308c4421
  | 6, 2 => 0x268c0980d2092c344a248bc90471b0fc8c112287c882f218dc8441200fc7c3d1e0ec263a
  | 6, 3 => 0xa970425b2d008b2582b958a255200d81854298f8a0061f0f0a4511c9408a0a0f93c6e4e
  | 6, 4 => 0x37154da4a360c48a6b350d0d26824930ce4933048ca2a04094c86311988c2602f978ba3a
  | 6, 5 => 0x3b9306876058f01215308c48875118a4cc74379a0e65d3901ce27009960de060315c623c
  | 6, 6 => 0x40018782c341ece65d1a120247f2509cfc2b14130260233934fa133e1ec2c7a1b908f278
  | 6, 7 => 0x307c0a88438850c0642988c42518844c0151c21022352f96d0677172082c29409440e5f
  | 6, 8 => 0x1c80c123c31091225948034cc410a9c11e8e46a3116710c05904153796c0c8a012244006
  | 6, 9 => 0x4c8a02a1b4c09d2e96459bc5a39261bcd676152312a2d0306022661b1d9281749a146a92
  | 6, 10 => 0x138245c1130a740e194e0e06a9b0905cae284d0487c8c2c8087839089203207089885c2c
  | 6, 11 => 0x4f08cfa343b2284073230e146a227a85183638280229f1d08cce311e8b1201f3a998109e
  | 6, 12 => 0x2d0949ca9518e880441198d50a71b2480a2d0f8b02c12200454ca5521dc4e4f1f181363c
  | 6, 13 => 0x47a795645090b51450068b0ec7c0322c5aaa24a20048248908d0742a9f4c66c2613c5a0d
  | 6, 14 => 0x20a3c54273a1cc0a5d172b896720c04874433d2b5223a0a960ae2d301545a7d2b9b15828
  | 6, 15 => 0x100c550062b8c4086c3380c8ab2499096249198f874b03c924125746248c2af0897c1675
  | 6, 16 => 0x212a42a790895c0c184d8c4a0b710024528a499656cb55a050e8921f818e4ac4b0341cb3
  | 6, 17 => 0x3813012b50a221527c0321c081d030b40463528242a2b5c2347c5712a580803132c04858
  | 6, 18 => 0xfa206c1a42a4d7472478ac8a62219e872073b8941642209fd0a4e012ad1eb9468ec7883
  | 6, 19 => 0x5c9641202562f05a4b2c8bd22415f8957c2d5903076ab4b2f97ab2292f0ea031b9bd76b9
  | 6, 20 => 0xaa31726613a7024520484c4a64051e53824300093e4118304262d268193636600981408
  | 6, 21 => 0x23a70988701314223007230fa15621c0427d4fb0d0c4c2c8c4dc2c198d8c22303030d4c2
  | 6, 22 => 0x6431c7670419ecfe9f37af97659350c51eb003a4022500fa3440c6330a8eebd590e50e6e
  | 6, 23 => 0x421ec0c69562a4e0cb2512cc4952a1b99415101817ab2098b4ee77011a40c314a80c04c9
  | 6, 24 => 0x13930064b2b8381a66179f4ae70300e56ece0c3088acd0ab30b633161dc22372488c7451
  | 6, 25 => 0x14209488e9838a2c0482580699e8c4301ce4090d15c98181f024541126104c47c
  | 7, 0 => 0x1535dbcdd69069b83a6db69b291122edb0d72b309acd61f355a0d16a231a6541d349a2d0
  | 7, 1 => 0x6a389980876361d654093a9b6860d3a5d0e7730a9cae42b38d06e270b8074542b37c541a
  | 7, 2 => 0x713e5f0ec6db9deef668219c0f5093d1b6da093cde42a69bc4daf01e3bdb41208bb9da83
  | 7, 3 => 0x8195176d3813ae02e22a3b200d31f3fdaafe69be176fd6b80df8866c20c34fa7db59c0fa
  | 7, 4 => 0xd421f8df83815f8d8773d5ac83120a9acd7830e8ad026aaedef057a36a087e7303dc21a
  | 7, 5 => 0x7c0a8a8bb1e441d50d7a04dfc0687bcdf6fb711b4ac0487435d50c693b8a81685aee1509
  | 7, 6 => 0x6f9acad0d7a4160ad20d421a6918445054da89c01a70a6f4282c08803449b127fc460cf4
  | 7, 7 => 0x41b48a8542b43618862b43ca91881b462e548b2edea687504e2ad36eb402a1281409cedb
  | 7, 8 => 0x79935ba1281844acfe78470a8cc15069224c69219e0d08dc6a12e209b8a30fb6db5e3310
  | 7, 9 => 0x90c81fcfb8680daf1f8f0f9ae2a5dbde27027f4163054740f1a7051e419d2f26cc745406
  | 7, 10 => 0x83c7e0b0c711fa4afe5c425aefc86340a9102a019a5037380e48159195a361a6a440fd22
  | 7, 11 => 0x2b34834e3918f854157038a372977c3250dc8c159e0f381469b43a2b49db70c431fa4c56
  | 7, 12 => 0x90baa4b10773c9c6d837c3c248396432371084426572a6c39620fc84a1906e25c358a8ea
  | 7, 13 => 0x7a00e011637c69cf2d6842df0da9206a1b037e40e4aed8c1f9cf0c850b63a861d3eca812
  | 7, 14 => 0x7a445a6ec034bdc6e069348543a2a455a6db6846e4c4e8d9a1b454694b9c72768246283c
  | 7, 15 => 0x9b6e0c548e855ced641b45c5137a40e48f28ebf1a416684ca62d789c8a59308c04a40d0
  | 7, 16 => 0x8b46e34f0818a9f7036c345c8166a0f268e36a86a5b03743bde8838b3b5b88679ccca83a
  | 7, 17 => 0xd150264d74c6cac0582950acd20d36e370609219c11a9abba1a1269bf1772a09465a6e2
  | 7, 18 => 0x8135a011896c19e08371c2132566cb8c2c869b479711d7f8a874d80d2e1a5020941054ef
  | 7, 19 => 0x8b35dccfe9bc61e62a753c4a8e269b6907274336024832a0ea69026c3cc110141c19dada
  | 7, 20 => 0x698b672f88104874f66db5e6256120690cfb8195270fc92bf26afc5b8fa20d893ba64656
  | 7, 21 => 0x9e20e1102690f1e07d9db420b1b81bc054d681b5e442a8cbaa2204753aa74547e38dceec
  | 7, 22 => 0x774d1a4836d1f9c51e8436a7b118daeca8bb3f37266db378f85a866b0220cd11e3b02508
  | 7, 23 => 0x681be58542b35e0e561e42825021e3ede9357646642547da0d58ee2b4e1dcdb9a4f1cf0b
  | 7, 24 => 0x8120c9a5482cfa4e866bb4834d70186a00ef1e4ee54f43f219fa3a3f3d1fcae6b3a4a911
  | 7, 25 => 0x5da75f6fe73aedf43a6c425c45473b4e21396937670ef82441ae86344fcfc868cbb20110
  | 7, 26 => 0x8341620f873c4e053b829583456463a5ed096e9ae72fb9d8e9b3107ebf8252f7dbb176e3
  | 7, 27 => 0x68218a8e34640a842a0d41507318634a04d38eb61f22a82d0605020436206fca03683518
  | 7, 28 => 0x7f50ca8bb343b5ace98c809a91037b8a10836d45ca9068d219a11b021f614e38ec40270c
  | 7, 29 => 0x81bd1eee2433f85b0c68436891441bee421a7c505b5027e39878836d3d2366b7e219e720
  | 7, 30 => 0x8b8ea3a1293b8a52f46b3583508723a822e391c7669457e3aa61426820da0ee1d34a483a
  | 7, 31 => 0x8051a602d4335e74e594958343c843d218fc8c4361ade71b49d4549535dd42a8db8e3e1a
  | 7, 32 => 0x7d15a1ed08ea0c34c8874e576db71cd5c8d21e361d4bb75c2d774177b91c743779be7720
  | 7, 33 => 0x823d424d70d1522145614e62e8373a1a5a6d9636835037e4223012a3c62326b2b34ddf1d
  | 7, 34 => 0x72951a405708a9a11b90378a82a68069a6f59e819a65682218543a2b509acd36b045f702
  | 7, 35 => 0xd3a9a41287158acd3662ee86f10ac85eaee7fb5a0ceb6fbe0223a8135e073a4195a1105
  | 7, 36 => 0x898f1f8ff7a36c25086dbe268bb8933122d2463fa3ed78db9dda038dccd028381bc9b407
  | 7, 37 => 0x6daee52127caca19428fb6201029184dc2bb8da180538803e82cfa78b78ad450d219a6d3
  | 7, 38 => 0x2a3ede01a70c0e3d0e844ea1ae12a0e8551e2a23078df7c04a90ff6bb5c743a72bac22d4
  | 7, 39 => 0x9ec090c3a2a151072982bfa2086773bcac08868f1070008c48745474b4c7c7d7a049d0d8
  | 7, 40 => 0x873ce0f3a8100da6f47f3f27a2d69068ad2a434e22c562b35df8e77a4810cda7abec0511
  | 7, 41 => 0x784a97710694ecad447ea18748381430a8022b35c54d09b0ea00ab5dc1576e241a19af41
  | 7, 42 => 0x783fa6c8641c12230d27434790c843d5df382a21854f62a441acd883449d2e46c3be1b08
  | 7, 43 => 0x8c150fd140941e3f117a1f685258400e28fa3f478a8e773b9576862b158548c6d361df21
  | 7, 44 => 0x900f240f24344006d777359b6fe88015d2832b3a5d11d863410d267cc15fb18150e874db
  | 7, 45 => 0x6bcf6190771b8a06ef7cbe9a82a0139c9d3375151b30687b8a06d06bbc9c4d4994c686f9
  | 7, 46 => 0x8fbf806f37da0e373c2a3fa3733273863b0d7545219497f459a53401a19aadb8dbf200fb
  | 7, 47 => 0x1506a3c0fa0bbe4136433bc74ea89049ba5474159f8d26d8e80aff73869a11b933f5cea4
  | 7, 48 => 0x82359be9112432788c781ad773071c063ad08c3c02d0286069c6d282cca49319d51e10ea
  | 7, 49 => 0x7daee4d118eb61d4835d9f9fcf50d4e5de4e8cb562cd771c150cbb9934035177f849d108
  | 7, 50 => 0x1414fc3e433ce99320d36e62db969580a242b465c01e2a4820712a5c81cd0b8352a2ceb
  | 7, 51 => 0x1a483a6c6e108309341b4f5863ea1702773443454a2bd1a539
  | 8, 0 => 0x150aaa95815545074f5d95a9d555dd56af561554aab54a9d4854da2b546a01a8cd3dd14e
  | 8, 1 => 0xac0aab67eacd5e9c83af5769f4ea8574555ca78490d5baa552b4bb74566a756a9542a959
  | 8, 2 => 0x92aeeae867fd3d76bbaf8aaac56aa00ebf5f7c54eaa83150f2b403ad496ba3c74556a14e
  | 8, 3 => 0x79d66a6bbb053d7755af56ead59abd62b6ff88d61d15c1556eb759a98485560aad7aa153
  | 8, 4 => 0xaa2ecad5cacd7d761a15554074f4353ebd61aa8a82551095745412add72a8563f55ea14f
  | 8, 5 => 0xad0a8255fad53ca95daad569d50ac55ac1615daeeb212435529f5daf3cebb4fb0546a556
  | 8, 6 => 0xa9554fc121e552a5522a562b75c3f576aabbac8a87954a954c255baad5ebf61aa56aa15b
  | 8, 7 => 0xab848554e1e57e9d4fa721ab354b056054bbaa542b55401b66a34fa8d60a958add46bf51
  | 8, 8 => 0xaecb2ae861e57ab22aae2eca8862b54df14eaac96bf54a7d5c255b41d6ea35e09586bd5b
  | 8, 9 => 0xa7d469f4f01d5eb7561e2eeb02a5dc1ac35f3f0aaa35c5dd6eb753add56a412ac8aab760
  | 8, 10 => 0xad0682555add4658bba7d490d4fac570255c6d55c254eab0a9b353a853ea92c15548555f
  | 8, 11 => 0x6d552c1601e21a0d5a15582335e0d0aa9d5b5dd66bcd9ac562bd557cd517753a841aac2a
  | 8, 12 => 0xd5547856aa5469e12ada0ea95ab05669d5baa04aa9587a586a15eaa152ab61a8d4ab42a
  | 8, 13 => 0xa7d545559aa2eeb4541504ab683a7aeeb12caad6c25542a15a9d55add56a55f5dd56a961
  | 8, 14 => 0xb03669f61a9d62a55eafd742cdaa82edff5ba75647919a7d5ea47eb055aba2a0920ebcf9
  | 8, 15 => 0xa7d3d77605daec24f4ab0aaad55add7ab75b5dd4ac22a88d69e75f7a21ab0548cd72b416
  | 8, 16 => 0xae574fc2a1554c2456a9c66ac2a6c8aaaf61a85787961aad5eaf4f09542a156ad95a9f56
  | 8, 17 => 0x5dd757754a8d56b203a7d4e9cf4aa53eb755aa3e6bb57b086aa35caad6eb95e5d8aaa612
  | 8, 18 => 0x20ead54
  | 9, 0 => 0x1e2ec787e5d8f0fc3c5d9f8fc121e0f0782a1e0f0fc7e151f8243c151f8787e151f8fc7e
  | 9, 1 => 0x1e1f8783c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 175 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 175 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 282 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 282 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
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
private theorem z8_80 : ∀ i, 80 ≤ i → i < 93 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 80 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 93 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80)))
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

def target (x : Fin 6 → Bool) : Bool := (18389316839075465224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 11]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131949__k11_aux

theorem PEqualNP.Outside.V_meta_131949__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389316839075465224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389316839075465224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131949__k11_aux.upper, PEqualNP.Outside.V_meta_131949__k11_aux.lower⟩
