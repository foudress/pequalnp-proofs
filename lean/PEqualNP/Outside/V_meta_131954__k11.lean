import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131954__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xd1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x3333f3f33333f3f33333f3f33333f3f33333f3f33333f3f33333f3f33333f3f3
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0x5555ff555555ff555555ff555555ff555555ff555555ff555555ff555555ff55
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x3333ff333333ff333333ff333333ff333333ff333333ff333333ff333333ff33
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x55555555ff55ff5555555555ff55ff5555555555ff55ff5555555555ff55ff55
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x33333333ff33ff3333333333ff33ff3333333333ff33ff3333333333ff33ff33
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1ffd1
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1111d1d11111d1d11111d1d11111d1d11111d1d11111d1d11111d1d11111d1d1
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x1111ff111111ff111111ff111111ff111111ff111111ff111111ff111111ff11
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x3333fff33333fff33333fff33333fff33333fff33333fff33333fff33333fff3
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x33f333f3fff3fff333f333f3fff3fff333f333f3fff3fff333f333f3fff3fff3
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf3f3f3f33333f3f3f3f3f3f33333f3f3f3f3f3f33333f3f3f3f3f3f33333f3f3
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff5555555555ff55ff5555555555ff55ff5555555555ff55ff5555555555ff55
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x11111111ff11ff1111111111ff11ff1111111111ff11ff1111111111ff11ff11
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff3333333333ff33ff3333333333ff33ff3333333333ff33ff3333333333ff33
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1111ffd11111ffd11111ffd11111ffd11111ffd11111ffd11111ffd11111ffd1
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x11d111d1ffd1ffd111d111d1ffd1ffd111d111d1ffd1ffd111d111d1ffd1ffd1
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xd1d1d1d11111d1d1d1d1d1d11111d1d1d1d1d1d11111d1d1d1d1d1d11111d1d1
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff1111111111ff11ff1111111111ff11ff1111111111ff11ff1111111111ff11
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff333f33333fff3fff333f33333fff3fff333f33333fff3fff333f33333fff3
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffd111d11111ffd1ffd111d11111ffd1ffd111d11111ffd1ffd111d11111ffd1
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (2, 6), (3, 7), (5, 4), (5, 7)]
def r1sG : List Nat := [1, 2, 2, 3, 5, 5]
def r2sG : List Nat := [0, 0, 6, 7, 4, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(2, 0), (2, 6), (22, 6), (18, 16), (22, 20)]
def r1sG : List Nat := [2, 2, 22, 18, 22]
def r2sG : List Nat := [0, 6, 6, 16, 20]
def mpG : Nat := 0x1f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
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

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

def isoMv_26 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

def isoMv_41 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_41 : Lower dom_41 roots_41 goal_41 4 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_7

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (2, 6), (3, 7), (5, 4), (5, 7), (22, 6), (23, 7), (17, 16), (18, 16), (21, 20), (22, 20)]
def r1sG : List Nat := [1, 2, 2, 3, 5, 5, 22, 23, 17, 18, 21, 22]
def r2sG : List Nat := [0, 0, 6, 7, 4, 7, 6, 7, 16, 16, 20, 20]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd68e07968f554a83
  | 4, 0 => 0xa7c90e058a1670c035f802e9066c47c7
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ff000f0ff000fcc00ccaa00aaff0000ee00eec000c0
  | 0, 1 => 0x330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x54332103
  | 4, 0, 0 => 0x26384243742614424034
  | 5, 0, 0 => 0x26434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30fcf0fcface5b9fc0fff8c0
  | 0, 1 => 0x531
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x303cfcf030ec0a8f000ec0ec
  | 0, 1 => 0xf13
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc1c65e57b98739f5947df13987f6a35c5f451fac435130c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_26

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 2, 6)] (by decide +kernel) (by decide +kernel) low_26

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 0), (2, 6), (2, 10), (42, 10), (46, 14), (34, 32), (34, 38), (46, 38), (42, 40), (46, 44)]
def r1sG : List Nat := [2, 2, 2, 42, 46, 34, 34, 46, 42, 46]
def r2sG : List Nat := [0, 6, 10, 10, 14, 32, 38, 38, 40, 44]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x870af0c7
  | 4, 0 => 0xd9456f18afb187207890fc905ee23c8b528307633ff7bee03677dc1a
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaab540000015402aaa8000000050500000505000aa000000ab554000015542a8000000000444400004444
  | 0, 1 => 0x44440000444620000002200444400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x564a4526045409464084640746140454034
  | 5, 0, 0 => 0x56404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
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
  | 0, 0 => 0x1f98fe29019f98e63ff
  | 0, 1 => 0xe63f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f1cf82d238fdec00de
  | 0, 1 => 0x321070c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff76d4afc59b7b697bc1298c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_22

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (25, 9), (41, 9), (17, 16), (25, 24), (25, 57), (33, 32), (41, 40), (41, 57), (49, 48), (49, 57)]
def r1sG : List Nat := [1, 1, 25, 41, 17, 25, 25, 33, 41, 41, 49, 49]
def r2sG : List Nat := [0, 9, 9, 9, 16, 24, 57, 32, 40, 57, 48, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 2
  | 4 => 34
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x95440fec0a6a82bc
  | 4, 0 => 0xfbdcabf4eee935a0ed15e3d2e0a8eabed68e219dc89ce3d2c4418df9bc812eccb66d4094b04f8172931146698e920684870d5f35827ab25d77830dcd773732b96ee98a7769aba32351ef252d49229b2445e94b6a450c95673d6623f83587c868348d691b243c37c3193e680617e8a8be15c724c61065ad2905f0f84a0539b89004cbdb57043389c1
  | 5, 0 => 0xe2441e89e0a8eabebc812ecc9f1f72ba861926d86d2d5b4b5ffe5a235fbb007159b0075a4b3af45d3aad88272a9cc66915c724c60b8640c6
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00020002000200020080008000000000303030300030003c0000000c0000030003000000000080808080808080800030000000300
  | 0, 1 => 0xc000c000c000f0003000300030080808080000000101010101010101c040c040c040c0400030300000303c0c0c0c0000000300020003000200
  | 0, 2 => 0x80008000800090301030103010300008080000080b02030203020302c0c0c000c0c0c000000000303030380800000808000303030301010101
  | 0, 3 => 0x303030303000300c0c0c0c0c0c000303020203030202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830988203
  | 4, 0, 0 => 0x49d8f47082a44b8204705b1448c2f481dcc4385af43882644b86c421c2f449c2643b9ac449d614484ca449d014384c54
  | 4, 0, 1 => 0x70552449c2f449c3644b835481dc1449dcc470861449e864385f24705aa449ccc421dc1499c41449d6c43b9924385a64
  | 4, 0, 2 => 0x70c2d449c374
  | 5, 0, 0 => 0x1277058a049c2f4024ee6200ee0b53493b82b949dc154e0ee0aa4ee09940770828049dc14025c15224ee0bd409384c893d1c15
  | 6, 0, 0 => 0x49dc14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7436c308f9b064308fff308
  | 0, 1 => 0xc9336cf8800036c38bf8836c
  | 0, 2 => 0xc93c9338bffff7c077c74f88
  | 0, 3 => 0xfecffcfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe70a4ea40fd1a60b40a4e10e
  | 0, 1 => 0x491b6ea405b1fff18ffc0a6e
  | 0, 2 => 0x5b100eb6ef7e03fa40ff1
  | 0, 3 => 0xfeeff0e7e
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
  | 4 => 13
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9f1f72ba75daf61a60f3e98f5d8aa8a059b0075a4b3af45d4a9a5e2a3c169af33aad882739a759583662dcf11ca456f7128a9dd0
  | 5, 0 => 0x7e4193964c0dfc713511aa232f6cb821
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x174f
  | 5, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 7 := S_57.noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_58 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_58 : Lower dom_58 roots_58 goal_58 7 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_23

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 9), (2, 6), (2, 10), (3, 7), (3, 11), (5, 4), (5, 7), (5, 13), (41, 9), (42, 10), (43, 11), (45, 13), (46, 14), (47, 15), (33, 32), (34, 32), (34, 38), (35, 39), (37, 36), (37, 39), (46, 38), (47, 39), (41, 40), (42, 40), (45, 44), (46, 44)]
def r1sG : List Nat := [1, 2, 1, 2, 2, 3, 3, 5, 5, 5, 41, 42, 43, 45, 46, 47, 33, 34, 34, 35, 37, 37, 46, 47, 41, 42, 45, 46]
def r2sG : List Nat := [0, 0, 9, 6, 10, 7, 11, 4, 7, 13, 9, 10, 11, 13, 14, 15, 32, 32, 38, 39, 36, 39, 38, 39, 40, 40, 44, 44]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 21
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf43d6c20
  | 4, 0 => 0xfc3d39aaefd897b33ce86806381d424335dad93f2801772a08e64d83045e9828
  | 5, 0 => 0xfa3545aff35dd43dc00361f49082ffe287ed6a9385ab018f77d19f7a7167d63b70ac73106ce020e06640591d58b675d3542ec078519149694d09940e44e835903fa8c0033d9fbbbf1e8492181a02205019fcdcbd
  | 6, 0 => 0xfd188c86ddfd62dfd975ad84cec1e1d5bcaa8a54b610816daeeb55037f7c32bb7bde9db23c6da0a33c08d02305616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000000000ff000000ffff000000ff00c0c00000c0c000000000ffffffc00000ffc0ff0000000000eeee0000eeee
  | 0, 1 => 0xf0000000ff0f00000f0f0333300003333ee000000ee00cccc0000ccccaaaa0000aaaa111100001111eeee00000000
  | 0, 2 => 0xffff0000ccccffff0000f0f0ffcc0000ffccfff00000fff00f0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x388a043818441056a4394894281044284044380864280834
  | 5, 0, 0 => 0x2b8085a942e02d4eb540ca50ac8a52ad501a80e50110ee02cca57016353ac8a32956450d4e22ad4a77018b5285ca6a9dca6994e55a9ea5729a35
  | 5, 0, 1 => 0x78940b53c8ae029e255354a15aa0a72b9695
  | 6, 0, 0 => 0x142e5a940772d465015cb50d4072ad5053c4ae5a98072b80b501cab2294078956a501cae5356872b96a63c8ae5a9a672b96a6
  | 7, 0, 0 => 0x72b96a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffc0003f03fffc0fc008c0c00000003fffc0fc00fc0fc00fffffff
  | 0, 1 => 0xf007fcf0e3805312785fc0fc00aced87a5b9b7e50000000ffffc00
  | 0, 2 => 0xffffc7afffff80fcefc7aff0ff8030f1c7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00000ff01abf00fe540ecc128000fffffecff7cf0000000ecff7c
  | 0, 1 => 0x30003cfce3a8f132687000fe540ecd9780a8b764f1300830ec0000
  | 0, 2 => 0xfffd978fffe3a8fecff7cffcfffc3031c57
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 5 => 42
  | 6 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xce09cc54b55f3b363b57157e
  | 5, 0 => 0xfe0a371cfa0b22b5f697b0a6f57e7fabef72843ceabfa645cb279222cb17515ec7510272b2b3e83fa835d8cba49e7f3aa3ae2370a36eb0b69fbe80ec99d71d2298fa57c18c1112c38b1456c4840211647fec20777c986e8c7c1ba1ea7923caef6b6a5fa74e7875ea4c29442549b4a8a7497af4c94617139e448d110c413d50c83b576e79362a5f563181cc6e29a467f7222227211d9a71c616b4c83a137fdc2e0f49110e0a53b1a8
  | 6, 0 => 0xec19ac9ce9475e4de2354b11db303c9fd37ae575d0d157b6cb56f506a7be4e76a2db35a4983672418151f4be7f3856a26bca2ef067219c70578aea253f42ac8c3b576e792c66de4114f99a1c14de6d040bf0396e058fe465058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc81020a1020e10206102851020210200002401020000300001000044110100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0xb0a14393403445244807246250443302
  | 5, 1 => 0x33000200c7
  | 6, 0 => 0x34662604266266006366363
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 3 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_23

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_58

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 0), (2, 6), (2, 10), (22, 6), (26, 10), (42, 10), (30, 14), (46, 14), (18, 16), (22, 20), (22, 54), (26, 24), (26, 58), (30, 28), (30, 62), (34, 32), (34, 38), (46, 38), (42, 40), (42, 58), (46, 44), (46, 62), (50, 48), (50, 54), (50, 58)]
def r1sG : List Nat := [2, 2, 2, 22, 26, 42, 30, 46, 18, 22, 22, 26, 26, 30, 30, 34, 34, 46, 42, 42, 46, 46, 50, 50, 50]
def r2sG : List Nat := [0, 6, 10, 6, 10, 10, 14, 14, 16, 20, 54, 24, 58, 28, 62, 32, 38, 38, 40, 58, 44, 62, 48, 54, 58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 16
  | 5 => 265
  | 6 => 160
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbc7d744fbb33b71ef0ab04cc84f5a37c6feaf73c556a6adc15c13fabbdc5d6882d4369e71e30f5a70cd21be680b02a7659ab3bc5a7861b14253cd4a211806eb
  | 5, 0 => 0x37233e3a3656af3636152b563591c7f0329c41d130a220093056bfe32d9637b52c8ff2f92a8d1a4e2a37ad50284422052811723427cbf797279468b2255adc7524e62815233f3a9821b1d16821293529210b4c482034be7f20098efc1f6343821f06394e1cea42921cd1e9e11cc11bf81bde5a7a1b9ba9871b60efb81b1a41391b01cd5c1a1dfed919a187bf192a001e16102f2d148688ef14827b18140a8b1113833341136cf688117fa3d5113c6f3e0e5a442b0e482b340e311d910da6fa110cbfe7d10cbb82310c86ead30b9b72f30a97b53a0a233a69086bf204082918a1078d39210758425a074be2c605f68a880336d51c02e40694022c0cd300857408
  | 5, 1 => 0x7592b4fa7398834c73862e6a72fa960072f2a9ad6f2777786d3499896c148a4b6ab816a469b4c0f6687b038068157d3f65f232056556dc7d63d887c662e7b5ec62026a24608b73af60681beb5e926eeb5e9151e75e747de05da6ec165d3a2cd05d284e2b5c2b48135a5310a259857ed858156647561fedf55514444d53c5d61a521dcd545189b2b2513642ae51286d754d553e544d19b80a4be203cb4aa3a3bd49a6e91148a981f54842d00d47c0968d47813d3f4757582d466c73ce45b33ca1436296144138459a4105dd5c40e6249440a9e3d93fc615563f7531833f6de0e93eedd9b33d8dad733d10620b3cfa39ca3bbf583638ea586e380ac8e037ca4930
  | 5, 2 => 0xb2e562a0b0f00914b099661aafa7e0ccaf03c273ae94dfbcade3b335ad3c570aace42f7dacce9bd6ab0c623fa9dcf615a707f64da62866bfa5e7e70fa31b1358a304c2b8a2c3edefa1821a64a07cece19f895c329eb1b0a89e745dc29e694cf49ccc54fc9be4ca569ac85db49a4e542599c4c6fa992e44e79683c913951f676894f9e6d49494d1ac927423bb916fa8219070b0a28fbe66258c4008aa8a1c68918a1ab9c689f341f788e8f749883b9cb88669e86d864e39a984443c84829fc5f6820105b581d2872d81445a6d80bd029d80b559408040a4e0801a738e7c65c9137ad920107abdc04d79b910d27844bf5d77b9f08a7731c92f7716e0c775aec861
  | 5, 3 => 0xf1a090f1f1707268efef4e77ef0a9841edef289ced4f052aeb34814ceb2b7489eae34048e7f78fa9e7a135d6e7100503e5a8383be5959197e576e55ce54f670ee53ba0aae3b052d9e1a3cc49dfe7920bdf8925a8df554226ddaf1bacdc00017bda25322eda1ef274d91d3529d84ed5efd6ee9052d547a33ed34a8e6bd28c45fad2715d92d23bbaead15793a4d0ed21dfcef30017cef2c42cccb00ccaca5a9577c911c2a2c883d2bcc80db6dbc5ceb85ec5a642f3c5762134c56a1bd2c45d991bc3abbc83c36ffa0ac2687832c1776d16bfa75091bf4752b5be470af4be1de45aba5e7585b8b00e46b828b676b6da1d6bb5ad8d6db574f60cb4dffba3b2edae69
  | 5, 4 => 0xff16fbaafdf6ec6cfd98f1edfd2661ecfac5712af5bae9e7f468c09ef261da63f1e9703f
  | 6, 0 => 0x6d3499896c148a4b68e5567068cf341767852a306304fc6862865e7d5c0cc67b5a72549f5a5558095900de27586bdc58582b078f4d2dc2674cdf4d914c93db9b4a70dfc0483c905347fdffd5473ad308466c73ce45631431450c2e3143ca1e2542a4d7b041c788de41add2ab41682c4a412a6f453f7531833f2ed2b23eedd9b33c7af9c83b4d48c639b2d1a638289a4e36c831cd3600305b3393bf1331c95a622deafb612bcc839029fd525229186e5427a2f807270fe1ba2646545524f7bb4a2470867522fd99822078518b1f7c0f2b1f1bda961e20ac6f1d9568471b59f4e91b56082417b655ee12f1c33112a1467010e18bce0f9f7bc20f0569e00a421ed2
  | 6, 1 => 0xd6177c6fd2ee1009d0e595b0d0d7ae80ce85b9cacbc489f5c8ce0a5cc7c68884c7a31cb7c6adc8bbc6330426c429b0e2c3c15dcbbf16e425bef230a9bcda4e93b29a675cadf05bd0ac1fffb2abab4b52ab220387aa01f449a9ad1fc7a7d06f85a62866bfa3af65cfa26d55c3a16944b89e144f3c9d084f769c0957f79aa2ba4a99f2e1fe951f676893dd575c93787a5492ac877d915cd8778e525c5e8d99ad0a8d23d72d8c55a9f28ac78e4689fbf8598973a6038730977f86b9d330862d5f67861b12ef8557cf1d8459ddcc81a0d120818a94678176b9757d1800dc7c77e20a7b35d1fe797b293a74685c7d7414286773c6f5fc7310d2b97194facf6d738d91
  | 6, 2 => 0xff16fbaafdf6ec6cfddc0404fafa2682fa5da689f89ee378f67be79df54d5ec9f4d5c5ecf487864cf34d38eef33de235eff19a92eedaa07ceed2f71fed559ffbeaf8e190ea4e3e79e5bdd983e3fe4f6be1607d66e11833dfe04aa215dec720ceddd7c22adc4a21ccdaa5b390d84ed5efd7d25ed5d7c1ea25d6aa553ed6904ec9
  | 7, 0 => 0xf438b0ceef945754e12e7098d1229a47c872f5e8b88e7d9fb0c2758fad0b7792a4e5cfac9e7b792b9c08994085d3f3cd7d2307bf616ad6cd4e683ff44a86810820b8053b1a3d9d91033d054701faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa22aa22aa22aa234141414141414142aaaaa80000000004444444444444444aaaaaaaa0000000155540001555400022202220222022200044004400440044
  | 0, 1 => 0xaa00aa00aa00aa014545454545454546200220022002200441144114411441188888888000000011110000111100002aaaaaaa88888888d555111155551111
  | 0, 2 => 0xaa00aa00000000011111111044444446aa82aa82aa82aa811111111111111110000aaa00000aaa00014001400140016aaa8002aaaa8002d550555000000000
  | 0, 3 => 0xaaaaaaaaaa00aa0155400001554000008888888aaaaaaaad5555500555555000000aaaa0000aaab414141414545454402a802a802a802a8000444400004444
  | 0, 4 => 0xaaaa0000aaaa22235555100155551000000000022222222545054505450545022222222000000014541454145414542aa200002aa200004440000044400000
  | 0, 5 => 0x20a020a020a020b5140000151400002a802a88aa802a88d55555554444444422aa22aa22aa22ab5511551000000000000002a8000002a8000000055555555
  | 0, 6 => 0xaaaaaaaa000022220154015401100112aa82aa828282828444444004444440000000000aaa0aaa15545554555455546aaa8000222200005544554455445544
  | 0, 7 => 0xaaaaaa01414541454145414400000002aaaa222000055550000444400000000222222235541110155411102aaaaa802aaa80005555110055551100
  | 0, 8 => 0xaaaaaaaa000a000a0000000155115512aaaaaaa800880088011001100110011aaa8aaa8aaa8aaa84400440044004402aaa8008aaaa8008d500550044004400
  | 0, 9 => 0xaaaaaaa0aaaaaaa15555555444004402aaa80002aa800005550555044404440aa00aa00aa22aa234545454541414142aaa00002aaa00005555111155550000
  | 0, 10 => 0x8000800080008000155100001551282828a8a82828a8d51155115500550000aa008800aa00884454445444544456aaaa222000000005500440055004400
  | 0, 11 => 0x88888888888800015555555555115512aa22aa2222222225555444455554444000022220000222355555555555400022202220000000005555555500000055
  | 0, 12 => 0x2aaad555554455555544aaaa8888aaaa00015555555555415542aaaaaaaaaaaa2225555555555555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x43c3164120870d40a08a944203c21341e3858a40c2c500406083814122078e40a08212422407844063850d4060830c40e1858a4122038640a08201406080804
  | 5, 0, 0 => 0x63c20140a0c406286544820c106a890418a1953e5c30436a0cf0f080541881e3822831e1050151e1821d36a70115201144821e382283043ca1252a4078436a0c10f341141860864c283045c2015
  | 5, 0, 1 => 0x61c30414a0c1150e514a8f082c52881e182285069c78608a0c1041a4941a60490228f0c105255061850d28a0c1241a5144821e191a83043d11451e1859436a0c78e145141a11e18a283101820d5
  | 5, 0, 2 => 0x543c30436a7c1170c514e05045422ac1e1858a5063c70436a087863a51410f084942830c1001b51e1851450a1820b1a6d418608295a83421820d5045480f28a54f0f082d55211e18228304542295
  | 5, 0, 3 => 0x6c478628a0ca8f086141b00c34da820c2c69450654f0432a0ca841465410f1c2ca28608286a8506c10861aa0c1041abd410f082c0aa11e182285063d22e08a0c12d0c1141951e1102830c50c9b5
  | 5, 0, 4 => 0x60980f02a0c104026541822e10928310547945123c30414a241151e51410f0c112a860864da85060830d28a0950f0c5141070c105a822a3c2335060990f28a0c4070c5141820c500289041c3145
  | 5, 0, 5 => 0x41820050a0c386286d588f0c114283703c31456e0878608a083043295419c04d422833c3c212506083046ca0c784144941821c106a836a3c21b50608a8468a0c10e286541820e182283621820d5
  | 5, 0, 6 => 0x63c30478a5481e1e1141826a3ca289103c31452a4078414a0ce024811419c0454a2821e185bb500141150880c13a1e11418f4810da832a3ca1b50418a1950a0d204143541b9045422821e382285
  | 5, 0, 7 => 0x60990728a5478436a141820e38a283043d2145423c30416a0880f080541881e182289043c3045043c20b24a3c30b145141821ef822832a1069b53e5c30414a0878608f5440f0c105a8f0c1051d5
  | 5, 0, 8 => 0x6083861aa0d3022a1141151e112a8304546945061851432aa8786082941c11e1822831e3820a5062030432a0c304140144820c10ca86082c50d53808a8450a24786286d41c00c10da821e1823f5
  | 5, 0, 9 => 0x61820d30a0ca97086d62821e182283601850d5060830d88a0c1400c5141151e514286082cc9b506087845ea0d086086541912a3c228304543845063c31430a0c1431e0541070c514283041c3425
  | 5, 0, 10 => 0x120878616a0830b286541c81e18a28f0c10c285062030d28b1c1151e11410f1c105a8904186945041820b00ac4786082d430414654283103c7145043c3048ca2410f1c5141b1801822821e185945
  | 5, 0, 11 => 0x6c430432a0ce02080541c92a3c2282203c21250620a8f08a0c88f084944822a3c22830454b945061c30a28a0c784026d440f0c51428304c87845062038608a0c106080144820e1822836a3c20a5
  | 5, 0, 12 => 0x1e18a1b50a0ca8414354e022a105a830c1159b5061c30436a0c14b0c114a8f082cda832a84784506087ca28a3c304369541861a50da832a787945063d20414a0c10e086541951e28a2831e38a1b5
  | 5, 0, 13 => 0x70030414a1820d36a1410f0c512a953c3c22852a3c20a50a08386165144881e1822cf044078459c0878628a0d22e083541cd2a3c22ac1e1859b5060a60f08a0c10f025141953c106ac7043c2125
  | 5, 0, 14 => 0x58c478616a0c1320e1141820e3822820c106a55043c20150a0ca8f084d41820c129a83043c2525060870d28a0c106565168821e18a283041c3145045478b28a0ca84326d4182a018a2891e185145
  | 5, 0, 15 => 0x608784aea0ce02084941952e1052831e1825650608a9432a0c784246d41821f54228f0c105985041869450a0c1150801580f0c2c528362547845043c71450a0c1540c5143041628ca891e1821b5
  | 5, 1, 0 => 0x3103c3145120878628a0878403656c021e182283481069b5103c30b28a1410f0c5141070c1142832a78b845
  | 6, 0, 0 => 0x608786096d80032a3c20a5060878608a581820e3c3146063c3041451818f0c10da86b40c106083580030454b845062010f0c5180031e18a1b506701151e1181821e1823b600083041665560304182196b40c10f0c5181822ac07846
  | 6, 0, 1 => 0x77010608358182ba3c3046000c10f1c5141b0423c3046060878628a1818f0c105196000c10f0805400f0c10da85077010f0c5181821e1822563e0c786086dad021e182286069810608358e05043c3046000c3041a6d40032a787845
  | 6, 0, 2 => 0x878628a14003041822b5b80878608a18051043c3045000c1070c117003043c30460008a8f082d5603045478463e0c10f0c5181821e1825f606c0786086d800305403045043c304165180021e182255bc0c10f0c11800304186945
  | 6, 0, 3 => 0xc40f0c114009043c304506098060835818f0c1059b604c150f0c11819c043c3146001410f0c1140030454219506e410f0c118182603c314600083041aa14483043c304606083042865818286547846060878608d1802c043c30b5
  | 6, 0, 4 => 0x6087861a518f831e1820a60608386085180030c1050d5000c124083541821e185946380878608a1800f0c1059b5580c786086d818f0c10528604c078608a18003043c2125b408786082d80031e18514506701060835818f0c1069b6
  | 6, 0, 5 => 0x63cb86086d80021e185945580c10f0c5180030c10c9b5b808786082d801f045c30450008786087541820e3c3046003c30414a141822a3c2146b40c106086580022a407845062010f0c1181a6043c30460608786290981822a3c2016
  | 6, 0, 6 => 0x6087970c5196021e182286000c10628654002543c30450620786085184821e182146077010608658003043c7045000c106080140020c1058d5580c1060835b083043c304606701170c1181b01e1820a6060878609119603623c3046
  | 6, 0, 7 => 0x6098060865b1821e1820b6c40c1151e1181dc05403046000c1351e1140033808a845063c30414358e021e1820b6000ca8f086d41822a3c2126000830432a1418f0c1058a6063c304286d81301e1820b6b40c1151e11800304c030d5
  | 6, 0, 8 => 0x6083041a518483043c3146060878e085181e4043c3046073c1151e118003043d2045000c1151e51419c0418219607701151e1181e3043c3046063c304326d8003041c3145003c3041629410f0c114256b94410f0c1196031e1820a6
  | 6, 0, 9 => 0xc40f0c514009043c3145000c1400c1141820c10c8060008a8f08a156021e1820b6043c30428a1818f2e1820a60608786099580031e182185060878628659603050030460608786288d8003045420d5000c304146541821e182006
  | 7, 0, 0 => 0x60980f0c1180021e1822853e0c10f0c118003041820d5060878608a18003043c3145077010f0c1180031e1821b5b40c10f0c1181821e182196000c1151e1141821e18214606087970c118003041821950008786082d5603043c3046
  | 7, 0, 1 => 0x608786083581821e1820b6000c7860829419c043c3046
  | 8, 0, 0 => 0x3043c3045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f3c780c99b23fc0141ffffffffc050701fd607cfdf1c1870f
  | 0, 1 => 0x1f3c780c99b207cf1e03e78f0ffc050701fd63ff0141c07f58
  | 0, 2 => 0x1f00507fe02807cfdf00000001f0050706041f83febe3e00a0
  | 0, 3 => 0xfffc78001f96000febffe7ff81fc0538c99b23830e1e3f80a7
  | 0, 4 => 0xe03fac7f9ffe000febe3e7ef80000000c99b2380feb0007e58
  | 0, 5 => 0xe0c083801f9607cf1e1ffffffe0c387ffe028003000e007f5f
  | 0, 6 => 0xffc0507061c3c7ccdd1fe7ff8003f2c0f9fbe380feb1ffffff
  | 0, 7 => 0x3fac0c99b2000febe3f80a70000000f9fbe3fcfff1c07f58
  | 0, 8 => 0xffc0d3801fd7fff0140000000ffffff800000380feb03e78f0
  | 0, 9 => 0xff3ffc7fe028380fcb03e7ef81f3c780c99b2380feb1c07f58
  | 0, 10 => 0xe0c0838fe029c64cd903e78f0e0c387f06041fff01403e78f0
  | 0, 11 => 0xfffffc7ffffffffffffffffff0000007ffffe07c0141ff80a7
  | 0, 12 => 0xffffffffffffc7fffbe3fffffffffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbe7dfaacd9b2bf8a801ab54feffea007a1fc0356a9fc83040a
  | 0, 1 => 0x9e3c7a3dfbf2e50a1e968d3f5d5aa006a15003fffe03fcff01
  | 0, 2 => 0x9e28006adfc077efdfc54ab010b807f1020407d1fe03bf5400
  | 0, 3 => 0xfffe7a6a1f800a957fffc7ff40bc07facdbf2d870e160300fe
  | 0, 4 => 0xf43f80fa1ffd00001fdbb76fe2a40002ddbb2b50f801a85400
  | 0, 5 => 0x224480ea1d80279f1ebffd4fe6bd785efd5000070016002bff
  | 0, 6 => 0xffea00b0e102b7eed95a854f400157f7ffffffd0a801bf7cfe
  | 0, 7 => 0x15fa3cf9f2c0057fc1780fe001580eadfbfbf8fe01fc7f00
  | 0, 8 => 0xffea80800a3fbffae02408301dfbf7f050a003d1fe033c50f4
  | 0, 9 => 0xffbfff7fff003d0fc01bf54fe9e3dfabdf9b2b50fc01fcff00
  | 0, 10 => 0x5c03f96fcd977cf8f4618385152ac07d6a8012878f4
  | 0, 11 => 0xd5aa007fff3fb7ea9fdeb7ffe0a4000ffffc0356a801ffd40b
  | 0, 12 => 0x1ffff7ffef5bf807fffbfbfffffdfffff4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 102 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 102 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 102 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 102 then wireAt i else 0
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
  | 4 => 11
  | 5 => 310
  | 6 => 290
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xefd84216d6632aee8a5a6d40887b5c21745a8ce26cb5f03c5d284e2b502e629733b7c98131bda7b9070a80cd
  | 5, 0 => 0x36b6f8cc3393bf13323abda831cca9f431b1c582300ad86e2fb4a1712ecc07262ec4bce62eb85ff82def36912d7ffafc2b4149852ae4ba782a8113902a6e58e12a1beedf29b6354728e5b93a27bf37c424e9018824461b9a23aabf412378bd4b2209925d1e332f3a1cd5f5211cbbad281bd02c961a3d9d911a2afdbc19d4c67b190a4024188d805d18844865186d72ce16e8174815fd85d81380465011fecd1d11fde32611904abf114826e10fa330d30e910dd50c99170a0bd6997d0b0b64fd0a24348d0a19722f09eb55bf09d06d5709c6f7a308a6e86508022d1007dcc3c9066213db045a4696033d054702f8bf0502134f5101bb2a81017ac107007bef9f
  | 5, 1 => 0x6e58a1236df2c5956d015bd66cdf2a566ace96a36aa9d08b68cfb5286556586865054b7964f5477a62c5624062865e7d611079bd5fa26cd85e33a5fa5e0e517e5dc8ac705d054a045bec82db5a386222596cacad588844ee580b675456edad4e566549135583d5cc54df598f544374135430f9a653497b37532f3c5b52db913a52b0b4b85260dd2151ab90c64e683ff44d5c959d4cfad8264c1dabda4b699ad64ae24306497fa03848b25dcc483e4267483da96c483c9053482203a6473ad30846296f8044ff66b8444b92d342bac4d941682c4a40ec5bc440e74bdf4041c3e93fab2cee3ee07e903dd6c8953dbdc3b539b2d1a638643a23380c1a87371bb80b
  | 5, 2 => 0x9884efe897be21ea97a07ee097139868968e5c79963ca8b794cf0736948904829439573892cee96f91596b689119e466908336428fb87d928e6c59458e6304858e525c5e8dd96c738d953a738d951d038d0d9a748cbb23138b8c42128b6555398a0bb93d8909fbf2886c4b5d85f9061b85e62f2685d3f3cd8500303583a003f58337553482c9766581b8aeee818a94677f169c8c7f053c0c7cee11677c09e8487a7b205f7a27641179b89d34792902dc78a42ebf782e82a47808f39e770db1d176b32f2f767031ce766569f074e13409747316587464bcef745954d17310d2b9723474fc7214008e70885186702ae5046fb82ce76ef81a526e83df5d6e7ac7d0
  | 5, 3 => 0xd581e0dcd4ba555fd4061f9bd24c9b75d2377178d2276d79d0218548ce5bb87cc8ceb7e6c8339ab7c74f5b7ec5c1e77bc529a807c46aab2ec2d8b26fc075afcbc00db739bf75ace5bd2f09d0bb36d92ebaa3090db9dfadc1b94fd1d9b923293bb88e7d9fb8146905b79fb4a5b448b408b37e3cd0b21cd012b1fdf7b4b04fad2bafa3cf22aeaa0a31ae09e8d4ad73e9e8ad0b7792ace1ede3abab4b52aa6fe27ea9d16a99a7d06f85a562a871a4cca71ea47e3339a4558767a254054ba15ee7d6a113d0bba079fb3ca059e383a00c0a8f9f6ce3a79f6b0f7e9e7b792b9d5141ca9bf6e2e59ba959c49ad007119a894a869a6e621e9a46c5b199944c5d99184080
  | 5, 4 => 0xff34a6efff18bc97fea9777dfddc0404fc31916efafe34d3faf37397fac76072f9620031f790758bf6a6e839f69499b9f5933c41f487864cf47ff241f438599cf431f6e8f2325634f22f7448eedaa07ceebcba66ed7a743ced5d92dfed063c23eaba9237eaa59e17e92639b5e8159fdee7ad3390e7033ddae57e8eb9e4ceee6de4433f42e3cd3122e3c6c828e386c55fe2fed1e8e1bcf8a6e12e7098ddfa8a64ddd5cac6dc2a4051dc078f9ddbc13b40dba8ad38db8037cddb31bdeada711957da2968d8d91ae0edd81a8edbd7bc221cd7a932b2d666c232
  | 6, 0 => 0x33f5626833c810ec339225153330c9513263aedb3163803e2fdc2a172e90e03b2e5c8bc22d4f1bbe2cac6e8e2c246c5329e206dc29a42bec28d6cd9d27dd5e9b2767a2af263206e4244abdba22dd9ca4226651e721cc15b120e937f12051a90c1ffbe60419b565d91943b97d175bf37816a63733154376031539161d1380465013756b1e1355d8d1133c174a12461eb011b6feb810dcc651106662df0fda308c0fcbd32f0f316e9a0df60a700def5e8e0de22c090d603d620c99170a0b5e997d0b281df30b120399095110c20838bf6e06c6225405dbbfc905ae739b04ef2b3004e11b64045a4696040787cf01dd3755018fa1c000ec874e005183e9002d1a21
  | 6, 1 => 0x77fda36676534a66725c7890723d3aa8714d9ca8709df2ce6db4f8616d5f40206d4e52e86cd73de56787a0be65eb53236505540265007d2a62872e25616ad6cd5e5d17965e0f38715dce554d5cb7dc245c4358d95aad7f8c5a684d16581a250b580ec50a567aea5b55d6a59b558e07235520dbb95472438a54687809528e114551b8614d5134d6174eddb08a4e0866dc4d54d3a94ce1e6e64c8498174bd84eaf4a8681084a7d49104a5d770a499dd5ac48e9f6c2483fb10e46c3f1824558303445093d40428560cf4236b40841782dc64136c7c441198cc14082b7d03f3ca5fc3f087e6b3b0dd74538eb2da8389af75a36fc7e4e364db4603607d9b83583ffcd
  | 6, 2 => 0xb099dacbafb786ceae1cb33dad39bea2ac1b3a35aa6fe27ea962e3a7a90a14a1a7fd0293a76663cca5b7f3d5a540dc19a5170262a4e5cfaca48f84a6a339ffb7a299ad30a292d48aa2130047a1bc92ada067ae8ba02e17639fcf63619f91547c9ec082bf9e8d53559ddfdd9a9b89bde99993fc5598b6ee84988dc7ea98029d5f9560467f9409aec992550bd191ff336591c85d2090cb0ee89006b7dc8f69c98f8f4fdf338f166cc68efe3bb08e8b461c8c44c76e8c26b56e8c218fa68be7ff488b03fdee8a016f8989dd407289177112889565868634cdb68386263081791e127deca0477dc0ceb27db42a847c4ebb707b62296b7b4d420b7aa9ae6b78007311
  | 6, 3 => 0xe48dcfade3e22931e36f554fe2a4a7fbe276f2b0e12916b5e106bd8ae0d1f76be02c2911e00ece27df8881bcdf87792adf527218df503134dd17039adc8f015fdc5800a5da3f6721d88a11b3d86d9421d7aaabc7d6bca636d62c6ff9d5cacec8d5a49964d54d5e5cd4675f3bd4191629d0c273b1cea83d2ccdb6f55bccad6bd0c9ca584fc8b7cda3c79a7315c62e3ea9c492eaf1c482e6f2c328de13c2a3927fc28d1a22c17fe893c12a65c3bea2891abe66fc16bd4a6355bcb6dee2bc7c23c6bb3a59e8baab389cb9d7929eb90b1695b8ffe0e5b89ae6efb81aee53b6cffbabb6ae9b28b3c83959b3201203b31f830db2b87f38b28a5633b26930b2b0da38ff
  | 6, 4 => 0xffa517e6feb5ff2afdfd34e7fded5155fd4f6edffd38dddbfc7971e2fb88c0a7fb683c09f8cb3ae5f70f6671f66b0519f65de482f64e657ff60067abf5584717f52eac9ef4d7710ff416a3faf4116b4ff31d601ff2919e79f1e2ab49f115197fefc58a0aed2bffb1ed22d9ebeae7ff0ceadc9f0bead57825e7eb325fe7427c13e718df22e6b4f896
  | 7, 0 => 0xfd6d7d12f9219bcde96adfeab9f5ec8ea92b7524a21300478159b5295f32b75e4a759e843ee011902957f7c71a38d814188d805d12ad22850c99170a02274ca8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100200000384010007101c108120301014406000000100c0710180002103000102000001840c000508000085105001802008000880d8203101b0006203001882070430480d2201101b4402203400804060021440000000003000a203000000068101880c00000028400a203000000028531080d0a6410000000002
  | 1 => 0x608044064103880d0003101a0402203608144064100880da0429019000e203601004064102880c82201018080e203480824065100880c2007101900022030100c4061210080da020901800021000800c406c130080d80201018280e203001902000010040c8005101b000220303014406d020480d8a62101848c0203
  | 2 => 0x851030018a2060020440c0005081800c9103001002060010440c0007081800c0103001822064101880d0260101904c0203609004064120080c0042081b040e203608804068103880e1060901a0440203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x81060c1810404080
  | 5, 0 => 0x101cc00005cb15284c392221c38d203c60e1a3000b14244000e18284
  | 5, 1 => 0x99295488cd1a00890803480f803c74e162628d8a142c81a2664007
  | 5, 2 => 0xc8d0738b0031600d7ae5a68013142962b3e015293400028309c027
  | 5, 3 => 0x34e43810eac00a3ee0ca70a50fb76c1c0006aa8d0f68000335c6911f
  | 5, 4 => 0x3468b264648d000aec28d120061300e82b212dd62c3414f0030682b9
  | 5, 5 => 0x3ebc00a34b1ac00efcd047c9cf000a145a6008cd3d340043c0aa1aad
  | 5, 6 => 0x5314d107110298006179f0a00543480054246ada21003400c1c8209d
  | 5, 7 => 0x8e253142a640286a0ca090ab12932a64d132e0004650bd69b00ad61e
  | 5, 8 => 0x248554f403400b99226e6991a3a7039a629cd3090f41930e00283
  | 5, 9 => 0x9b93468d1334f4baa0eadc09002804a1c98d00
  | 6, 0 => 0x9e256070f304892d30d4b0e003ce9a566002c1e5870e24d1a341cd26
  | 6, 1 => 0x593c2d11200d4f347878f3c244961258b1aa27c79699402850e24d16
  | 6, 2 => 0x120029ea748b1830604a6a224b00347c3cd144c38a12602d22c00d4c
  | 6, 3 => 0x26028a70a26a160a5804d9c14d161214480345931500626009a4cb09
  | 6, 4 => 0x9a61351a29801a594cacf15326d13025350341691a133c289a260287
  | 6, 5 => 0x98566d03060f1aa4004899b34c1a4d468ac9c02654132cf854c4c485
  | 6, 6 => 0x4c68b4d13345093424d4d003e987309a6854c62896347e6264c004cd
  | 6, 7 => 0xe28a9a1224d099b300054c3ea545814d510b3c00913367183026785
  | 6, 8 => 0x2d3c38099327cc2c784cb001c49a0e4e6004c626009e7c04d133cc00
  | 6, 9 => 0x1309
  | 7, 0 => 0x121c3870e24487121c3870e1c387
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 2 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 265 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 265 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 160 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 9), (2, 6), (2, 10), (3, 7), (3, 11), (5, 4), (5, 7), (5, 13), (22, 6), (23, 7), (25, 9), (41, 9), (26, 10), (42, 10), (27, 11), (43, 11), (29, 13), (45, 13), (30, 14), (46, 14), (31, 15), (47, 15), (17, 16), (18, 16), (21, 20), (22, 20), (22, 54), (23, 55), (25, 24), (26, 24), (25, 57), (26, 58), (27, 59), (29, 28), (30, 28), (29, 61), (30, 62), (31, 63), (33, 32), (34, 32), (34, 38), (35, 39), (37, 36), (37, 39), (46, 38), (47, 39), (41, 40), (42, 40), (41, 57), (42, 58), (43, 59), (45, 44), (46, 44), (45, 61), (46, 62), (47, 63), (49, 48), (50, 48), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (53, 52), (53, 55), (53, 61)]
def r1sG : List Nat := [1, 2, 1, 2, 2, 3, 3, 5, 5, 5, 22, 23, 25, 41, 26, 42, 27, 43, 29, 45, 30, 46, 31, 47, 17, 18, 21, 22, 22, 23, 25, 26, 25, 26, 27, 29, 30, 29, 30, 31, 33, 34, 34, 35, 37, 37, 46, 47, 41, 42, 41, 42, 43, 45, 46, 45, 46, 47, 49, 50, 49, 50, 50, 51, 51, 53, 53, 53]
def r2sG : List Nat := [0, 0, 9, 6, 10, 7, 11, 4, 7, 13, 6, 7, 9, 9, 10, 10, 11, 11, 13, 13, 14, 14, 15, 15, 16, 16, 20, 20, 54, 55, 24, 24, 57, 58, 59, 28, 28, 61, 62, 63, 32, 32, 38, 39, 36, 39, 38, 39, 40, 40, 57, 58, 59, 44, 44, 61, 62, 63, 48, 48, 57, 54, 58, 55, 59, 52, 55, 61]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 14
  | 5 => 284
  | 6 => 670
  | 7 => 504
  | 8 => 159
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdd9af7be862a321e67e11385d29f3e33a5b9d0a38f64b8538f509702ea42f2c2476b06d1d69cc461a959eec12e2f8f6095b3c0600985b61
  | 5, 0 => 0x35416f75341088b63398507d32e2cbc03230262031e2df023199e85d31407e39305986fa2fe1420f2fd47ddd2f8f05732f2fef332df85f4a2d100e1b2b792b172b53f30d2a17c195293cf9a529169114285d3932283a3ad427f414a727d0f949277feaeb272f7c3c265cade725ace1672455cd2e239f4d3622330d2721c041cf1f4b42401ed0d1641e8f06031d2e728f1d0a956c1bba98c81b99064a1aa95e631977a1cd18195c01171cef4e150710d814a7755c13cde6411353efb712d5a39012a5d9cf12a0294b118095760ee4a95a0e02c2440cdb7b580bca61ad0acffb970a9ca4b709dd27c4087cc2300710e6d7054f739001dd8ceb018d9a2200463290
  | 5, 1 => 0x6b895e196a1423bc69a145ce6762df13670c813266ca27e9666402876650315f6510e9ba64d47cfc603fd8ce5ec6a3555ebc95465e6bfb2b5dfdc64e5b64322f5b3707c55ae901675ab0b3035a165d8959f831d3575bc2f85636fd4e543ecced539a1a1652720eeb51ac523c518320ae51226c90508061dd501720524f583e644e3583f14c5da50d4c28ff1a4b4ba0724b33dddd4a430e49481f18f647e6ca92477e60d9472e496246f0a6d045e530ae4515163944cd12594491da87447cf620446b2da84463d0ce42286d0e414ad3b94061fcc8401971c23ee269cb3e1ddb7e3df19a373d4d37e13cc3dd413c8e55f33be079853aec00d83a0fafbb39658c69
  | 5, 2 => 0xa8bc2c05a6d17c89a685c27ba4a893e4a4a1d0d7a440db95a427da4da3bcb7a2a34e82c5a0dd7daba009d8329f59e6b59ef5f8029bc5e5389a93be799a80087798d9f917978f5d8895ff12069579c4359576626d92e894e5927b872891f66f8a91f09ab091deab739149176e90eddbdf90849a548f014fd68a4bc28289f2eaf6870cca5e861a2e33846b8c8382f4eae2828b471b827046828240469e817f76ee80f4a0f27e97c0677d14033d7ce751357b597ada7b3db53078dba936779e656d752f4ecf7511eeac748a52647391c77b735045c2721eaf0571c37c8d7135e39c703a15797019ba2d6fa65e116eb58e7d6eb3aa726e00f0366db8eafd6ce045fa
  | 5, 3 => 0xe1774ad1dee69d5adecabfcede0de52edd5d4552dd325c92dcf5c78edce50067db8f5873dad024c7d9520d6bd86e28fbd85840d9d7b9d8f5d6e4d0f3d66c8c08d66a932bd64f12d7d5939369d54b8b68d53df92cd51cbf97d3606c3fcf74ec4ecec584cdcce7f7e0cc6e0156cb43fcbdcb0131a1c89cc4a2c866749dc7c102f9c7ad1cbbc6a35406c315fbd5c2c3dfd4c2245043c1e4cddbc1db8778c134a85cc1202020c106d818bfa99827bf760132be859fc1be8453cebc1a2380b99b64fab93123c8b840d956b686a013b56cd09cb4f71a88b3ff417db30a14a0b23911ffb125e390ae348ce3ad5da6eaad49f0e8ad1b06c8abba6b5dab1a4536aad8c4af
  | 5, 4 => 0xff131457feb6ad05fe1686defd842035fc6c98eafbbbc278fb5d9753fb14dcb6f89d1284f861f7bef72b6664f70babd6f2a68c01f28a2893f1d0d0b1ee6e94eeed7c4a1fed1d301aec492be6eb585c52eb38116cea83c166e9a2b079e9367479e9347b9ce87605dde7efbf30e7136e13
  | 6, 0 => 0x19f8809e19ec7ad8194d7db81929822d187585ab181bd5bf17b3ce621797f0d6177170ee16c94a1b1672981115ff8d9a15ced9a815b2316f158aac78151420fb145c897b1457829313cf5a9713aa57e1139d55cf12ca27a9121f3e7311f4fc0a113b5a031125c5fe112571e1108709fd0f39bd100f10ae6d0efd143c0ee5c09a0e60c4710e18bc700e0b2a340da2053a0d1c199f0c510c860c2d9d470c2b4a0b0c19dced0bfde5d60b5193f50af3286c0a3edfed09d59447099222830922416a08de489108c331de089baa13084bce6e0792b5d507904b7807294c5e05b528e8058571770570747204d2bc2b03fe10b503ce62a9024a388a0133a5a50042f384
  | 6, 1 => 0x35d3889935b88c0c352a263834d6738834b0c9a334aead44342f12e233d527e0331c298e3218192a317a637a30fed2bf3040e9512fe85a292fd8dcde2ef670212eec328f2eb1b1d92e87d38f2e8481392e5bb3862d26a1a42ca23b6b2c68b7702bedc5d12b73bd092b57599b2b46c17b2afb7f4029e35426296ecb56287dfbc22829972e27e4d59527e3101e26ae2d452697ceb226497b2725ea6122254cc64925155ea0240542742350f26e22e9da1922649c5e2203a58121dfcf9221ae91cb214336e520277493201f5a531fe602101fe09f1b1fa563c91ef5327c1e9cea411e944a1e1e761ca51d8b69621d7873811bab387d1b78dd631a1cd7631a1b66fe
  | 6, 2 => 0x4ba2d4984b6d5a534b33dddd4a9f649a4a869c1f4a72d10b4a430e494a25f69b49d6555449d5d747493026eb487c5bd448647ad147b1da624799733246da712746cff34c465cc7e54542e569449792b5441c349443ae9d7b439d2c9f4369d5bf42aa58cc427d8da2416bc0e24149f3384103894f4061fcc83fde17df3fd9f68c3f60ee703f0f685b3e72a7173e1ca4983e10a9ec3db33c943d3f60d53ca6e0d23c9696eb3c38b3c73c3297763be079853ba41c433b9753033b2721a33aaabdf33a5acb2a3a49d35c3a3b2313396b4c763913639838bc1b28389760d4388336c33842b2963823ef8837ec5dff37850f67370be3c736e3b7e6366935a73651513d
  | 6, 3 => 0x6421241563ea434c62e4f29d62a51d0f6213dfb761e3c21c61768c97616b184c61076bdc609e2a51607e047e604d1bf35f4dda2e5f29deef5efb9aa75efa277e5dfdc64e5dea9a3c5db2b5a95c9f46db5c8f62305c6c7e3e5c53e6ce5bfa0f5c5b6b82695b335c305a9046425a8d72d75a48494a5a146e3059c635635997e00a590755a358d565cf58af191f58115a0057cefdd357a86f9a55d7c67455908e30556cc8ad54b478875450623a5417d1e35407081c53f0eca0526cd616524192fe5157a74c50e68d0950bb82a85067ff654fcb793f4fa92a814f63611e4f3642cf4f14d5bc4ef4544e4e11e7914dd441e04d74a6644cdbbdea4c9b17494c0340fe
  | 6, 4 => 0x7b40b9687af7e46b7aa89d157a6cedf37a5bc1ac7a04c72b79dbe4c97994105a792f2dd078e6a2ca7811a04877dad22b77c70d9877af9ad3776fd5fd775adc42772173df770974bb76eb0c8676becb3f7669297e761a68e9760b20f275910e49753ba82774ddc82874adaa8d73e9e4a87363706a734d090172dce0c37288729171f3f61971908bc670e267e370d6acc270b54c176ebf87cd6dcb54cd6daed7776d7c3a2b6cfee9536cddb9be6c901dd46baffcc86ab0100a68daa0d068d3282e68b9b84b68ae731768a1aee5685c367b67eec72266ff1f3b66c59052661827fc65f030a865dd3f23658587de6582d8a26578b5976536be8764ee903564551bac
  | 6, 5 => 0x9217b27e91f0218d91db2e5091194f37910be4fc90e36d7690849a5490840bcd8fc512e08ec156718ea1a1b18e8210cf8e23634b8dbedca08c674b1e8c2d20648b8c64198b3f3ff38b24cb338ac4f82a8a93709d8a79834489fd6def89ef9d98894d92e588e4515a88808739882667e087c18e4c8747eb29873933de87347efa86779ac4861a2e3385a5e4408576082b8565ffb3852ad615850c6a02849fcae68485ea8584010ee5832c62c283103f51827234ec820b8d1c81f2b1c981e7a01c8189703e81211174810a417480ec49fe804b91e18022e34c7ffb7a6a7eb261b67e8a61e77d99e83e7d7283977caf47d27c9689437c6b2e3f7bd7b9407b83a0bc
  | 6, 6 => 0xa6861c05a65093bca5f301e0a5b8aaa0a4f182c7a4ba8321a478d7a7a457bd4ea45465d1a3fa7001a3d39df6a3b7c450a34e82c5a328caaba310743da2e154c4a281e4d9a2426556a1cb3847a151b6bda1230f62a10e2939a0f3667fa08dad01a030101b9fd9b23a9fd81f5d9fadb1429fa1034b9f9758f19f31338f9f16f1da9e4fcd289c2c68939c1a11ff9c0ed2619beb304c9b6bbbb29afa60b89a71512c9a64879f9a055b1c9a031c4f99d6b2cf99288eec97d65273979fee219793d45d9789c64e97392c3396caf75695fe79d095da42af94e58cfd94ac85b994a70ba9949a5b33940438cd93b6326f931294ef92c562db92a594c3922ca18392247bbe
  | 6, 7 => 0xc170715bc077c4d1bff3f436bfd9fb66bf455921bf124768bee75f3bbe3ab717bd38bd8bbd040345bcdf2d5fbcb5ee88bc6ed483bc48b084bc08d026bb587823bb0d77a6b9e8c6d6b9cf5559b9c1d1fab99b64fab9283683b8b38be4b87f1a4ab80bdf6fb76bb948b7241966b6c45872b6b341f4b693826fb5e13445b563d40fb30fc1abb2a5f237b2a39d8fb24a1bd6b21faf03b1e0da4bb007b555afac9c5eaf99bc21af9451beaef65104aecbdfe5ae9a4a38ae8ffddbaddf1fb4ad8c87eaad3b399dacd3d68dac6b7712ac6b763fac1d76caabb6a52baaebe00daadfd20daad031adaa85696daa0314a4a96bcd26a9074681a8690a55a6d17c89a6ce213e
  | 6, 8 => 0xdc89e8aadc1bb3cddb61bd81db33ed3dda442cd1da041181d9ff7c97d9e67b4fd9b3efdcd9aaaeb3d9061b34d82717bdd80765b0d7ff3d98d7e8a131d7c5c652d4ee38b4d4b49904d4931640d41d531cd3fe90cdd34d397fd26c0d17d1f9f243d1a72a1fd16631bad09629e6d070eebfd02d9d74cff72cc6cf74ec4ececc430ece46f53dce439375ce2c56a2cddf4c90cd72f929cd50cc8fcd215fc2ccd82671cbfb0c39cb48b830cae8f726cad5c7e0cac3a092caabdc7bca688883ca571deaca164876c9bb0ce7c951cb5cc82dbc80c7ce80dec77161f2c6f03930c6c929eec63c32c3c58436f4c54eecfac4725917c39c77e8c37d8d2ec2c01bfec20c70ee
  | 6, 9 => 0xf44f8061f4413342f364e225f2cf9ad0f2aeaf8cf29d44f3f292700cf2689602f1b2c03bf111e618f0752f57ef53d11bedff7a58edea1845ede835feeccdf9f2ec7fb24cec08bf67eb6430d8eb38116ceb064307eab6faecea8faec3ea442fd5ea389ac9e9f31498e9ed97c2e9aeb964e9472099e9367479e8d68457e767db3ee752ee6de701bdebe6e48492e6d97d53e6c0bcfae62624a2e61ea7a8e61721f0e5a1d66be50f80a2e488cdbfe43e868de40826a4e3e7763ee3ab61ebe2d9a7cae2079615e1da31e0e18f6d3ee1895d0de1439c05e13becc3e08d3fece03fb521dfb1e051dfa9a7cedf9ead91defd2283de105960ddb06f07dd75c4ecdd6f01df
  | 6, 10 => 0xffe97f44ff70850eff67b7e7ff5f261ffe5a47ccfe3aad65fe2244c3fdcc7355fd66229ffccf3797fc8fc10dfbe3fa4cfb4e554cfa80ce36f9ed5128f9b644cff96ea42cf94cd564f8d49cd7f7c8cbfff7a36eddf79a287af78a5a77f788cef8f6c83a12f6c5791af656c338f5a0b63ef4e75488f4d17e86
  | 7, 0 => 0x2405427423b0b507231160dd2203a5812002d0d71f6d5a661f4563121ef355aa1e2d15ec1dff6e551ddcb1aa1d55fec71d2143531d05ad701cd557ac1b60776d1b57338b1aa762e81a5c9e461a091dcb19729319187f1159187a62a6184f59e8181b6ec8173fcca616dd8a6815f03c1c142eee8914011e4513115dd912e9494d1264584a11d16f4e1124303d10f28e3f10ee966510cc6ea01082e40b0fcc143d0f7290de0f3e2b760f250b2c0ee5c09a0da2053a0cfdf2310cea84240aacd9b60a3edfed09bd31cf0920aba9090b2c3008fc760508eb11d107b893450782649906f987aa04fa6d9d03fe10b503dbce89033f17c803244ef201b9ad3b0015beec
  | 7, 1 => 0x4b3060ba4afc9a304ac22d124a04c698491a09584910e1cf4888c8ab486b9cc54819470e47d9b37e477895b546e81487463466834627e0b845e611ff45bd00e644cb16de447f5f9c4421a80f441ec4fd43ce55d042f9159c42a2c54f425f538b417b9a4a4168db1b40a1669c3faaa6243efb16aa3e52a27f3e3da57a3c7bdb083b47e433397815b63946f04e3845972a37ec5dff37b034c9338b1457333fecef32e942c4323bd5343166d2b230578b7f305600003039d3cb303247ff2f956b1a2d80e5cb2d4ca52a2ca23b6b2c32132d2bd487d02b6a75fb2ae5be302ad714aa2a0d875729df172029d657be2942605f28afa33d282ec36b25e5b38a254ce354
  | 7, 2 => 0x6da404a86da3a4906d43b0696d3049b76bad72ff6b9f4e406afca83a6af00c856a95148a69cc03c768e2fc25684b836e6821124f67b9639767ac52be672552056717810566e1ba54655c4e5a6535e87863c8b04862b0852e62adb27b61be3cbf5f64ffba5e46b5315d0cf6ba5ccbe32c5cc125815b6d297d5aad009a5a7bc2d35a635ba358ec8b5b58dbfe4c58c7185157617b265737fc8656cabf7a569c48aa565e118d5645a48955819afd556404cb54c85e985473c044540efd8e53b9ba09532be53952c5b1a65277ab6152084b2c51f6b335517013645169d97f50e906c750c083ea4ffb3acc4e57dd804d3699634d24b39b4ca85c534b9758b14b59e911
  | 7, 3 => 0x85c19340856958398568cd8f855e7e3f85220220849fcae68431031884010ee583ff89a683acab7983ac50548353cd2783103f5182f327a382771924816cf5d780453d217fa7a22f7f94f6567e62c7897dc78b817d2f70e57ce9659c7bfa21457b9846877b4abeaa796d3e7d792f2dd078d0df7878a72794785ddb12784cc11377b386e2768b9554765f42f5760b20f275c406ed7598978e751d3d0d74adaa8d7452eaad73e5a4f87371dd96731704647308541b726581d471d44cb471c312f171894c307162bd457155f40570f1209070e680b970cd5ae470827fab7052406f7008745e6f45d2e66f3666af6f29ed786ea0b9a16e6a04f06e550da16db1357f
  | 7, 4 => 0xa3625f11a33be304a33adb2da22bb6c1a1a05936a0ba2447a02eafbda02ba4469f67cab99ef708d59e45e69f9db847829d5d590e9c7f14889c0841379b53791e9b3756999ae110bf9a3c86029a11d39a9863be1197c75886974a88e29729b94e96caf756965c9589957001b394a11c329412f02093d933dd939a00f893995f3b934ff48a93157a5292db4d9f924e0332921287d091f0218d91b8a0d1917d6985917c4a27914d955990f1fd329075a0a28ec5f6a58e5910f58d81a98f8d7285868cd439248c030e3a8b6af39e8b537b518abb64248a7a9db88a0f033c89eb5c5089af8da28988b3b0887bae8288765b898856635b8813295a87347efa862d58db
  | 7, 5 => 0xc08ebf54c0151c31c005c2cebf312c8cbee75f3bbeab9042be433933bde508e2bd9624e0bbf993cabb34a92dba62196fb9ee427cb9238bb6b8eb03c4b8bcea51b7ca2e1eb75e26bbb75792efb721a5bfb63fb49fb5e1844eb4a4ea48b4a387b6b375ce1db34d471eb33a1efbb3312499b2a207ceb29c2d66b2896d43b2614162b256d604b229cf41b1200722b103a1b5b062522cb03d0705b02b8ef5b0280d4aafac9c5eaf5aa227af52b15caf4456e2af0603d3adaaf930ad2e76ffac2a5629abf2775dabefb094ab49c28aab20a736aafa4929aa5dbccea9af98eba9a3ddcaa8a42b20a8442ce6a7b2971ba76b4f4da74f2cc8a6496b33a638ed6ca54714f0
  | 7, 6 => 0xe1e78a3de17a0541e13a07ffe0f63f13e0063acedffb111edf9ead91df96d62fde91cd35de85dba8de3eef08dd4608afdcc7a109dc84f558dc1bb3cddbff3966db3dab48da98694fda7c49b4da792423da2b4f54d8ada960d86e3453d72afa8cd6e1b064d6d8e7e8d6ccca3bd64c4e03d4b86154d3c791c0d341ad42d3074ae0d2d954e0d2a3e3d7d278c520d20b4d0fd1f5bff4d1d8b301d1cab815d130e37ad06d1f29cfcdebb6cfc3fc1eced1b316cd743cb1cb4902bbc9e6803fc9d91604c951cb5cc89243e8c85246a6c76ed2b9c6f86d0ac6af14d6c6a40ad0c68c0da8c599a974c3e2044dc3b7189cc3638169c360a1a5c28b9f23c1438dfbc0c4effc
  | 7, 7 => 0xffa45b0bfe49babdfc87caf0fc0a051bfbfcccbffba06cc8fb2abd33fac0f34cfabde7d5fa0187f4f95b18eaf8f00d13f833c14bf82e5cddf8128a29f72f125df7086efef707e81ff2e30930f2b5f7def2689602f21c2967f1fe0360f14f1966f1419069f0da41d1f038ea50eff14a6eef91897aef8df65bef889699ee7e9e40ee5fdd46ee2ba5f2ee05fc0deda01207ed2a5a4aed0e1542ec7a71c1ec1a7a9bea50b532ea18a4d3e9ed1c0de93d8c93e8d4e65de866ed29e77177a8e5fd372de5efa957e542f83be538a81ae4b2c0f1e450b1aae3ad0315e22ed3e8e1e99779
  | 8, 0 => 0x499102a148a30f48465969df44aae86243cfd02241e4c453409f8ab43d99f5103d41059b3d01dde33cc117773ca8ff913c0c48d03bcc4b8e3ac228413a9cdd1a3a2919be399a6f8b3913ae5c387f886f34bd92e331bd3e1b31b30d7c315f0dca30a941482eaeae152cc710002c9d909e29a772d928a5bcb426f8d6fa26dddbc726c74c062698e2d325db464a2547379b23ea46f422ccb6442085ba6f1eb180c41da0f8bb1d1de2b21c3bd1d81c1a73291c02e4e51ae5543519c3701b180f157b16b4e01514c25be711b6e00f108d2ef00ecd7e060e9187990db3a33c0a9f6c0309d69a7107f0d024058c8cb80451cc9a0306fda9026f3bc201c0cf2f003d46f1
  | 8, 1 => 0xc3753fb4c1ad5ec7be769f18bc79815cb96af156b7f96484b4f59f32b25ec8e9b1838f47af8e44b8ad7136f2a66347aca5cfa42ba3ac4ce7a38fee89a0c6aa129e60f45a9d717a869c6b500d9b840652979476b89794217295da27c295546bd09492ddb2938081be9021fca58d8425078bf916418b607f798969c35586bb2776849e35258077f7197d3736b77a98c065795af538773a3b4c73e927a17278be206f36b6b86e04382c6d7b8cdc6d6ed5cb6bb673cc6a75398c68a7e3c6684ad96a65962e4f63b2ef38618ad0a160c081b760a45f325d6720f55cb7917b5a0f56b158bcfd2355da718055a8d8d053ebb6ee5391b86c511c8af04df64e9c4cae6cf6
  | 8, 2 => 0xff7d1322ff123350fdf4a2a0fd76da79fc4e4806fab21684f8037aa5f28c5bebf1dccc71f1419069ece046c1ec4ae460e9877a69e4bfa865e46085a1e183f5d5d62a8a16d5f72ec6d4b5a9d7d304bc80d2df04a2d2c7c583d045e814cc669043cb78c448ca5896e9c9d81675c63fb68ec638f60bc634e73dc5825014
  | 9, 0 => 0xf61649e1ee12c54deab44034e5f2c308df3078b4dc21e8aed43a869fc708d5a6c02871debc1d1430b749d50ab40748eeb158ad0fb03b1c5fa423463077cbd1825d017f5146d957713ef2c9300efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111111111111ff11ff11ff11ff11eeeeeeee00000000eeee0000eeee0000ffff0000ffff0000ff00ff00ff00ff00eeeeeeee11111111c0c0c0c0c0c0c0c0
  | 0, 1 => 0xffc00000ffc0ffffffff00000000ee00ee00ee00ee00ffffffff11111111ffff1111ffff1111d1d1d1d1d1d1d1d1ffffff0000000000ffc0ffc0ffc0ffc0
  | 0, 2 => 0xffff0000ffff003f003f003f003fee11ee11ee11ee11ffff003fffff003feec0eec0eec0eec000ee00ee00ee00eeffc0ffc000000000eeeeeeeeeeeeeeee
  | 0, 3 => 0xff00ff00ff11ff110000eeee0000eeee00000000ffffffff0000ffff0000eeee0000000011111111ff00ee00ff00ee00ffffffff11001100ffff0000eeee0000
  | 0, 4 => 0xfff0fff000000000aaaaaaaaaaaaaaaa3333333333333333ffffffff003f003fc0c0c0c0d1d1d1d100ff00ff00ff00ffffffeeee00000000ffffffff00001111
  | 0, 5 => 0xff00ff0000000000ffeeffee00000000ff11ff11ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccffffee00ffffee00eeeeee00eeeeee00ffff000fffff000f
  | 0, 6 => 0xffeeffeeffeeffeeeec00000eec0000011ff11ff11ff11ff00000000ffc0ffc0002e002e002e002effc00000ffc0000000000000eeeeeeeeffffffffff00ff00
  | 0, 7 => 0xd1c0d1c0d1c0d1c0ffee0000ffee00001100110011001100ffffff00ffffff00ff00ff00ee00ee00ffc0eec0ffc0eec0113f113f113f113fffffffffeeeeeeee
  | 0, 8 => 0xc0d1c0d1c0d1c0d100ff11ff00ff11ff00ff00ee00ff00eeffff1111ffff0000ffc0ffc0c0c0c0c000ff00ff00ee00ee1111111100000000ffff1100ffff1100
  | 0, 9 => 0xff00ff11ff00ff1111111111ffffffff00000000ffeeffeeffffffc0ffffffc000000000ffffeeeeeee0eee0eee0eee0ffffffc000000000ffffffff00110011
  | 0, 10 => 0xffffffff000000ffffff0000ffff1111ffff0000ffc00000d1d1d1d1c0c0c0c00011001100110011f1c0f1c0f1c0f1c00000fff00000fff0ff00ff00ff00ee00
  | 0, 11 => 0xffffff00ffd1ffd1ffd1ffd10000ffee0000ffeeffff0033ffff0033ffffff00ffff0000ffccffcc000000000000ffcc0000ffccc0c0d1d1c0c0d1d1
  | 0, 12 => 0xfffcfffc0f0f0f0f0f0f0f0ffff0fff0fff0fff0f1f1f1f1f1f1f1f1fff00000fff00000000f000f000f000f000000ff000000ffffff0011ffff0011
  | 0, 13 => 0xfef0fef0fef0fef0fef00000fef0000000000000fff0fff0ffff0003ffff0003ffffffff000f000fffff0000fff00000ffcc0000ffcc0000f0f3f0f3f0f3f0f3
  | 0, 14 => 0xffffffeeffffffee00000000ffffffcceee00000eee00000ffccffccffccffccffffffff00330033010f010f010f010ffff0fff0ccc0ccc000000000fffffff0
  | 0, 15 => 0xf0f0f1f1f0f0f1f1ffccffcccccccccceee0eee0000000000033003300330033fffffff000000000ffffffffffffeeee00000000ffccffcceeeeeeeeeeee0000
  | 1, 0 => 0xffff0000fff0ffffffcc000000000000000f0000000fffffffffffc0ffc0f0f0f0f0f1f1f1f1cccfcccfcccfcccfffeeffeeeeeeeeeefffcfffc00000000
  | 1, 1 => 0xe000e000e000effffffffffffff00fff0fff0f0f0f0f0ffff0000ffff0033fff0eee0fff0eee0ffffeeeeffff0000ffffffffffeeffeeffff0000ffcc0000
  | 1, 2 => 0xffcceeccffcceeccffff0000ffff000ffff0fff0eee0eee0fff0ccc0fff0ccc0fff1fff1fff1fff1ffffeeeeffffeeeeffffffffffff0000ffffffff00000033
  | 1, 3 => 0xfffefffe00000000fffe0000fffe00000000fffc0000fffcffffffff0000000ff0f1f0f1f0f1f0f1ffffffccffffffccf0f0f0f0f3f3f3f3fffc0000fffc0000
  | 1, 4 => 0xddccddccddccddcc111f111f111f111ffffefffefffefffe0000ffff0000ffcc0000111100001111f0f0f0f3f0f0f0f3fff0fef0fff0fef0ddddddddcccccccc
  | 1, 5 => 0xfffff0f0f0f0f0f3f0f3f1f1f1f1f0f0f0f0fff0fff0fff0ccc0ffffffff00030003f1f0f1f0f1f0f1f0ff00f000ff00f000fffffff0fffffff0
  | 1, 6 => 0xff00cc00ff00ccfffcfffcfffcfffc00ff00f000ff00f0ffffffffffffcccc00000f0f00000f0f000f000f0f0f0f0ff0f0f0f0f0f0f3f3f0f0f3f3f0f0f3f3
  | 1, 7 => 0xfffffffffffffff0000000000f0f0f0fffffffffccccccccfffffffffff0fff0ffffffffffccffcc0000333300003333ffffccccffffcccc0000000033333333
  | 1, 8 => 0xfffffffcfffffffcfffffffff0f0f0f00000000000330033fffffffffffff0f000000000000f000f0000000000003333fffff0f0fffff0f000f000f000f000f0
  | 1, 9 => 0xfffffffffffcfffc00000000ffffcccc0000000000000f0fffffffffffffffccfffffff0fffff0f000000000fffff0f0ffffffccffffcccc0000003300000033
  | 1, 10 => 0x3000300030003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x903101640c030d0a40e03150041411021040e03061340504001241102100f40c0b020a40e040d0a40c0b060040205040a4090308074060504004030201004
  | 5, 0, 0 => 0x80210171d50e1000221e50e02100a17521030200075200302100050e030207165020400071d50e031f100050210001e1d50e0210001c5030205001b5031a1005005190302000750c030d000750e1802000750e061000175
  | 5, 0, 1 => 0xe032c152b50e2a03101350e030810295282702262550e0b00072250e03130d075081102101750e08102217524030210165190302100050e0302102350b0200071d50c03100d0050e0400072250e0210041650c030205005
  | 5, 0, 2 => 0x30600071d52e021004005083202101d5030200073150e080204075100d00171d50e0802100f50b0210001d530032f000750e0802101e510050022175000903081040e140210165032e02000750e1004130d50e032d00075
  | 5, 0, 3 => 0xe1013360d50205040007509032b26165021005001e5081132021050e1000351750e0b08020750e0832102250e082f101750e1000121750e0b10002250210040031503080210345302f1004005090302000750e030210335
  | 5, 0, 4 => 0xe0302103950e0b0802105062c05042b52403080210503020500075380205001750c020400075030610001d50e040d000750b0205000750e100d001e503020a071d503021000315080210051750e370d0017503022c012b5
  | 5, 0, 5 => 0xe0802103650e3b10040050e1408021053c0308101d50c0302000750e030d000750c0b02000750e0308060750e031a000750e0b0d000750e08322f1050e033b00075282702102b50e08100d1750e030a072250e033a02105
  | 5, 0, 6 => 0xe4002000750c0b02100050e0308061050e03023f0750e0b100d0050e03100a2250c0b062c2b53c030811105030605000750e373e0d0050c021004005083202100550e0306003d510050d001750b0210050050302100a1d5
  | 5, 0, 7 => 0xe0210041350e4402000750e034302075381802050050e0310004250e000722175030610050050e0210161750e0302130750302050a0753c090308105020007171d50c0302004150c0306000750c0302100050e0832100d5
  | 5, 0, 8 => 0xe10130d175480302100050e0302104753c0308100550e0200071e50e0310004652c05042b1250c0306100050e0310004550e4302100450c03020a0750e030d0a07511022b260f50e400210005031000121d50e0302103f5
  | 5, 0, 9 => 0x20500071750e0210001e5030210004d54c031102105021000173150c0302100a5030210004b50e03100d0a5302f10001750e0210133652e0210001750e3202101650e0802071750e03064a2b549030802105030210050a5
  | 5, 0, 10 => 0x180210001d52702262551503100500125021004004e52e3e02100051411022b2650e0350100050e3e10002250e0832020750c0200071750e034f100050e0d00071750e0b02000750302004e0750e0308101253e0210001d5
  | 5, 0, 11 => 0xe5602100050e0306000750e3e08021050c021000175030007221d50e550802105030210161d50e0b06000750e0b02100050e1810002250e0302540750e3b10001750e3c03101650e030d005350e0302520750e060400075
  | 5, 0, 12 => 0x30802071d55a022c105950e0b06100050e1808021050e0b020a0750e3c03080750e0302105853e02100500557030210005210310002250e0302521050e061004005031102101650e02040a075100400221d50e034a2b125
  | 5, 0, 13 => 0xe0810042250e183b100050e43021017521030802105030811020755c5a022c1050e032f101650e030807225180210050050e5b0308105080210041d52702102b5150e0210131750e0210040a50e3e100d0050e030610005
  | 5, 0, 14 => 0xe035e020750e03100d16521031a100050e0210005d510040d001d50e320210135100504002252827022b265030d00071d503050007225030210051650e03060a0750e18100d00508110210045031000223150e0b02100a5
  | 5, 0, 15 => 0x30802050750e100400355031a10001d50e0306100a50e082f1004537020504005030802103150e1004001250e6002100050e03060d005030210005f50e0300350752103100d0050c0300072250e03082f0750e030007125
  | 5, 1, 0 => 0xe3e020007503100d003150e0810040d50e2a03081050e060007175380205040050c0308020750e03080d0750e0310003550c0310002250e035e060750e0310001250e035e021050210004e175080210050450e37040d005
  | 5, 1, 1 => 0xc0308021050e020a07175100022171d51005040d0050e035e061050e3c03431050e03081a1050e03100d3950e0308106150e033a1a1050e3c031013503050d00075
  | 6, 0, 0 => 0xe6902682b2660e0302100a0760e2a0302100060365022b26676032c0d2b071d60e2802102b62603022b26665f6032c052b072260e03020d00076000e3e02100050e6510042b2260e022c2b265960e182c100d2b6030264052b076032c102b223160e63022625626
  | 6, 0, 1 => 0x21031a2c102b60e022c102b5d62c10040d2b1d60e5c022c2b2660c0302642b0760e022b26625162c1005042b2260e03640d2b0760e69022b266260e0210040d006380e1802100060e6a022b266260e28022c2b266000310050d0050e0b030210006022c2b26511d6
  | 6, 0, 2 => 0xe60022c102b6000e1802100050e6c65022b266030210052b6260e03062c0d2b60e0302100061603022c102b5f603370210001d60e032c2b350760e2c2b262251621032c100d2b60c032c2b072260e032c2b0712603022b00265f62c262522171d66b03022b26626
  | 6, 0, 3 => 0xe033710002260e026f102b1760e0302102b726030210001d3160e71022b2617600030200071d50e2c10042b356031a2c102b1d603022c2b267060e026f6e102b628022b26621d637022c05042b6036502102b6d60e2c10042b1260e03021a1000603026410052b6
  | 6, 0, 4 => 0x22c102b4e1760e02104a752b6000e0300072250c030264102b60e372c040d2b6000e0302101650e0364100d2b6036502052b07600021004001d50e282b26226260e03100d2b62603372e02100060e65637402106730365022b266735c022c2b266036502102b316
  | 6, 0, 5 => 0xe6302102b62665022625171d66b28022c2b2660374022c071d6000e1004002250e062c2b0717638022c05042b60e286502102b665021005042b60e032c102b3560c032c102b2260e1874022c10603022c2b267660e032c102b12638030210001d60021030210005
  | 6, 0, 6 => 0xe030210780060e03742c072260e03370802106000e0310130d50e03082b2661674022c10041d66b0365022b2660e770302100062b266622171d60e3e022c2b076032c100d2b3160e037402640760e02100007176380e0310002260c0365022b0760e03650d2b076
  | 6, 0, 7 => 0xe03021000536280327022b2660e742c10042260e021000221760e02682b26176000e0308020752865022b261d62b002622171d60e6563022b07669022c2b267960e3c03432b2660e03100022126210374022c1060e65262522176032c050d2b0760e6510040d2b6
  | 6, 0, 8 => 0xe18022c2b0760030032f1000503370210050060e037402681060e062c102b1760e030210290067b036502262560e03651a102b62827022c2b2667a0e0302100060e022b2662176300e02100017663022b26621d62c102b22171d600032e02100052c1005040d2b6
  | 6, 0, 9 => 0xe03027f102b60e632b2622626380e0308021061903022c2b0760e037402641060e7e022c101760302104a2b1d60e03740210626036502107d2b60c036502102b60e28652b26226000302100031503022c107c1d60e030268107c6000e0802100450c032c0d2b076
  | 6, 0, 10 => 0x2003022c102b60e030283102b60e03104a2b226022c042b071d60e0337100d0060e030210826260e031f2c102b6022c102b1e1d60e022c102b1c60e03810210006022c2b26176d603022c052b1b60380022b266260003020500075031a2c10052b60009030210005
  | 6, 0, 11 => 0xc03022c052b60e2c102b221e6000c0302000750327022b268560e022f10001760374022c10316000e030d000753803021005006840e0308021060027022b265150e0264042b0766b63022c2b26608022b26171d62103022c2b0760e036574020760002100504005
  | 6, 0, 12 => 0x811022b261761903022c102b6000e10040d0050e082b26221766502102b171d6380e033b100060e74022c105962403022b261660e0337024a2b60374022c050760e657402100460b022c2b071d60c032c100d2b6860374022c1060e2c042b072266527630226256
  | 6, 0, 13 => 0xe5c74022c1060e03742c0d076000e033b100056527022b265160e65102b221768a030210050060e0b2c2b072266b022b266217674022c1005046890e0302100067469022c101d60e03022b07626380e03100d0060e8874022c1060e0b02642b0760e65022b26876
  | 6, 0, 14 => 0xc030210005022c2b26177960e08022b260f66b030226256260e036502107c6032e022c2b0760e74692c102260e026410042b6000903082b2650e5c022c107c60e0210042b6260e032d2c2b076000e031a100050e14022b261660c0374022c0760e038b02102b6
  | 6, 0, 15 => 0x3062c2b071d603022c10057c62e022c10042b60374022c107960e0306020007603022c2b073166563022b266d60e036502108262c100d2b171d60b022c102b1d67b036502102b630032f2c2b0760e742c10040d62c10052b221760832022b261d60e02100d00176
  | 6, 1, 0 => 0xe0306642b0760e2c102b121760e0b2c102b226022c10042b316081132022b2660e08322b26226302f2c10042b60e082f2b2617627022b26621760903022c2b076030210054a2b60e6502042b0763c030210001d60e0b0264102b60308022b263460e6502102b1e6
  | 6, 1, 1 => 0xe4c03080210600021000171d50e030200071d60e031000072260302104a7d2b60e0b65022b0760e032c100d7c60e8c022c2b2660e3c0310002260327022625626022c05042b0760c0374022c106022c10052b1e60e2c102b351760e03741a2c10603021000071d6
  | 6, 1, 2 => 0xe036f0d2b076240308022b26603062c102b1d60e2c040d2b0760e6a6502262560b022c052b0767303022c2b2660e2c100d2b1e60e657469021060e0306021000603022c102b31665276302102b60e038d022b0766b65022b261760e372c0d2b1760302682b261d6
  | 6, 1, 3 => 0x9003022c2b2660e0302102b8f60e033702000763c090302100066b036502262560e6302104a2b60e8d0210042b6000e10002217503022c052b07638022c052b176650210052b176000e0302101350e650226255160c022c042b0768e0e0302100060e021004001d6
  | 6, 1, 4 => 0xe0b6502102b60e370210040063c03082b261d60c0b022c2b0760e031a2c2b07674022c10171d60e0b2c0d2b0760e033b2c2b07692210302100060e6f10040d2b691030210001d60e08322f2b2667469022c10056000e0343021050e030200073d60e030664102b6
  | 6, 1, 5 => 0xe74692c100d6000e0210001e50e02262562176910e0310002260e030802100760e3b2c10042b60e0365062b0760e022c2b265166b0302102b6260c03022c2b0760e3c032f100060e032c0d2b07603022b26626d60e3c0308021060e65100d2b1760e1408022b266
  | 6, 1, 6 => 0xe9665022b2660e373e2c0d2b60e039502102b6032794022b266380e0302000760c022c10042b63c0308112b2660e03062c2b3d62c10050d2b1760b022c10052b6022c2b26591d60e742c102217692030210001d6000e0204000750e0393022b0766b03022c2b266
  | 6, 1, 7 => 0xe5c02682b2660e28022b26626302f2c26251760302100500076380e0210040067369022c2b266000e0b02000750e2c2b26225960e9203100022628022c2b261d60e030210003d60e037402104a6000e0802101753c0302100500603062c052b07603745a022c076
  | 6, 1, 8 => 0xc03022c2b4160c03062c2b0760c03022c102b63c0903082b2660e74022c04076032702102b6260e74022c101e60e030210003160e98022b266260e40022c2b0760c0b022c102b60e7163022b2660e0b2c100d2b6745a022c100460e03971a2c1065c022c2b261d6
  | 6, 1, 9 => 0xe6a6502102b60e02642b071760e030802101660e022b26161760c030210000766b032b26226260e03100d000760e0393062b0760e02992b26176910e0308021060e039302102b600021005001750e030205000760e036506102b60e3c03100d006022c2b07171d6
  | 6, 1, 10 => 0x65630226251d66b036502102b600030210004e59c0365022b266035a022c107c60e657402101760e03029b102b69a035a022c1063818022c052b60e032c102b426036527022b0760e6502102b5160e021005040060e2c2b072217603062c10052b60e0b74022c076
  | 6, 1, 11 => 0x32c102b121d665270210042b60e03024a2b07691030210050060e8d022625176000e0832021050e030210001260e03022c077c60e920308021060c0e030200076039f6502102b6000e100d00175000e0b02100050e9e6502102b60e65022b269d60e44022c2b076
  | 6, 1, 12 => 0xe039306102b60e022c2b268760e030210001b60e0210044a2b60e022c2b071e60e03022ca00760e032c102b4660e8a0302100060e022c10047c60e656326252260c03062c102b60e65022b265960e032c102b45674022c1005176000e0306000750e40022c102b6
  | 6, 1, 13 => 0xe5c65022b2660e32022b2616627022c2b265160e742c100d1760e03a11a102b60e0b74022c10692030210050060e2865022b266910e03100d0066b28022b266260e0264102b176302f2b2666176490308022b26665022b26511d64803022c102b60e02102b62176
  | 6, 1, 14 => 0x3022c102b4b60e9203100d006745a69022c106302f2c102b176000e0306100056b03652b262264c0311022b2660e65022b07176000e03020a07500031000221d50e92031a100060c0e030210006302f2b00261760e652b26225162e022c102b1760e0374062c076
  | 6, 1, 15 => 0x730374022c1060e03026f2b0762827022b26626022c052b071760e2a03100d0060e022c2b26a460e022c102b1e60e03021000a3603022c102b4d60e7469022c0760365022b2670673022c2b26176022b2662171d60e0302a22b26663022c2b266d6022c102b17316
  | 6, 2, 0 => 0xe034f2c102b60e2c0d2b071760e0b022c2b0760e0374062c10603022c2b4e0760e0365102b1260e026f10042b6000e3c03081050e03022ca70760e0302102ba660e03a5024a2b60e2b2622621767303022c107c603022625621d63e022c102b1d65703022c26256
  | 6, 2, 1 => 0x22c10042b4e62e3e022c102b60e3c0302000766b022c2b261760e6f6e100d2b66b2865022b2667b03022b266260e8d02102b17600030802101d50e03502c102b6a803270226256000e0302100a50e3e2c102b2260c022c2b07176656302102b1d60e021000171d6
  | 6, 2, 2 => 0x30811021050e3c032b261660e032c0d2b5360e37021000176000e0308102250e062c042b0760e6563102b2260e69022c107c618022c102b1d665270226251760e6f100d2b1760e03a92b266266b63022b266260e03100d2b726002827022b265032c10052b126
  | 6, 2, 3 => 0xe0b062c2b0760e0b022c102b60e030200072260e5b030210006000e0200071750302642b071d60e5508022b26603022b26161d60e3c0365741060e182c102b2260e03022c10a760e3b2c102b176035a02682b2660e02100400076ab0365022b2660e0302aa2b076
  | 6, 2, 4 => 0xe03642b072260e021004002260003100d001d50e56022c102b60394022b261d60e0b0210000762763022b266260e03992b2622600031005002250e280226256260e03062c2b0765703022b26666300e030200076286527022b2660c022c102b176032c2b07221d6
  | 6, 2, 5 => 0xe03ac022b26621032c102b2265703022b0026665022b26176d6032702104a2b6910e0302000760e96022c2b2660e062c10042b6745a022c101760e03020007416300e0210040060e037e022c076380e0210001762c10042b221d60e653e02102b60311022b26166
  | 6, 2, 6 => 0xe373e02100060e650210752b60302102b621d6000e0310003553e022c10052b60e7e022c100460e0302aa102b60e03021000af603022c26255f65703022c102b60e0302ae2b266000e03082f1050e03942b26226000e0310001250e74022c071760e0302ad2b076
  | 6, 2, 7 => 0xe030802101360003080210055000e03370d005a8032702102b665630210052b60e021005001760e186502102b60e03062c102b60302b02b261d60e03022f000760e920302000760e0b062c102b65a022c2b265966b6563022b26603650226256d6030264102b1d6
  | 6, 2, 8 => 0x18022c10052b60e03b02b262260038030205005652702102b1760e43022b261760e03742c101265c5a022c2b2660e032f2b261660e022f10040060e030610000760e0b0302000760e5b03082b2660365022b071d60e0302b12b2660e3e2c100d2b60e0364102b226
  | 6, 2, 9 => 0x21036502102b60e183b2c102b60e02104a2b1760327022b26b360e03652b072260e03a102102b6000e0308100d50e022c107c1760e28650226256650210042b1d60e6563100d2b69c03022c2b2660e022b26b2176730302682b266
  | 7, 0, 0 => 0xe28022c2b266000e03082b2622600036502102b1d60e5b03022b266670365022c2b266d70069022c2b261d60e69022c2b267c7910e0374022c1070e3c03022c2b077b403022c2b261d7000e022c2b26596000e03022f10006000e920302100060e022c102b171d7000308022b261d60e022b0026171d7
  | 7, 0, 1 => 0xb9036527022b2670e920374022c107000e0365102b2260e5b03022b00267000e692c2b262260e022c10042b0770e022c2b2617b870e032c2b2622b770e3c0365742b2670eb66563022b2670e032c2b2622b57006b03022b26626000e5c022c2b266b40e032c2b262270e37022c102b17700030811022b266
  | 7, 0, 2 => 0xe63022c2b266270e022c10042b22700032c100d2b1d60e0b022c102b077bb0e022c2b2617700032c10052b2260e2865022c2b267000e0302100d0060e03022b2666af70003022c2b26796300e03022c2b0770e280365022b2670e03022c2b072270e5b03022c102b7000e022c2b071760e0365022b26ba7
  | 7, 0, 3 => 0xe032c102b3560e03022c26256170e03022c102baf7000e032c102b1260e03022b0026af7000e03082f2b266000327022b26626910e03022c2b077bb0e0374022c107000e656302262560e03022c2b07417300e022c10042b76b0365022b26627bc0e03022b26627380e022c102b177745a022c2b26177
  | 7, 0, 4 => 0x36527022b266270e032c2b2622be7006b0365022b266000e03372c0d2b60e3c03022b266270e022c10052b1770000030210001d50e0365022b26857000e65022b265160e03022f2c2b077000e6569022b2660e9203022c2b077000e6a65022b266bd022c2b26171d7b40e0365022b2670e373e022c102b7
  | 7, 0, 5 => 0xe0365100d2b6000374022c101d6a87b0365022b2670e0374022c107c7000e022b26621760e9a0374022c1070e022c2b267c177bf0e03022c2b26700000e031000225003803022c052b60003650210052b60e022f2c10042b70e03062c102b0770e03b6022b26627bd0e2c2b26221770e0b03022c2b077
  | 7, 0, 6 => 0xe022c10040d2b70ea8032c2b2622700302f2c2b26176380e18022c102b7910e03022b2662765022c2b26171d700032c10050d2b60e0b03022c102b7000e03742c102260e2a03022c102b70e03022b26666170ea803022b26627000e030226256260e03022c0d2b077000e3e022c102b6a803022c2b261d7
  | 7, 0, 7 => 0x30032f2c262560e652c2b26221770337022c102b1d7c403022c2b261d7bd0e65022b261770e03022c2b26c370e03022b0026617300e022c26251770e03022c2b26c270ec103022b2662700000e030802105000e2b2622c01760e0365022b26be70e65022b2662177000e656302102b60e022c262522177
  | 7, 0, 8 => 0x30210050050e03372c102b2270ec70365022b267c40e032c2b2622703022c102b1d317a80903022c2b2670e656374022b2670003022c2b071d6000903022c26256b9032c2b26221d70e03021a2c102b70e0365022625627000e18022c102b6c60e6563022b2670e03022c102b6170e03022c2b26c57
  | 7, 0, 9 => 0xe03657402106000e032c2b07226002763022c2b2660e03022c2b26c8700022c10042b1d6000e8d022b261760eb9037e022c267bc0e63022c2b2670e032c2b2622b8703372e022c102b7000e0302642b076000e03022b26166006563022b261d6bc0e6a65022b26730c1032f2c2b267000e0302992b266
  | 7, 0, 10 => 0x652763022c2b267000e0302102b626300e022b26661770e7703022c102b70e022c102b07177380e032c102b2270e022b266622177000374022c10056000e2c10042b226000e038d022625600000e03100d005000e65632b26226000e0394022b2660e022f2c26251773803022c102b1d7002103022c102b6
  | 7, 0, 11 => 0xc60e03022b266270e022c102b22177300e022b0026177000e0302b02b2660e03653702102b7000e03742c100d60e036594022b267c40e0365022b2670e022b0026221770e032c102b22127b90365022b261d7000e030264102b60030032f2b266660e03022c10782b76b0e03022b266270ec1038d022b267
  | 7, 0, 12 => 0xe03022c10292b703022c2b267c1d70e0302682b267c77a0e03022c102b70eb903652b262279a03022c2b261d70e2803022c2b267300e022c102b1770030032f2b002660e0365022b26b8700032e022c102b60e037402682b2670e03022c102b537005a69022c2b2660ec903022c2b267000903022b26666
  | 7, 0, 13 => 0x6b03022c2b2662703022c2b261dca73c03022c26251d7007303022c2b2660003022b26621d6000903022b002660e036502102b6270003022c102b316005703022c2b2660e5c03022c2b2670e7e022c2b261770030032f2c102b60337022c10052b70e0374022b26627000e0365022b076bb0e88022c2b267
  | 7, 0, 14 => 0xe022f2b002617700022c1005042b6840e0308022b2670e3c032c2625227000e032b262262600a80327022b2660e03372c100d2b703b66527022b267380e036502102b70e0381022c102b70e0302822b266270003022c052b0760e9a032c2b26227000903022c102b60e022f2b2666177000e650210042b6
  | 7, 0, 15 => 0x9a0903022c2b2670e03022c2b268576b0e0365022b26700c10327022b2660e74022c2b26597000e022c2b265169a8603022c2b267000c03022c2b0760365022b26621d7006527022b26176000e030210001d60e022f2c102b177000e032c0d2b0763803022c10052b700022c2625171d6bc0e65022b26177
  | 7, 1, 0 => 0x380e032c100d2b70e03652b2622627a8036527022b2673c0903022c26257000365270226256000e2c2625221767469022c2b261d7000e036f100d2b60e8874022c2b267000e2c10040d2b6bc0e03650226257380e033b2c102b78e0e03022c262570327022c2b26627006b03022c2b266000e038d02102b6
  | 7, 1, 1 => 0x3c03022b26661d7000e031a2c102b60e65022c2b265170e0365022b267c70e74692c2b26227000e28022b266260e9a0365022b2670e6a65022c2b267000e033b2c102b60ecb038d022b2670e5c022c2b267c78a03022c10052b70e5c74022c2b2679103022c26251d7890e03022c102b7000e03370210006
  | 7, 1, 2 => 0x3c03022b00261d70e0306022c2b077005a022c2b2617600000e0210040050374022c2b267970e022c100d2b1770e3c036502262570e036502822b267000c03022c102b6910e032c26252276b0365022c2b2670eb665022b261770e3c032f2c26257a87b03022c2b267c1036527022b26700000e030200075
  | 7, 1, 3 => 0xe65022625176cc0e03022c2b2670e3c032b0026227000e0374022c07603022c102b071d70e022c2b2662177000365022b266d60e2865022b2662700022b2666171d60003745a022c1063c03022c102b1d703b68065022b26700380e0302100060003022c2b265f67bc103022c2b2670e3c032b2666227
  | 7, 1, 4 => 0xe03021005006380e0374022c1079103022b26661d70ea8036502262570e657469022b26700022c102b171d60e03022c2b071d70e032c102b07227000e74022c100463c0903022b266670e4c0308022b267000e2b26662217600022b0026171d60e3c032c102b2270e030264102b0778e0e03022b26667
  | 7, 1, 5 => 0xe9865022b266000e0343022b266c6022c2b26171d70e3c032f2b26667bc0e036502102b78e0e03022c102b73c0903022b002670e022c10042b1d7000e2865022b2660063022c2b261d6000e2b002622176910e03650226257bc0e6a022c2b2670e0306022c102b78e0e03022b002670e03022c2b26cd7
  | 7, 1, 6 => 0xe3c0308022b267000e632c2b26226922103022c102b7000e03022c107c69103022c102b1d774022c2b26171d70e03022c2b073d7000e03022b26b260e0337022c2b077910e032b26662273c0903022c102b79103022b00261d70003652702102b603022c2b261dce7000e63022b26626000e2c102b22176
  | 7, 1, 7 => 0x9203022c102b1d7000e022c042b0760e8d022c2b261770e3c036502102b7000e022c102b1e603022c2b26b31d7910e032c102b2270e742c2b26221776563022c2b261d70e3c032f2c102b7910e032b0026227000e022b26c01760e37022c10042b7c60e2c2b26221770e3c032f2b00267000e0302104a2b6
  | 7, 1, 8 => 0xe0b022c2b0760e92032c102b22700032c2625221d60e03022c102b3d70e036502104a2b70e032c2b2622b370eb903022b266273c03022c10052b70e65632c2b26227000e08022b26176bd0e6563022b267cf0e0365022b267380e03022c2b0770e036502102b077002c2b2622171d60e6563022b26627
  | 7, 1, 9 => 0x30b9032f2c2b26700022c10052b17603b665022b261d7c60e65022b261770e03022c052b0770e0308022b26167000e0371022b266c1032c2b26221d70e3c032c100d2b7000e7469022c106910e0308022b267730e03022c2b2670e03022c102b317000e6502102b17603022c10052b077380e022c10042b7
  | 7, 1, 10 => 0xe022c2625171d70003022c102b4e60e03b6652b26227000e0832022b2660065022b26171d6bf0e0365022b2670e022c1005042b7910e036502102b7035a022c2b267c786b903022c2b2670e6574022b261779a035a022c2b2670c03022c102b0770e032c100d2b077000e03026f102b60ea8036502102b7
  | 7, 1, 11 => 0xe03a56502102b70e92036502102b70003650226251d6000e3c0302100060e036571022b2676b0e03022c2b267000e03062c2b0760e0365022b26b3703022c2b26621d79103022c10052b70027022c2b261760e03022c102b1270c0e03022c2b077000e2c100d2b176000e0b022c102b6bc0e022c2b26177
  | 7, 1, 12 => 0xecb03022c2b267c10365022b261d70ea803652b26227000e036526252269203022c10052b7910e032c100d2b70e022c2b2617be7a80327022c2b2670eb9038d022b26700032b2666221d60e03022c102b1b7bd0e03022b26627000e030210000760e8a03022c102b7000e652b2622176a80365022b261d7
  | 7, 1, 13 => 0xe03022b2662600300e03021000600032c102b221d60e92031a2c102b70c0e03022c102b7745a69022c2b2670e3c0374022c1070e0365022b26c370e0365022b26d07000e03021000226000e0302682b266bb0e69022c2b26700032b0026221d600000e0210001756527022c2b261770e5b03022c26257
  | 7, 1, 14 => 0xe28022c2b266270e032c2b2622ba77303022c2b267c700910e0302100060e2803022b266270e022b2666171d70e2a032c100d2b7730374022c2b267000e037e022c1060e03022c102ba370e0374022c100770e92032c100d2b7000e03062c102b60ec103652b2622703022c2b26ba1d70eb69865022b267
  | 7, 1, 15 => 0xc60e6a022c2b26700652763022b266000e3c03082b266bc0e6563022b267bd0e88022c2b267000e74022c101760e03022c2625af70003022c2b266d6
  | 8, 0, 0 => 0xe3c03022b00267000e03022f2c26257bcc60e03022c2b26800000e038d022b266000e3c03022b266670ea8c103022c2b268000e022f2c2b26177300ec103022c2b26800910e03022c262570ec103022c2b26228000e7469022c2b267000e03652c2b2622700000903022c2b26600bd0e0365022b26700300e03022c2625700000e032b2622c06
  | 8, 0, 1 => 0x910e03022b2666700300e03022b0026700000e022c102b1760e3c0374022c2b268000e03022b002622700000e022b0026176c60e3c03022c2b26800300e03022b266670ec103022f2c2b268000e03022c102b0770eb903022c2b261d8c40ec103022c2b268000e03022b266622700000e022b2666176000e3c03022c102b7c4910e03022c2b268
  | 8, 0, 2 => 0xe03022c2b26b37000e03022f2b00267000e6563022c2b26791c60e03022c2b2680000022c2b26171d600910e03022c102b7000e03022f2b26667000e74022c2b26177000e3c032c2b2622700910e03022b00267000e037e022c2b26700c60e022c2b2617700300e03022c102b7003c03022c2b261d7000e03022c102b2270e9a3c03022c2b268
  | 8, 0, 3 => 0xe3c0365022b26700910e032c2b26227000e3c032f2c2b26700c103022c2b261d700000e032c2625226c4c60e03022c2b268009103022c2b261d7003c0903022c2b267910e0374022c2b2680000036527022b26600000e2c2b2622176000e03022f2c102b7000e9203022c102b7000003022c26251d600bc0e0365022b267008e0e03022c2b267
  | 8, 0, 4 => 0xec10365022b267000003022c102b1d600910e0365022b26700000e032b2666226000003022b00261d6000ea80365022b26700000e03650226256000e03022c2b26627000003022b26661d6b40eb903022c2b26800000e65022b26176bb0e0374022c2b2680000035a022c2b266000e03022c100d2b7000e03b665022b267000ec1032c2b26227
  | 8, 0, 5 => 0xe036502102b600b40e03022c2b26700000e0308022b2660000032c2b26221d6000e038d022c2b267000e03742c2b26227b4bd0e03022c2b26800c60e032c2b26227000374022c2b261d70e0374022c2b267c8000e03022c2b26ba70e9a0374022c2b26800000e032c102b22600c603022c2b261d700000e032b00262260e0365022c2b26628
  | 8, 0, 6 => 0xe5b03022c2b2670ec103022c2b261d80eb903022f2c2b26800000e03652b26226bd0e3c03022c2b26800000327022c2b26600000e032c100d2b600bc0e03022c2b267000e03022c26251d700000365022b261d6000e036574022b267000e022c2b26171d7000003022c10052b600c60e0365022b267300eb903022c2b2680eb903022c2b26228
  | 8, 0, 7 => 0xb903022c2b261d70e9ab903022c2b268000e65022c2b26177000e03022c102b1d7000e03022b00261d7000ea803022c2b26700000e0374022c1060e3c0365022c2b268000e03022b26661d791bd0e03022c2b268000e03022c2b26af70000000e03021000500036527022c2b26700bd0e022c2b26177bc0e0365022c2b268000e03022c2b26be7
  | 8, 0, 8 => 0xbd03022c2b261d700380e03022c102b7000e03022c2b266170003745a022c2b267b4910e03022c2b26800000e022c10042b600bb0e03022c2b26700000e6563022b26600000e03022c2b076000eb9032c2b26227910e0365022c2b268000e03022c2b26b87000e0337022c102b7bbbd0e03022c2b2680ea80365022c2b26800c40e03022c2b267
  | 8, 0, 9 => 0xe0365022b26627000e03022c262522700000e022c2625176000030032f2c2b266000365022c2b261d700300e022c2b26177000e022c2b26221770ea83c03022c2b268000e3c03022c2625700000e03022b26626000e03022c2b267c7000e9a03022c2b26700bd0e032c2b26227000e03022c10052b7000eb90365022b267
  | 9, 0, 0 => 0xe03022c102b6000e03022b00266000e03022b266660e03022f2c2b2670ec103022c2b267910e03022c2b267000e03022c26256300e03022c2b2670e03022c2b26227000e022c2b261760e3c03022c2b2670e0365022c2b267bd0e03022c2b2670e03022c2b261d70eb903022c2b267000e0365022b266
  | 9, 0, 1 => 0xe032c2b262260003022c2b261d60e0374022c2b267c60e03022c2b267
  | 10, 0, 0 => 0xe03022c2b266
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc0ffc0fff000fffffff0000aaa000ffc0000ffff555c00ffc0000ffff555c00003ffc0ffc0fff000fffffff0000aaa00000340c0d038f00c00
  | 0, 1 => 0x3ffc00000aaa000fffffff0000aaa000003ffc0ffc0fff000fffffff0000aaa000ffc0000ffff555c0000340c0d038f00c00fffffc00000aaa000003ffc0fff8fffc00
  | 0, 2 => 0x3ffff0000aaa3ffffc003f00070003ff003ffc0ffc0fff000ffc003fffff555fff003ffc0fff8fffc00ffc003f003f000fff003ffc00000aaa000fffffffffffffffff
  | 0, 3 => 0x3ffc0ffc0fff000003ffff0000aaa3ff0000000ffff555fff003ffff0000aaa3ff00000000000000000003ffc0ffc0fff000fffffff0000aaa000ffc0000ffff555c00
  | 0, 4 => 0xe03fff00000aaa000f96b5b9ad65cf3be5e14a53129450c3385fffffff0007aaa3ff00340c0d038f00c00ffc003f003f000ffffffffff0000aaa000fffffff0000aaa000
  | 0, 5 => 0x3ffc00000aaa000fffffff0000aaa000003ffc0ffc0fff000e03e0f0f83cfc0f801eb5aced6baf3cc7afffffc0fffffffc00fffffc0fffffffc00ffc000fffff555c7f
  | 0, 6 => 0xfffffffffffffffff0000000fff8555c00ffc003f003f000fff0000000fff8555c00ffc003f00070003ff0000000fff8555c000000000ffff555ffffffffffffc0fff000
  | 0, 7 => 0x340c0d038f00c00ffc0000ffff555c0000000000000000000fffffc0fffffffc00003ffc0ffc0fff000003ffc0fff8fffc00ffc003f00070003fffffffffffffffffff
  | 0, 8 => 0x340c0d038f00c00ffc003f003f000fffffc003f003f000fffffc0000ffff555c00003ffc0d038faac00ffc003f003f000fff00000000000000000ffc0000ffff555c00
  | 0, 9 => 0x3ffc0ffc0fff0000000000ffff555fff0000000ffff555ffffffffc0fffffffc000000000ffff555fffe03fff0fffcffff80fffffc00000aaa000fffffff0000aaa000
  | 0, 10 => 0xfffffff0000aaa3ffffc0000ffff555c00ffc0000fff8555c0000340c0d038f00c0000000000000000000003e0c0f838fc0c00003fff00000aaa380003ffc0ffc0fff000
  | 0, 11 => 0xffff555c00003ffc0fff8fffc00003ffff0000aaa3ffffc0031ffff555f85fffffc0fffffffc001ebffce0000aaa000003ffce0000aaa07a00340c0d038f00c00
  | 0, 12 => 0xfffe555ffa1fc1f0f07c303f07fe03fff0fffcffff80e03e0f0f83cfc0f80e000000fffc555c001fc000f000300007f000003f00000003ffffc0000ffff555c00
  | 0, 13 => 0xe03fff0fffcffff80e000000fffc555c000000000fffc555f80ffc0001ffff555c05fffffff0003aaa07fffc0000fffc555c001e80000fffa555c00e17e0f1f83dfc0f85
  | 0, 14 => 0xfffffffffffffffff0000000ffff555c7ae000000fffc555c001ebffcefffafffc7afffffff0005aaa3851fc000f000300007fe03fff0d6b8fbec000000000ffff555f80
  | 0, 15 => 0xe03e0f0f83cfc0f801ebffced6bafbec7ae03fff00000aaa000e1400310005000385ffffff00000aaa000fffffffffffffffff0000000fffa555c7affffffffffffffc00
  | 1, 0 => 0x3ffff0000aaa380fffffce0000aaa000000000f000000007fffffffffff8fffc00e03e0f0f83cfc0f801ff5acfd6bbf3cc7fffffffffffffffffffebfffe0000aaa000
  | 1, 1 => 0x1fc000f000300007fffffffffffffffc00e03fff0f83cfeaf80ffc0000ffff555f85e03fff0fffcffff80ffffffffffffffc00fffffffffffffffffffc0000fffa555c00
  | 1, 2 => 0x1ebffcefffafffc7affc0000ffff555c7fe03fff0fffcffff80e035ac0fffcf7dc00e03fff0fffcffff80fffffffffffffffffffffffffffffffc00fffffff0000aaa385
  | 1, 3 => 0xfffffff0000aaa000ffc0000ffff555c00003fffe0000aaa3fafffffff0000aaa07fe03e0f0f83cfc0f80fffffcefffffffc7ae03e0f0f97dfc1f85fe80000fffe555c00
  | 1, 4 => 0x1eb5aced6baf3cc7a1fc000f000300007ffffffffffffffffff003ffff0000aaa07a00000000000000000e03e0f1f83cfc0f85e03fff0fffcffff801eb5aced6baf3cc7a
  | 1, 5 => 0x3ffe03e0f0f83dfc0f85e03e0f0f83cfc0f80e03fff0fffcfffc00fffffff0001aaa005e03e0f0f83cfc0f80003e0c0ffc0fd5000ffffff0ffffffff80
  | 1, 6 => 0xffc000e003f000c7afebfffefffefffffaffc0030003f000f80ffffffffffffffc7a0001f0f000002a07f1fc000f07c301507fe03e0f0f83cfc0f85e03e5f1f83cfc2f85
  | 1, 7 => 0xfffffffffffffff80000000007c301507ffffffffd6bafbec7affffffffffcffff80ffffffffffafffc7a000a5310000082385fff5acefffff7dc7a00000002945041385
  | 1, 8 => 0xffffffefffffffffaffffffff83cfeaf8000000000005000385fffffffffffffff800000000000300007f00000000000000385fffe0f0fffffd5f80e000030003c000f80
  | 1, 9 => 0xffffffffffefffffa0000000ffff555c7a0000000000000007fffffffffffffffc7affffff0ffffffff800000000ffff555f80fffffcefffffffc7a00000310000000385
  | 1, 10 => 0x1400010001000005
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x20c631318cf000083b5fff13ffcffff2d7df39cece730000000df39c00e730000000fff9c00ffff000000953ff00ffc0fff254df39cecffff0000834a300ecc030f00d28
  | 0, 1 => 0x63ec0000ffff7cfffffffe7300000009539c00e700fff254fffffffffff000083fffff13ffff0000836af63ffd8fff00dabfffff00e730000000df3ffecfff0ffff7c
  | 0, 2 => 0x63ff0000ffffff20c0013000f000083b5f9c13e70ffff2d7fff9c13ffff000083df39cece730ffff7c4a000ec0030000d28df3ffece730000000df39cece730ffff7c
  | 0, 3 => 0x953ff00ffcffff2d700000ec0000ffff7c000000018cfffffff00063ff0000ffff7c000000018cf0000839539c00ffc0fff254ffffffffff0000000fff9c00e730000000
  | 0, 4 => 0xff3fffce730000000d9294a8a520cf3b64a1ce71339cf0c3287fffffffe73f0000834a300ecd8fff00dab6ac00ff003f000dabfff9cece730000000fffffffe730000083
  | 0, 5 => 0x953ff00e700000000df3ffece730000000b5fff13ffc0fff254ea3e0fcf83cfc0fa85e318ecc630f3cd78fff9c00fffffff254df39c00e730fff254fff9c03ffff000003
  | 0, 6 => 0xdf3ffecfff0ffff7cdf39c00e7300000006ac63ff18ff000dab000000018c0ffff7c00000000000000000df39c00fff000000000000000000ffff7cffffffffff0fff254
  | 0, 7 => 0x4a363ecd8f0f00d28df39c00fff0000000000630018c0000000fffff00fffffff254953ff00e700fff254df39cecfff0ffff7c20c631318cf000083fffffffe730ffff7c
  | 0, 8 => 0x6af00ffc03ff00dab6ac63ff003f000dab6ac00ec003f000d28fffff13ffff000000df3ffece730f00d286ac00ff0030000d2820c63130000000000fffff00ffff000000
  | 0, 9 => 0x953ff13ffc0fff2d720c631318cfffffff000000018c0ffff7cfffffecffffffff7c000000018cfffff7cdf39cece730ffff7cfffffece730000000fffffffe73f000083
  | 0, 10 => 0xfffffffe730000dabfff9c00ffff000083fff9c00fff00000006af63ffc030f00d2820c0013000f000083ca3e3ecf8f0fc0f2800063fc0000fffffc953ff00ffc0fff254
  | 0, 11 => 0x18cffff254fffffffffffffffff00063ec0000ffff7cfff9c13ffff000083fffff00ffff000000df3ffece73000000000063ec0000ffff7c4a363ffc030f00dab
  | 0, 12 => 0x18ccfffffc15c1f0307c303f057ff3fffcfffcfffffceafe3fff8fffc0fabff39c00fffc00000000c0003000300000300000ff0000000dabfff9c13ffff000083
  | 0, 13 => 0xff3fcfcff3cfffffcff39c00ff3c000000000000018ccfffffcfff9c03ffff000003fffffffe733000003fff9c00fffc000000df39c00fff0000000eafe0fff83ffc0fab
  | 0, 14 => 0xfffffecffffffff7c000000018cfffff7cdf39c00e730000000df3ffecfff0ffff7cfffffffe73f00008300c030300c3000003ff3fffce730f3cd78000000018cffffffc
  | 0, 15 => 0xea3e3fff83cfc0fabdf3ffece730f3cd78df39cece73000000020c0013000f000083ffffffce730000000fffffffffffffff7c000000018c0ffff7cdf39cece730000000
  | 1, 0 => 0x63ff0000fffffcfffffece73000000000000030000000003ffffffffff0ffff7cea3e0fcf8fffc0fab5ef18efc633f3cd7bdf3ffece730ffff7cff3fffce730000000
  | 1, 1 => 0xffffffffffffff254ff3fffcff3cfc0fa8fff9c00ffff000083ff39cecfffcffff7cfff9cecffff000000ffffffffff0ffff7cfff9c00fff0000000
  | 1, 2 => 0xdf39cecfff0ffff7cfff9c00ffff000003ff3fffce730ffff7cff39cecfffcf3cd78ffffffffffffffffffff9cecffffffff7cfffffffffff000000fffffffe730000083
  | 1, 3 => 0xff3fffce730000000ff39c00fffc00000000063fc0000fffffcfffffffe730000003eafe0fff83ffc0fabfffffecffffffff7cea3e0fcf8fffc3fafff39c00fffc000000
  | 1, 4 => 0x5e37becdef0f3cd7820c631318cf000083ff3fffcfffcfffffc00063ff0000ffff7c00063130000000083ea3e0fff83cfc0fabff3fcfcfffcfffffc7ef7bffc630f3cd78
  | 1, 5 => 0xffffffea3e0fcf83ffc0fabeafe3fff83cfc0fa8ff3fffcfffcf3cd78fffffffe733000003ea3e3fcf8fcfc0fa8953fc00ffc0fc0200ffffffcfffffffffc
  | 1, 6 => 0x6ac00ec003f000d28ff3fffcfffcfffffc6ac00fc003f000da8ffffffffffff3cd780000303000003f05700c000300c303f057ea3e0fcf83cfc3fafea3e3fff83cfc3faf
  | 1, 7 => 0xffffffffffffffffc000000000c303f057fffffffe730f3cd78ffffffffffcfffffcffffffffff0ffff7c000631300000c3287fff9cecfffff3cd78000000018cf0c3287
  | 1, 8 => 0xffffffcfffffffffcfffffffff3cfc0fa80000000000f000083ffffffffffffc0fa800000000003000003000000000000c3287ffffcfcfffffc0fa86a000fc003c000da8
  | 1, 9 => 0xffffffffffcfffffc000000018cff3cd780000000000003f057fffffffffffffff7cffffffcfffffc0fa8000000018cffc0fa8fffffecfffff3cd7800000130000000083
  | 1, 10 => 0xc00030003000003
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 12
  | 5 => 381
  | 6 => 1678
  | 7 => 2839
  | 8 => 840
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb7c60df5b1c35f7ea1fd5091a02fdab787823c3282eeced3719b141b6c57aefd69f6ac89560f1ddd25ace167195b6d55
  | 5, 0 => 0x238e1c0f21ae91cb21819b66209428af20277cc1201f5a531fa8b9f51ee2f0c81eaba46a1e9786b91e0677441d4797841d15a7b01ce39efd1c57ce5f1ab3f34b1a4d108b1a10f5da19ad0a8e1890a41b18312e81181bd5bf1809dee1155d1db913a3a2ff1334962f1320a1fa11916a82111bffcb1051b9ef10065a4d0fc6e3c30f8f92530eb312ec0e99c1070e96125a0e32bd960db0568e0d73f7840d1854400cad26c40c83f81a0c2784ac0a6b34460a19b68c09e0d13e098de5ee08f1295708c0728f078ad02006fffe5306fb21de0696bcc805e5d24205c992c20577b6ac0550752a0513724a0460cd4302b6c3780246732b010c419400eda4c300c409eb
  | 5, 1 => 0x4e804b6f4df6d5384d7b3e0c4c7eae7c4c66a9c14bba59794b7adbbc4ab7dca549d5d747492c618c480df73a477895b5474b9f5046b622b44664a2df46534c4444d7a741449df5684463252d42fa1a5442e086504271d84e422d92d740d6cb2440aee0883fd9f68c3f57a9d53f2967aa3dd644583d8c66d43ca5ee0c3bb51e783b2721a33a7d73bf38b0f34b3897a7553883e8ff384c8156366935a734aead443388827a3314dd4d32e942c432bc4c5f31d40cf730d05fb5302d31db2e8481392e51335f2d5289b42d1ae2b12c72573a2ae5be302ac7a5912ab8c7cb2933cbcc2905fc5e274bed5526e55ef024bd5b5224a36fb8245b52f32434133b240b175a
  | 5, 2 => 0x7b31813479a415f07935e11378b9fb5877e758a977dad22b779fbc96778c3e6277245c6376bf9321768a5db776328f9176211c2c73b527347209e2ee712d0a276fba87f06ea67beb6e312fe86d1dce4a6ca94c366b0620896acd4f9368b8ae7568b5f2ec68595f6163ac50f3635733bb63029bf562c9caff6250e239617433cc6131f09660e7b9015d0cf6ba5ce000555cb6de2f5c834d585bfae7665b6b82695ad74a1d5aba8a8d5a48494a5a1b52e55a1a8490591d34b558ecc79a58af191f588107515874e75556e5d6a456ad1c2855d849d8557dd59e5371883b532be53952feeed452c1354f526d1091526910b7506d62454fcdb9a14f828fd94f6fd67d
  | 5, 3 => 0x9fabc4409f585b949f28b3889e8ed8c09e81064e9d920d5f9ca1ebb49c28a3349b9c59739b2f6c999a83f2359a11d39a99b16faa98964ef898438cb89800aef997d557db96ffbcd7967756f19529ddfe9529d47f94f1038994c092f4947a302e93995f3b9225a9529206a3c29149f577904fa57c8e4e08898e23634b8c6dfe618c4d5f758bc829408b97e7c28b83e3c98b48c2fe8b0ff2088ac1e28289e008b589b444a68747eb298721075e8684c42285f49f4485b0b33c8583d7ac850b6f6a84f6cbce84c9746183d3c4b1836ad0208367945682a4bb4781f6aa8381dc842181a9f593818ffcd78144452680c72e5a7f5ca2847e73738b7e0f973a7b640fc2
  | 5, 4 => 0xc683026cc5d92a84c54a4f13c536ee63c4dc6ca4c36c16fbc2ef30bfc2b4ba9bc1460051c08a75bdc085d754bd90834dbd40dd34bcaf9bebbc9350abbc090de0bbf75322ba77b5dcba3a028dba2c9707b987b672b8ad6fd5b80bdf6fb70ac0acb698538fb65fed61b61adc4cb579880cb42b2a9eb403bcabb30f4213b306f7bdb2e4d3f8b2503287b1e5e508b186efdeb182d2f9b01eab71b018533aae7c17e0ad8b484cad16c638ac895c02ac2b5ee1abba759fab54b409ab0d7529aaeae250aa22ab2aa9e2184ca92508aaa86fea41a66347aca4369bc0a3aa36cba322308fa2164fffa1cb3847a1af5157a1acd84ea0f316e0a0564387a02d7fb29fe50233
  | 5, 5 => 0xff3fe21dfe2244c3fd1eecd2fc5d48affbc1bb4ffad6a519f9c46728f9959142f96a6819f6e284a1f683a59af5224bd3f4812b32f3ccd457f2f1f3baf206e982f166e385f0b856c7ed12e4b5ed0e1542eb8df520eaee6f26ea90252ce9626836e80cbca8e7820080e72a1bfae5a32fcde32e3c08e203d0b6e0ef4495de802571de47547bdd9fab39dd318fa3dcdc4a5ddb5cf4b4db4d1ec6db00b73bdaa884a8da442cd1da004c22d800d6d4d77e83b0d6e2ac08d65bd25fd5ee7bb9d57ea30cd4d8c5c9d4a6373bd1f3231ad1c5521cd10bac54cc5ff1a4cbf074a3cbb63d00cbaf62c2cb7d6c0acad5c7e0c7b664acc6c929ee
  | 6, 0 => 0x9fb640e09e3e16609b56bfd09a140ab0967f97a095c913b08d7f62e085c73e4081b9fb00800fbb207d769520767f7850750dd89072bf9300676709206642b9a065e0b3605bbdc2b05a714370585ba5d056d3ba205693d040558271f052d22ac0517acfc04e6bdd804dce4b504bda5ab04863c1c047bffa2046783c0044a9d12040de40c039208d60306fda902f29e8102ed76e002bef39802a4791702911c0a025d0df7024a4075024a0205021e92a60218ceea02152b7f02049e8001f739ab01af15a50196fffc01766d8101752f2c0163eadd01401c10013304a100d8e5c500bf18a700a59311008395b4005b8e0f003d46f1001ac7a3001a528d00105c45
  | 6, 1 => 0x1275ecd51272377b11e4795711bab116119b8a8e116ede7b1153a086110d0ab111062ea810f7781810bf583d108d2ef0106643801032a69110324b6c1010fdb5100e0d710fdcafed0fc90b7d0fafdd100f9f42d10f9d59d80f6b2c8f0f44b3540f3ab1600efe0b3a0eabbea50e6dd2d40e46ee300dcea2720dccb1050dbf77d60d71f3c80d6590990d644e110d5babb30d5b38fa0d069ba00d0639500cdc9ff90cd5ee970cd3b0020cce1fe70cae0d710ca0e57c0c858a980c79f1050c1c490d0bff3f0a0bedbe3d0be5b0010bd83bfb0ba29b890b212d910b1811980afe22df0adff81f0ac054220aafcf5f0a98fe8f0a9766cb0a9283240a7908d50a64d83d
  | 6, 2 => 0x1c313c391be360ea1bd2550b1ba9c3f91b76a7e51b61d0cf1b1593751af11f101ae554351a8b68771a3d0b5f1a1ac5fa1a13e48b1a04d9fd19d7a2dc19c0a71e197d9fba194ab42d192e140b1927f3a7190288fc18ecdd0a18e3578118d0a239188cd0261868fc011867ebcd1816770217e1af3c17de9cac177c24c617415f3c173fcca617316c3117148583170b519d16ade59716890e5c168681d01603466915ff4f9d15fec0ab15cecfbe157276a31569152d1560fbe015321f021507f4a414a423201469f1a5143ec6731402cbf813f17c4d13ef1f6313d9467813d7c16113cde84313bcc61c13ba7a12135e4c3b134e62f612b353f3129aeb5f128f598c
  | 6, 3 => 0x283b7e722832aa6427f9015d27f6ffef27dd6bb327dc1c6227c9f92c27c58a8427a10ca926da3be926c2811a26500ce22618eeb525fe7ea025ebb07425e015bd25db464a25a9b58e2582335c2564c9522532ea5324facc1224f2db4724ebdf4424c19e5d2488b312245b52f32402d8e523d8bccd23b4798b237a70c82345e8ca22ccb64422a9b39422a60e6922754e2c22692b4222085e9121ec3c0c21e011d621cbdd952175a7162154052620fb3383205d6a18204347bb20397f902007e0fa1ff2102c1fde28751fd798831f843e561f4563121ee78ebe1ea2daf71e14e4051e09025b1e06cafd1d0b79381cef56b31ce3d89d1ccdc64a1ca2ea971c57ce5f
  | 6, 4 => 0x330864a332fc7e7c32f5f66832d313a232a6b6163297d7d33296d5ac31be7d3431b28b05318d929e3182d4f331805c513178f9203074ede1306a3a573002435a2ff5fd982fdf90212f7b32da2f5432442f50d6a22f28a87a2e24c0572db4cad82daaeabe2d9dadbe2d5833d22d27a7602d2392b82cfe50a62cbab91f2cb4aad52c988ac02c47882b2c36b9d72c2aa2912c2229ed2bf9abf82bf875492bb5af722b7d03ed2b56b8972b0127712ad82ba32ad5e6492ad41a8a2abf54072a9351182a75a65c2a43b1a12a3e7b992a25b43d2a0d875729efc0a029d53a0e29919711298a0e0a298587cf29050fa028c6d62c28ae74f1288899a1287b697b2851ef90
  | 6, 5 => 0x3fd8d7133fc852e63faa42733f9f72403f9adaa93f8cc9233f2802e63f209e373efb16aa3ef82a283ee48ff33edcd11c3eafca593e7f13913e774dbf3e44e7b43df270913d4e1bad3d01dde33ce2c1c13cda61a33cd707e93cc117773cb9c2e03c50954f3be365413be09d3f3bd6dcde3bcc4b8e3bbf824e3b47e4333ae3e08b3a7d218b3a78238c3a55ff6239e2103a39822e38397ea210395a34923925fe3a38a829d8387872753875647a383980273751d03936ea069836e2aeb636d94c8836cae29636b3f9dd36ac45c53677e58e3615f00f35abb7a2354af1bb350b560a34d260d134be3db334bd92e3348add3633fc033233a83f663378482933089b87
  | 6, 6 => 0x49e9e55e4962440149149a1f48efba8648e926de48e63198487fa699487a798d4840de08481d910d4798ebad477895b5476ae20047634362472f2d2e46e8148746c5eba346bd5f2346a65b1946341cd246105af145aa23ee45701e22454e33554542a12545357dbc44fb8d2d44dde63744ca23d044c698cd449df5684464c54644586209443e7916442d3e5443cfd02243aebfc643a7a0d7436018834338654e433422c843329886432bb4624311f31942b48da3429187514273269d4272e4f142721882426bc7c64242991c41f1f92941ecd0f941e6cd9641e19e0d41ad961241a5c98041445b8c412982ce4104a01440c0a42c4087cc8f4058012840221c43
  | 6, 7 => 0x53d6f88b5391b86c5351b500533a3258531a41935306388652edd11652d9782152893af3527b78e55235365052304776522ae80752166f6152043ac151f1205751c2129951b796f65173dff55164ba37514680ab51056b6550fbe2dd50f33f1a50e9b62c50d088ed50c083ea5072944d50564f4550194e0e4ff034374f73337c4f168f3d4ec38c944ec0e3b74ead4db24e7f06e94e6c4e124e4f451d4e2a4ec14df6cd324df4d6e84defcf834dbcde6e4d79cd784d2a03344d07c5664ca7b44a4c5b383f4c5005c24c30c2e84bbf60774baec7ad4ba2975a4b7adbbc4b7212494b2e5a654accd0644a85b65f4a64a6c14a5d33864a5a47004a48e5674a415131
  | 6, 8 => 0x5c32a86d5bf62e6c5bf27f595bda7d1f5bab4bac5b7027a85b5b8b7b5b099bdc5ae322265adbf5ad5ac1b57a5a7bc2d35a4ecc6e5a202db15a19f3f559f2b43d59c9b85c59bc947259617a58591d34b558f4adc958ee9eb458bcfd235875eafd586f8cc1586e5aeb58665ff757f8662e57da2a6757ca8e6c57c423c657a245ae578256c35776b8105738c8965737fc8656da31ea56b375e656a498125652c9b1564d2e99563c32b55620bbc455bfee3855b4186e55a8d8d055a0b7e35591ad0655819afd557dd59e553e883f550e4b0a5500e02854fb75e554c85e9854ab38de54a191ca547331fd546a4843546a456c54418b1c54227bd45405d7b453df18f3
  | 6, 9 => 0x668751cb66861ddf666bf8a2664aa49e6638979a65fcb673656b2b2264fa2fe764f952e764a0fc356412375463f097a363b2ef3863a625f86394d6996385f8d3635e23ba63374ab66313886b62dd466262ca8435629c266b62603772623c6a746230f83c6205268861fba9e261da81d361cdb89361b2a6d461977a3f618d750560ed12ca60cae41a60c081b760a45f326091b8045fd8e1a15fc7a85a5fb893c85fb082ce5fa5ca425fa1b2065f7d13965f3c4d2a5ee1f1a95eddb67e5ece5c315ec49d605ea81ca65e8b5d515e78b01e5e50b32d5e2d01575ddc39c75d2423a85d12cdd85cf565a05cba89a25cb7917b5ca3fff25c7a83e55c4227d75c384716
  | 6, 10 => 0x7227f4db71bec8b5719844a27190dcf4714ff1177140c3fa7137f5717135e18f70ecc3a770611d37702ff2757021601e7020915d6fbd2bc26f66995f6f3666af6f0636446efe35746ec56fd86ec20ac36ea8488b6e89a2736e5648576e428a016e3e3aba6dfdde856dcda6866dc003176db1357f6d8472fe6d528d316d26e0a76ce46d016cca69576c70ac436c55b3826c3ff8a66bb673cc6bb414306b897d676b50ade66ac4ea206a9e64de69d1778569c1bec669904ec9698d5860698bfcca6982c378694bb6dc693a8bcf68b265ff68a7e3c6685b9577684b836e681624876758b76e674170a56724088c671e646766e1ba5466c1eb4466b1d0ff66b14a6c
  | 6, 11 => 0x7b9793eb7b8ae5827b7cabb67b3f09567b16f3107b14ce267b137ed57a9b22517a98c0657a8bf7257a86c7ca7a7523ef7a6f5a907a2752307a21c62f79eb996e799fc7f9799e3aa079656b4f795375ab794c4e8a792ee97878d8daa978a7279478500916784c3d107825d9d97824dadd782415f178240e8377f13663778fddff7763d5ab775c4c5d7759d726771c641976a37560768faa9a766d818a764fb39e764f8a08761931a475dd70dc75c406ed7599c6ae7598978e7566b79d755cb855751b3e6674f05f2f74e917c374cf0ef974c5925374c23e787452eaad743c103474297a2b73b74bd9739549a77338e9a672afe01472ae1c7672a35a8f7295e6a1
  | 6, 12 => 0x850b6f6a8506d61c84d7e9dc84c0aaee849e352584713ec0846e4bd084689b4d846788de841c5199841460ce83acab7983ac5054838e6a168380304a83422f258329492f82f9832882c5c7c08272df2482254ac381ea047c8169c1c081062a7b80e99c0780db2842804d03a180339f1f801cb243800a4acf800625c07ff55b757fdf09d87fd1aba57fa5f8127fa31b6d7f5d5bba7f3dbb337f2058f37ef826717ee495b57edc49027e8b3bbc7e46d3217dfd69197dc78b817dbb95af7d65c9d27d603ce97d3736b77d2f70e57d2548db7cd079d27c91a6037c74c3b67c45e5137c2cfebf7c2343e17c1d1f947c16ca847c10dc3a7be36d2d7bdfad387b98ce3b
  | 6, 13 => 0x8cdb6e708caddd578c95ff338c848aed8c7501948c4a87da8c1fd62d8c1b85f48bf916418bf72bbb8bcc1fdc8b8e87318b83e3c98b5fd3a08b3a41998b10ab3e8aeefaae8acfb5d58ac23cd08ab85c758ab83f498a7c58138a28818c89eb5c5089def05e89d1668b8989ed488965372889601cb5895225c389016a7488f4de1788ed209b88db829f887fd65188672e4c885e450d88545fc387f8483e87e526d787ad313187771d0587621066874b1cb58746ee6487191cef87188576870a8e2486ef00a986eb7eb386dfcd9686c40640868ec05086427e6b8613a50185fe311585c25d3885a2f7be859e4785859e31c08582303d855e7e3f854130db853bcf2f
  | 6, 14 => 0x96317cc79613cd8f96053d6d95da27c295b9ba6995b73c0495ad315d95a6a6c195710ce9956e5a2a955a16be950d845194f5f19a94d8deea94a19ac894953f66940e2d97939f984093995f3b9387bb95938081be9378364b936b3f9c9346f22393433a0293157a529310658092e883ed92d0be6092a330509282e1cc9241ee5a921cdfdf91ef8fda91d37f69917c4a279142185d910bd74a90b475e99095eb1f9086e6479061c9a1905c4b909046dc098f6594fa8f65724d8f40f3fb8f3143fb8f2fc7cb8f23c8e18f1475508ecf693d8ecc44e88eb8ec738eaf7a4a8ea57ae08e453f168e3fa8538e2df8338dfc68998dfb69a58d017b378cee382b8cdff691
  | 6, 15 => 0xa173404aa16ac161a13545c7a1269069a0d7918aa0c4c18ba0b5fdf9a02eafbda019fb32a001d896a000de489f7681a99f36fbef9f194c069ec3ad129ebf81e39ea28d089dd053659dc610149db08a8f9da2df5e9d903cb69d24fef49d13f6189cf9762e9ce60d0a9cd1d06c9cb99a979c7f14889c7981fb9c762b6f9be0128e9bd1c9d79bb490ea9bb3e2b59b96fc079b8406529b720db79b27dcd09af4437f9ade39dc9adc0daa9a3c86029a28005299ff219e99bf668299b7ce19999618209954808f98c13cf798ad566998a3b3bf98a088b0984c18ae980f833b97d557db97942172976b5180974c95cb9732d4ce96dc4b0396da78bd96c4db059696dc59
  | 6, 16 => 0xa8c1074ba8a7bcd4a88deeaea887b8f8a847fa02a843fe72a8354914a818d62fa7e64a35a7d83ee8a7b0e629a783f0dfa773acf3a75a6c66a75a67f8a722700ba71234bda6e429f2a6c30677a6a6119ca69db951a695848da68c6787a6836931a67a749aa66347aca6623ec5a65948dca6365147a635280da610da94a5b40f23a58525e8a56ad1b6a5311d7fa5288388a51b0167a4fc1fe6a4f11c92a4d55500a4cd6f19a4ae3fcda469e96ca460a1d2a4224d8ca409ce84a3efd0eaa3d10c8ba3c5c7bea3b76749a39a809ba37729a1a36bf317a34bdd2ca33b213ea31d8b0ca31799a4a2eefa7ea29c696ba271aea1a2288a1ba21979b7a1ee4cffa1e05272
  | 6, 17 => 0xb3009e7ab29f8059b295deb5b2896d43b24e57eab1fb7b7cb1a35b91b175d67eb145b975b103818cb0ef6a38b0d8d087b0cf3f5fb0b489b1b0b2ff53b0a46c16b09dde73b092519eb05d8fcdb0555ebdb03ee8f2b0056138afaf8858afa8376faf8cc429af86c193af5df0faaf3ad395af15b951aeffc099aef48215aeecfec6aed98344aea74553ae8f0f7eae6524b7ae58ce42adb21e0cad964272ad4cfd25ad3219c1ad1e85fbad1e10e5ace2fd65ac9d18c6ac25d220abf13093abcb5e2aab66b3b5ab5e01bfaaf27f12aadf4870aa7aabc2aa3c941aaa1931c5a9a4612ea98398f3a969d3b5a955eb3da92fc310a926ebf7a906d3c0a8f3f093a8e7dd50
  | 6, 18 => 0xbcf61483bcefecf0bcdfa860bcad8917bc883e72bc8241f4bc436524bc380128bc238b31bc2381c6bbd51207bb976f3cbb933e9dbb6f543ebb6abbc0bb57d71fbb569b03bb4278aebb3c0eccbafdb843bae9cff8bae3eb25baa41aeaba857d97ba78d43dba62196fba5d2ddfba4751b7ba04a7adb98948f0b964a7f1b8bcea51b8ae1b73b862bbbbb81bcff0b7ceeb71b723f778b7234b11b6ff2266b6f0835ab6cf00d9b6741f3cb65c52d6b60509afb5fbb771b5da9890b599c706b5359e55b5345f34b4f59f32b4c8a8cdb49b4095b498d185b45c0315b432148db4312b84b401a425b3db174db3ce383cb3c8d87ab3b3f721b36d849bb3603701b310d491
  | 6, 19 => 0xc6033fdbc5fe10cec5f6b198c5da0866c5d92a84c592a7b7c584da1fc54757e9c52e24f0c525faa9c517f775c50e1991c4ffc1a0c4f99917c4d6fbcac4c5e1e8c4955a48c463bb14c3fa09bec3e2044dc3dd2310c3da3e7bc3d8969bc3c4a733c3c00630c3ba0aa7c3a80163c39974e2c396c331c3863622c37aa0acc3521dcfc3160f92c3030df5c2eb5ecfc2c7ab7fc292a111c26730cec20bb2fcc1ec09bcc1b1a64ec18523cbc17cdf67c0fd80ebc0d08aa5c09aa1cbc0808384c05530bdc0151c31bfe0aea9bfca5ab7bfca0aaabfb64d80bfaac7d0bf8dd2f5bf72e5a8bf51f52abf277c0cbec1d04cbe316bdfbdff3c05bdeccdcabdc1fa9fbd5b3b9f
  | 6, 20 => 0xd02aa21ccfd7c319cfcceddfcfbc2cbfcfba1de0cfb0d0e9cfa0936fcf8de7abcf86904acf82a2becf81afeccf39beeacea3888dce7c2837ce5a5944ce1dc8c9cdf70f06cddb1b3fcdbe3491cd93f8ddcd885eb3cd830333cd612870cd2f9a87cd0d5cb8ccffac12ccbe5dd9cc687495cc669043cc3fbd20cc094bd5cc0510fecbc5a530cbc2a67acba6994fcb8111c2cb7e2540cb6d9831cb6a8b0bcb352187cb22cae7cb042eb6ca67c116ca0f3790c9f3150bc972fee5c959e3f4c943a257c8fc963dc8e4c4bdc89c8720c8646024c7e781f2c7e44a54c7da35d2c7b6994cc75974f2c7448ec9c6e8b411c6cb8c96c6a003f9c660add5c6175852c6064754
  | 6, 21 => 0xd8f9f507d8e0d191d8bfc027d8b96dcad878f548d83c308dd8258c9cd80f3d65d800d6d4d7f80d61d7d42b84d7a991a5d7a4e291d76df259d75c09c8d74239f1d68d8d53d6814791d67b5cadd6498616d611b12fd5c2c1d9d5b23349d56a6542d516fc96d5163308d50671ecd4fc94abd4ee053bd4a4cb01d4698a7bd46717b2d414ad3dd3e6df1cd3c812bcd350ae61d3460318d31fcf2ad3180480d316ce88d30b6a2fd2df04a2d292f708d27943b6d2684f42d2614f6cd2608cb6d2595127d2518598d240f96bd1f6999fd1f6193ad1d50bcad1ba9526d19fcf9ed1648fe2d1638000d1565b61d1497a62d101e490d0dea810d0cde001d0c9c592d045e814
  | 6, 22 => 0xe14e59b0e13d1b49e109d8a1e0fd799be0fb9ed5e0f0d7d1e0cf0093e0b558c8e07c0681e05aa8ade005bae9dfd9be02dfd7b018dfa0b94edf6e8928df6a1e81df57e263df55d67fdf35d068df008f5fdee5d227de802571de7ee141de7a889bde479fe5de47547bde3eef08dde36ecbddc13c3addacc143dd5c6490dd467f02dd3bc3aedd357f46dd0601b2dcf9bbf0dcd8bf24dcd70201dc21e8aedbf96b5fdbba730adb83ac80db4987acdb42fa0cdab78ae2daac7778da98694fda7c825fda5e520eda2f8fc0da2e87d5da079cc8da039222d9e3b51cd9e09e85d9c0fec3d9c047e8d9be7777d9a47bd8d995380bd981a4f0d923748fd9143cc6d8fab0ba
  | 6, 23 => 0xeb38290eeb1e8836eafe2bd2eaccb049eab31610ea621d42ea51da05ea500401ea03ecf1e9d2dd78e9c6e467e9ac9479e94b3002e8e58442e8a374fae89cbad7e86c4561e81081c0e7f60c43e7a6d6ebe78fea0de74590e0e73f4472e7058a22e6f48a57e6e956bbe665979ce65bbdc8e63e6d96e5b045d7e5afe7d6e5a89e49e574e9d2e561f964e5568d0ae53c3b8ce48e78afe487a6a7e4847d97e45b3c21e450b1aae44faba1e42043d2e41b3910e40a2edbe3edb5bce3d965a6e3bdf79ee3bd968be3a79734e3a7700ce3515f6ae329e21ee2d073a2e2c92bb5e2affc0ce292652be28c9f55e26d57cde263b4ace261d6a2e1e9ffe3e1c80094e1c1fc0b
  | 6, 24 => 0xf51eacf3f508b309f4b452b1f4b127f7f4a1f409f473c11ef4670309f432eb86f431aa78f42f09d8f4071284f3716ff4f367b56cf35ff75ef2f9c80ff2c11dc7f28d05daf2393c14f22d40e1f1deb6d0f1d39cfff1936300f1419069f13a9446f0babf89f021c4c4f015b171f006fa02f0069627effcc055eff8a38fefd3246aefb578f7ef6b2279ef658497ef4a02bcef1d4d0def090eb6eee7f47beeab46bbee691c30ee4437d7ee2ba5f2ee1d7557ee085e6cedfc4a91edda8f9aedba7727edb36c6aedae9a79ed8b8ae7ed2150faecd9ac01ecbba82aec9e9901ec6cfe49ec534a6fec017c18ebe74499ebc0c7b5ebab4addebab1bc8eb45ff38eb38c179
  | 6, 25 => 0xfdb85797fd76da79fd7152affd5b512dfd5a0d9dfd33475ffd142868fd125150fd0c379dfcdbf3dffcd96021fcd4a8e5fca5789dfc997f52fc87caf0fc85d90bfc83b3f7fc7745b2fc41a36efc2681fdfc1a4d95fbf076aafbbc61c7fb8c2a21fb0423e5fafea82afaf00008fac0f34cfabc8c4dfa91ca6bfa5fe760fa3ff4d1fa373097f9e92e21f9ddd1d6f9ca68f2f9c7b396f9c618dff953085cf952609cf92f800df875f950f83eebfff83057d3f817430ff7d96913f7d6a8fef7586120f73f4efdf73164cbf70aa6def6eda3b6f6e2f457f6e1993ef6c4449bf692a8caf6807c71f64916bff62e405bf5a1d936f58ccc8cf58c368af57400b5f524d58e
  | 6, 26 => 0xffe35582ffd8de73ffce8abeff02b8b5feff5658fecf36c9fe980730fe49babdfe17801bfe16aae3fdf8010efdf4a2a0fdc81443fdbfb228
  | 7, 0 => 0x62b1f560620bd3c05fce6b405f81c9c05e0f05005c2269005b8ad5a05b2eac505ab6a7705aa94bf05a60b080581b0c6056f71eb056af0ba054c88ad0533fba604e13ce004ddb57304d064d104715e160405c08203fe5f7803ef618d03e0152903bc375b03b7c90f03705d87036a90620342ee7a0331cac60325d0760306fda902df99e202463e47023e5948023e56a5023cbf6c022a77b5020a349502042d4101dfe0b301c3b20001a5ef43019f51af0188bf720181477c01766d81015f4010013b4c3e013aa6770131912c0100a96400f903a300bd3fb500bcc88900845f98008025c000557358003d46f10025265100242408001c45a10012918d0010041b
  | 7, 1 => 0xb7680840b70e1e80b6899f20b51b6a80b4d58720b0d46330af495bb0ae4e73e0ad8df7b0ad5a8f70acbc8520ab3f5760a5db90d0a5a9dcf0a49c2db0a3643350a33079d0a303d6e0a25bb570a25b8b40a200d4a09d34e3f09baeccb09ab81af09a5fecf09a5801e098a34cd0986b3be097f4255095537f9093930600931d26308cb9ce108c04d1d0895d519088ec9d5088b9c370883b66b086bc1a7085b8a80083591010826f04408165c680816162108028ac807e605b507cb813407c6446507a006f207983db6079720e0078c5152076d6b99073325e007247797072330e406d1977a06d133fa06bdb897069d4912068d4b130682030e0674bcee0672c3e8
  | 7, 2 => 0x10737b16106b187a1068fb73103db42410391595101cf3100fe2f5fd0fcf05c80fb89c5c0fb172a50fa2561e0f83d7b30f7f9fc50f5e8c8c0f4449ac0f27162b0f15e27a0efe0b3a0ef524af0ef2837c0eeac9300ee7cade0ed51c0e0ed4b88e0eb896090e78c9aa0e61175a0e5c1efd0e5684bd0e5612920e42304c0e41de8b0e2bde830e006b480de1de8b0de050250dd55dce0dbf77d60db6ae630daeef0b0da00f690d92cc860d71fc090d6a41550d41ec050d4180e80d37803a0d344b5d0d3448ba0d1d07ac0cfc2f5f0cd48c5c0cd3e9650c9543c40c9069710c8c3c3f0c7e4ac30c3025590c2d1daa0bf1fbec0bd00f4f0bb7eabe0b8dc2470b777042
  | 7, 3 => 0x16c879a316c4ecbb16bc1a9d168319a41682538b1681b1801666d3fd1656f99b1645b4e0163de6cc1635ced615e3d4b915befc29159e41e51596511a15613a26155737d014ce15b214c03da514a47329148f3e3a14632dcd145317e4143ec67313fda56313f93ccf139b6a841384bbea1379a880135843f71357233a1345c7c5133bd65512fa64b0128e2fcb1289117b128628ed126e260f125ba4821246e7a7123c9c011231c29f122391de1204974311f0203911c7260f11c38d5511b80c6111aa668b1194d57e1182c6e91158bc8d11428062112ec5f5110608e310f7781810a15c8c109959ad108dfb00108d2ef010873aff107d37281079dc0110762be4
  | 7, 4 => 0x1b7d2d141b77905d1b6fce161b5aa7ce1b3e85491b33a6391b1b19511af0de741adb9ef91abce2391a8dde0a1a2016841a19dd231a0a201f19d6e25419caaaa319bfab7f197c378d196c97d419663836195e4838194c76d219324a89192e140b191c8807190dc632190ce7aa18fafcac18cd0d0118b812dd18b26e2218a4e12018a28870189a75c218917f9418889a7a1880bbbc186e9d0e18613e10184e84e318372413182bf8cf18251633182077a4180e465a17fce75c17ebe64817e67a9117e17fa417e0543f17ddab7317bee38a17bc20f017aaac9617919cb61783d36c176707ad1751b7921747ce40173ca74e17316c311714858316fe192d16e4b308
  | 7, 5 => 0x2169bcca21677a512161cccc213b82992118d8ca20ffe22a20fd3a8320ea4c2120b6d8282099d03120988ae320814bc4206d00e3202d9691202b40b22020be4420171dae200bd47620067cd61ff8840e1fc1b3651f9fd7081f865e5b1f6b357b1f69c4671ef397781ec8b1a91ec8714f1eaefdcf1e9a33da1e85d81f1e6c83fa1e52b2131e0058df1df5c4f81de93ccb1dc7c5df1daa88951da1c6791d714dfe1d64beba1d1de2b21d1a31a91cfbf5bf1cbf7e361cb356241cb32b591ca7f7bd1ca1fc5c1c92c2ce1c8ac7931c7962b61c5f3cfa1c322ba51c198c1f1c0377111c02e4e51bfd0e981bf4b44a1be8573c1be507721bbe0ee91ba343b71b969911
  | 7, 6 => 0x27bcdd6727872db9275edabd27591a1a273c4f3c2731a4422723b9322709b68a26f8d6fa26eaa65f26e1b16e26de0b2926d06c102658bbef261f419326099ed525fd7cc625c5372925a5bd03259f206a257d279f2577aa9225720095256bca0925651281254920962543845224e4108724bc32c924a4de90242c1bf22422aaa3241a1c8a23efb98523ea46f423e4105723dff6a623dc16592399309c237f82ec2371f15e2363757d23457a66234209dd232fdfb7231e048e22feb35822e36ade22d7f5e222d2ad7b22c3010822b7fe0e22b12ef022a39c5a228fbe39227a492c2279c581226f301822670883224e6b1f21da66e821d6d25821a80e7621701c68
  | 7, 7 => 0x2dadc47c2d998e6f2d7eac952d40691b2d3b0a4a2d100ead2d0b08af2cfdefff2cdff87d2cbfb75d2cbf26472ca863242ca394d82c9aed5b2c87d0ef2c60eef42bf88c202b6d142c2b4b6d8e2b4ad78c2b48fefa2b3290202b2189222b0b53372b08aee72ae6ef722ae3339f2ae0f3ab2ad101ba2a8afe692a7f6c962a71ab6e2a71985b2a6a88422a5af2ea2a3e98622a315c9e2a25a40b29ff93fd29f7f74b29b4905c297400f8297019d62961114a293c0fd5293af780292d555f2920d6ee2913cbee2902148e28f432d328e07b2128b6c72128ab8693289b7f93289b69732892c9352885da4d28788e1828708577285367de282e0aca281da14c281aa242
  | 7, 8 => 0x329a94e132792ea63258205432559f433247800a32447a0d3244612c324254f93228d06732239fe8321a0be231f3ad7631eb022d31b52cbf31af17ac318e383a318ca279317940ed316e3c8731581371311fd40a310838fd30ff90ea30e9ee6430c2219f30af0b2730a69a1b30a3e249308ad23b307c574130730e6b306bc8b9306461c7302c87ea302a0ae32ff39f242ff0c8502fd985a92fbad4be2fa0d4092f9ebac62f7e31ac2f56ff032f3d7c162f0b1b412ef501342ef118992ed106232ecb96122e8cc1e52e88ef3a2e5967922e4aff5f2e4116f72e1f778a2e19b6e22e11824d2dfd8d012df100e42dd5e4112dca65fb2dbe6ef12dba570b2db8ca29
  | 7, 9 => 0x378e7fbd376d997837529b83374100aa372aed5637223166371be0213710c8193705812c36f64b1d36885755368845d5364c801336496b5d362882353622fc1e3620a030361a2f1136118b743606d9993601f30235db239335d968a535a1b91a359b177d35823129357a842735660ea43564cd083550e4ff353f367835389f973532e67c350e8d433502d30834f5c3bf34c730bd34c5f9d534b3dda734a7196c348f1b3134824e4b3464ee6d346473883457b9423416c90333fc20d133f8bf9833d9a15133b8069c3376f899337098c0335efb733326806b331d43ed3319f22f32f5b1f632f1e17832d4864e32c69f3432b863c932b65f2932b26bfc32a180f4
  | 7, 10 => 0x3e098a5f3e066e433d99f5103d893c783d71fd593d6993383d5db2783d2698873d1bf2473d01dde33cdd86b93cb7623b3ca233863c79cdcc3c69b05a3c62d64a3c3f1b513c0f738a3c0964e83bfbc27a3bdc24613bbfcf893bbb8b303bb88a8e3b9f68ab3b9f59253b7a7d2d3b33f5c33b22fa393b2279ff3b1437703b0de27a3ad03e583ac228413abbe85d3aa0f6463a99cd023a6ccc973a6372fa3a57ddc13a5731083a498e253a0d4d183a046aa13a009a2339f7320a39ad638a395f96ae393fefff3915699f3909eeaf38e99df938e7839538de45a838d1507338b0492038879a07387cf53238739dff382d8f773813e9f937f723b837d7a33a37d15cce
  | 7, 11 => 0x4559b20f45595f684553c5014547220d45451487452dbf7e4503545644c58ca544828ec644637b7c442d00d143ff470e43f9671443f8662a43ee5e9943ceb0cb43c11da543a46cb743a2ed3f437f917b435959b443524e70433422c84324319b42c895164266f78e425bc251423d3c4e4222f01b41f8e2d841eec1fc41c7521f4197cdb14194b895415846d04118ee334102639b40e6327b40d4c1ec40bd4a3540bcc3e1406eef12406968d64035288d3fe185353fd8ec833fcfecc43faa646c3f7840603f5fe1ad3f36e8fe3f2e71ea3f124f653f0eb0713ef82a283ef2c9303eecfcd43ed67dad3e9101993e52eb653e366e0c3e2a98cc3e2424c43e0a5e2d
  | 7, 12 => 0x4b2460544b2026574af0c0044aee95694acf5bef4abb17904aac3dc34a97a0934a87e21e4a55d3c24a08a7134a07ce474a058ddf49fc6b1b49f66d1c49f3dd0149f1948249e592db49c4055b49b1cb3f499b524549366c5d493374884919c64048ff7c7448cfa54b48c9048248bc23fb489cb2df488b4d574879a973487273a64867ef6e485a83124840f52b483be7674830d87d4811e45c47de67bc4787c204477912bf476cf968474743bc473a6d92472fea274715d3f94712418846da15bd46d9577145f0ec6e45eb319d45cf9eb745a8584945a4de7d45a0e10a459ded534590247d4587ac7f457ce10245709e8745701e224566e491456621344561370c
  | 7, 13 => 0x510295ac50f4e59f50f4996050dee51150af841c50816807505cd6a65059102e504b97f05047705c5046459e5028c2034fb750c94fa4e9104f74e1dd4f69e03b4f5a6fd74f4b3b4e4f4178e14f0a1a614eddb1d14ec38c944ec129fe4eba17464eb7ea484e5a8cf94e3ea2d24e3c11704e2ff7f04e2e2ce84e279d034e1ca4aa4e1aa7d54e10be834df6cd324df64e9c4da171e74d8a81ae4d63cb494d5415874d4e46a04d4c34e14d48991b4d1e77f24ccd68b54ccc84524cbead554caa099a4c7de44c4c585a194c2e2dab4c1462e04c077a304bfbeabe4bed02054ba87fb44b9c124d4b7212494b5cde484b5a26174b550f714b4abf9a4b4480574b27b62f
  | 7, 14 => 0x56c6698056b838e5569e151f567442f0566918985638135156337c84562a00f4561e2c6955f8209255e3586255dbdb8a55ca845455b109a5559f2394559b40db5593c9de55784b9c553eb09b553c00f35539a68b5480f5db5478803b54777e8354617bf95431b23f54158fba5402f60d53f8e5f453dc75bd53be501853aba0db5391b86c536e1221535d66b75359b3fb535619125351b500534612f9532862f053272c7c52f219fd52def36352ca0c5852bc8da352afc25752a2799f5299b11e5247580752368d01522e478952253c0c52166f61520c5f27520b52db51f8e62951f0b87e51e1ba9751d54e5151c6070151a7318a51a201ec516fa581513f899f
  | 7, 15 => 0x5d2c7f165d017f515ce708675ccb40665c98dceb5c90af7e5c8704475c7c04cf5c73eb605c4617e25c2b88eb5c19144e5c0413135bcfb5ce5bcd8fcd5bb9c0fe5b8b47325b60eb4b5b56f5935b0429155aef23a75ae8b88d5ab8a9c85aad42de5aaa80465a96d7c95a8a78315a803f5f5a79a54a5a3cffa55a2cc3f45a1ff0525a1def105a19f3f55a00af8c59d8d2e559cb464e59bcb06059b8f8d459a80819599f20be58fc5c9c58f9f4ac58e0007b58d6963f5887866758558d365832403058224c15579eb2d8578a7e97578258d05751424a574a3c0757241fc0571999785717228e57104ce156f96c3a56f51c3656e1366556d56a0656d3c25556cabbf0
  | 7, 16 => 0x623567bb622d0e0961f7222a61eb0e4b61e73dcd61e40c8661e3211861d7ec0c61cd3b2561c7627361c034f461bdd35b6194073461745074616d5c2c615b90a86144815f613ba4ef612d715260e5b79460d6c19560aa9cbb60a94d6a6088d7de607f8486606e3db1606398dc6051f21a603fd012602ebcf160222eeb6014076860017eb05ff2ebbb5fe36ae45fae7b465f84e0465f71e0a65f71145f5f6459b65f4dc09b5f48864b5f27a4545f2520b05f13a1b05f0fe0325edc7e455ec378d85ec004205ebaaa545e85772e5e7bfcba5e7b8a525e7132cc5e6d15f35e5603fb5e2b0c335dfc82eb5de69a595db7a25f5db26f455d6720f55d5fadab5d42352f
  | 7, 17 => 0x68832f49685576ae6842313067e5d08b67a8a4b667a62199679a9a7567833bf8677cf65c67712c076767de4a6758766e6742a7d36722c013671ca4b666fb03bf66f87fdc66eb74dc66c0728d66ae51336673126166704cbc66621f5f6625159d66113c7665f614bb65e93dc065df9c01659486556570ece9656b230a654cb3fd64e3ac1764dc587464cec4fa64bc587a64b7656c64943412648d5a7b646e6656646591ce64499c766438425e6407a75663d45e7463736bda636afa1063629167632798c66319f4576309d60963099de362fcf4c862ee408a62d8cb5d62bc2e5c62a3fd4a628562b16283139e628070ac627d29de627c877262626a1b6245d479
  | 7, 18 => 0x6e7b8b376e7696f56e73d1506e09f0ed6e05b5cd6df1abd96df0fec26da035b16d87aff76d72199c6d567dbe6d1b550a6d041d796cfd717f6cf69bd96ca994d16c6b07056c55d0e46c4a4ff06c4760526c3f136e6c0ecbaf6c0cde106bee9c076bd9db566bd5cc8f6bcc8d236bc2830b6ba70ca76b9ca6a46b9783b06b77d9276b6f4ef26b50ade66b3ca2296b38a08c6b0c1f906ad768f36ac4e77d6a8bae3c6a698cb76a5f38936a3a5f1d6a38ec4f6a161b4269d95ef269d06f0569cae70769be0a3c69bc6b2669a8260969904ec9698f8f7769548d24695225e069421ee9690b0d3968ff83c268e6746468e057d568ddca6368c5faea68badc8d689eda76
  | 7, 19 => 0x7480d24774730a657452691474391d8f7412504373ebaa1473b74bd973b1119373964a897394cc8b7394462073921489738408b373722950732864177323306a7322a3cc72f3819f72ba3b11728f2aeb727e079d722f623071fe46de71fe05ed71faf0d171ee71f171ebea7c71d3a02871a3cd35717845627145a37d713d0e35713987ef711b87ca7106b12f70e3ee0370e3dc6970d1106770bf542470be612170a8673f708c395270863c85707653cd704a65907045b5c47036c48e702fc123701f7d856ff6e0a96ff14a9a6fe4a1f76fe06a1c6f6ddda66f68f40b6f508a4a6f2eb18f6f1b3ddd6efc04706eeef9706eec8df16edfe1eb6ecf3bf56e97e31f
  | 7, 20 => 0x79f1f68579ef6f1079e5a8ed79c81d30798dd534798ccf51798c309f79747a4d796641d97954fd977941415e7935e11378ebe05e78e9395678e7729778e6f0d778ddafd278cd0efa78b8727678ae1181789e7b0c786dfc5978680bb17860e6397856e99d783581f47831c79f782d5275781e269d780f65ad780bf53677f91bf477df76e277cbd1827794d54a7760f91a77540ede77496a09773236237723d8da76f5d15776e3667f76d0c1e376c3411676bdd7e276bbf7e376b71ad476883f0f767f452e767f0fcb764f87e5763587467629f68875dd70dc75d860d17594ba6975885984758797c07579e8487563c62875597bab74f8aee274b25d3b74ad0989
  | 7, 21 => 0x80484848803070bd802a692c8024bba7802347c3801ec00a800315897f76c45c7f6c93bd7f6a46c97f6971e87f6207707f348d087f1dbf9e7f1a8fd67f18940b7eed37017ee6282e7ea359f27e6b005c7e5a1eeb7e387f3f7dc7732a7db686537d7bf56b7d77b8657d6e45b67d64f10a7d3736b77d315dcf7d0c8cbb7cf70da37cf438f37cf4097c7cee56067ce0aeae7c9fbb307c85f1297c6834567c5a6c747c34289a7c2d498b7c25581e7c23162c7c0175567bde17317bd8a2127bc7027c7ba3efb57b64eb377b4854167b4057a57b2cb6a37a91539d7a8096417a7ac71a7a5716df7a451b037a32e6c47a2366487a16c43f7a0e315979fd1a1879fad499
  | 7, 22 => 0x86cd349d866c953e8654a66086485c5286453eb9864345b38614f04785aed53985a98f218574e552856a8c29851d36ca8511676f8507931584cdc56e84ca3c2984bfbd7584b1beab846da7f18444c2a684430e138438e16e842aef14841371a883e19bc583b31a7d8394a9d48356d84e834619258342e1458341e6cc833dca228315c73282d5c75182b7166682b0af5c829f1014829a5eec8299a3a4826d74338236f38f8232e664821a48d381741dcb8161385c81573a698147aab081397cbe8128f3f381227ad1811d2030810689118104ea5b80ecfb6780df133980d5b09b80d3e75480c5100980b43b2e8099c1338077f719806fd19380515383804f9fa3
  | 7, 23 => 0x8d0b17a98d0437758cfa119c8cefa32f8cbb13f68cb5433f8c98d2ec8c7501948c550a008c1ee6088bfad3b78befc0048bd6858c8bbb021e8b7e8f3a8b72b9708b55b5f88b414eb68b0267588afd29418ae2f1388aa94f158a7ad5648a6285d28a2d64d68a1c0b658a13b1b389fb74e689e11cd689dea0d689dcda8889d4996d89c5cf1189bf680789a6227a8952d794894b584a891c2945891b32c98910560288e31a1588d4431e88bd653f88b6d63c88b334a088ac7218888486d1887021cd886d9d508869664f8833f55187e29fff87db306f87c81a888778745f8753f5cc874f8de9874a584a873a4a428738119c873280f7870521ad86f1b24686ed36cc
  | 7, 24 => 0x923619c0922628d2921f8ff991f6e81891ecb7d991d39d7891b813ea91b41eab91b1205b91a30ed09180cfe5916199ba9145bb0f91248d7d911fadd990ac72a0909a96af90880b6590857e209050c85e903bd03790312b629019f77c900e35ef9007b84090023f998ff3586c8faf7c978fa4fb548f8ea34a8f8cf8c18f7bf8f38f6eb9328f583d648f4ddcde8f24a2e48f215ec08f1d7bc08f1133548f0963bd8ef536da8ef342fb8ef278f08edbd5b78ed6728c8ecc8e8d8ec451bd8e902fad8e68f6f78e61a9a18e4b49138e46ca478e3d634f8e2ca0c88e29d7d78e24afd38e0bb9478db930528da11cc88d892f6e8d8425078d7869e68d3bd3218d145d49
  | 7, 25 => 0x98f5ebb898c6cc95989a6e7d986e80b7986ce02f986311b79836ef269811ba8397fd6b5a97f597fe97d557db97ad4f7f979421729781008d977147d69767597b975793bd97561b41974a5a399747c874972d529c9728c2da96fce5c696d0132196abb3cc96a99bc49677bd2a96505906964ecda795f154b095decefc959782a3950fa57494d8deea94a9faef949c5780949a11839492ddb29451aaaf941ad08c93da0a2093b3847893a98caf93a926b5939adac9935f586493593a8c9350940a933a708f93384e8a9336a74492fb6e8992f9ae4292d7306992cbf65192acd3a992a480799289fbce9289c57a9277c35992646ea3923ea7da923924e79238ce43
  | 7, 26 => 0x9e99c5e79e7b41be9e4e53079e36b0469e2ffdbd9e2dbe589e0665df9de491ff9daa7bcd9d7137169d6001c99d5991039d4e037f9d1758709d132a089cee05e09ce83a339ce503cd9ce2a98e9cc95d1e9c914d779c6cacbb9c6775f19c451dba9c44bee19c390cbe9c206c6c9c14133a9c0945a09c04dd0c9c029e899bd4a9df9bb7090c9bafd4dd9ba8ca2e9b9703f59b6957739b5bb1f19b5a16b29b0428049b0132a19ab8455a9ab0844d9a7a64c09a67f3379a64ab479a5e5fd59a43ff869a399e549a3498fa99fc5eea99d7264b99bb987e99ba43d299b7a33f99a0f400998a70df995ee90c99493fa39944d26b9937be1a9924c18d990ffb6b98f5fe4c
  | 7, 27 => 0xa415aa7ba411ee8ba406231da3f6f2dea3f0a7afa3d1a40ca3bde632a3bd8ff3a3b74bbea361e8daa3591f5ba3431400a333f748a30f535aa307ac98a304b735a2f67344a26fa34ca26739eba259ecaba2428056a241a4fda23dba89a21667e8a1c90aaaa1c22db6a1bcf586a18ed7a9a1631c33a14b3eada14856ffa13530fba11bb6aaa11a685fa10849b1a101dc92a0f982e0a0ca5129a093d74aa0855b69a072054ba06bbb55a0522798a04acc1ea03a73baa03392daa02ab1c0a02061cba01fd2f59ff91c929fde8e619fa3366c9f9d87719f805fc89f7adf039f6f4fdb9f58a9e59f55c7409f4bf9629f41647a9f2f2a839f0c24059ed611319eb1c3c1
  | 7, 28 => 0xa987160ea9851227a9775949a9744f92a96fccbea95b67baa955d34ba9536d8da927f774a8cd2faea888dcdca874ba1aa86cbd78a863ba4ca862bd1da843d86da838429ba8359e37a81af4e9a7db6d6fa7c8dcf2a7c5f070a7c10480a7aa7bdda78f3bcba78974f5a75ec7e1a7533767a74f7df6a7352dc1a72e8ba0a721042fa715035ca6ff37b5a6b680a6a6b0199ca699bdbfa697cd48a6768364a672bf8ba6602b3fa65702c0a651a406a640a41ca61e7dd3a610da94a5cfa42ba5a8627ba59d0498a596fabaa5950856a593fad9a53f8738a5079786a4d35194a48d9330a4814538a47fefc1a473baa0a44ed800a4490adba4484375a43fb11da4234630
  | 7, 29 => 0xafd5efccafc943a9afb7d47aafb5dacfaf552038af3a9976af368f00aedd696eaeb8f7e5aeb3d847aeacd1bbae9de2b5ae977babae8e3c58ae7a07f8ae5de573ae49084eae3e64cfae3d2a08ae33e8a5ae29e95dadf72673adf473f8adcd7a96ad8ef0bcad4fc582ad4fb26fad2bb445ad1aed5fad13ee5aad09eef0acf4fbe3acf2e6cbacebc603acc1cb79acbab3a3acb391a9aca5b365ac584a90ac40fbe5ac3db7aeac29b1bdac046f2aabdbb680aba54841ab9c9261ab949502ab7c81dcab7b4d7eab40f18dab377bdcab28cf69ab1b5957ab0dea2baae5143aaab8de38aaaaab15aa844201aa6547cdaa452991aa29db81aa076f32aa0163e3a9925c3d
  | 7, 30 => 0xb533f09fb52bb7ccb50d9741b4e69d69b4b08363b49aea04b4886f83b46b6fb3b4265a72b41a3a6cb40748eeb40181b5b3fa7eaeb3e1ff2eb3e0afddb3c5725fb3c321c3b3c24a54b36c0fb2b3686ebfb3685359b3510a55b34fb490b34254f7b3246ad4b3215fadb320141eb31eddebb2dfd59fb2cdb6f1b2a359d7b29f6498b29a7387b299699db28f99edb275c1e6b262326eb23ccd8fb1d56b86b1a60bb1b1a29070b194a214b188c982b18896bbb1838f47b177d426b16c7579b15bb1a1b158ad0fb1514e89b1498684b146b474b11b3480b10a3f49b106867fb0ec7e09b0e9a2f8b0b491bdb08c3973b03b1c5fb0161ee7b0040039aff56afdafdef203
  | 7, 31 => 0xbad76d08bacbe1e1ba9c640eba84cee3ba76fbfcba506113ba4b124dba3f7614ba301858ba242f9eb9f6f76eb9e99debb9e14439b9d597adb9d35b83b9a82248b985498cb97b98a3b96ffa0db96af156b9645222b95f3635b959c6a4b94d0b18b9223513b8e8478ab8b97ddfb8b4c543b8b38436b8997bc3b88af7c5b857eb1fb82ebfcdb8110090b80431b8b7f96484b7d97460b7bd51dbb7a8f6efb7a54ad1b79152dcb7869644b7630317b758a4ccb749d50ab73c8247b7140429b6c4cb7db6c4937ab66db2f5b6616a07b645a547b63e8ff7b6358400b62e928bb62d6df1b6231270b5faab07b5ac1927b59cf503b59b2efdb5902909b578c91ab54a1540
  | 7, 32 => 0xbfd7c0cbbfc0d66fbfb20700bfb0bb14bfaac7d0bfa0dae1bf9058febf6161c8bf5d6ce4bf449ec5bf4006dbbf1f9e0abf1f539ebf0f8534bf05fbe2befb92b4bef99761bee9f73abea165c7be694521be4f6145be4929dbbe3bf042be390894be32171fbe274891be25cf4ebe1ce60fbe1300c5be09c73bbdfd3d9fbda51ae4bda123c0bd8f3857bd858c02bd7b9c44bd5c6ceabd569d44bd40c60fbd32bfa4bcf03cf9bcc92f26bc9e6e98bc878051bc79815cbc52d1c2bc4343efbc1d1430bc0d6797bbf9ab81bbef6df1bbec788ebbc6c2c6bbbf3c0ebb7faa1fbb717984bb6bf353bb5f66ffbb4fd0cebb35131dbb151e4fbb0bfe56bae435a9bae21233
  | 7, 33 => 0xc543cef9c53be89dc52d6e65c524134fc4ff94fdc4f3c18dc4f17c22c4cca2acc4b98e87c4745e94c46e2e25c46d4402c46ba281c45b15b3c3ec9935c3c143e6c3ba0aa7c3ae24d5c3970a15c3967887c38f6dd8c360deafc3583e79c3559500c3535562c34a4f0dc33155b1c33121ebc32ceaeac3101f35c30f82eac2e7ba3dc2cf6675c27a1d96c24e96e1c240e07dc23ae89fc23ae845c1ed227fc1da26f6c1ccf96bc1b1a64ec1a1f633c18d7171c18ac36bc17f1d37c170d21ac14d2833c12b7615c124aa0ac10c93d2c1052965c0e86e36c0e7a473c0e46e0dc0ad9bb0c0ad703fc0a7fd53c080ddd2c06606e6c053e838c0324461c02871dec0033078
  | 7, 34 => 0xcb275507cb18b7c0caf0bcf8cae7dc61cadbe063cac05273cabe2c2bca705814ca546425ca4f6eeeca451992ca2828fbca1ff028c9f3d846c9ccce99c9cac9d7c9c45eccc98e47ffc987d8fbc987d658c96fe6b4c95e3942c942ce76c93615f1c931e257c92efaa9c901db04c8cf0682c8cbd01cc8c9026fc8c6b35cc8b0f4d3c88f5f62c8253dc6c8122111c7fcf8d3c7db80e1c7b58e37c7ae30dcc76e594cc7482359c7309714c72a8082c722d832c722c4afc71fc81ac7147b79c708d5a6c707f8fbc6f2c7afc6b06b64c69e7be3c6936dd8c677c7a3c650352ac62acd25c62abf24c6235251c6206aa3c6033fdbc5dabd02c5a89f78c5825014c57ee171
  | 7, 35 => 0xd2098388d208a9ccd1c7e360d1b1315ad19eb390d17283b7d16db9b8d16ca0bed11949b6d10ff778d0eed897d0d31777d0b92cb0d0b2fbe9d06a875ed008a737cfed2907cfaf809ccfa7a9c5cf73c5f6cf548207cf2e0516cf152f4ace8a9911ce8368cace5f29b2ce5d270ece43ae61ce317d5ace2747c6ce1ce070ce137925cdefb0f9cdee8926cdc8ba32cd93f8ddcd43454dcd3ae17acd3787ddcd359d45cd2b608ecd2585cccd197cd1cd0b36cdccffafb3ccc6d68bccc52a17cca0f096cc9f60b3cc67d89bcc66936bcc5e9a47cc3c99e2cc3c7c97cbf755d0cbf16a55cbf01dc9cbdd9688cbda6022cba4339dcb9def68cb7d8f0bcb5012d4cb4f5e73
  | 7, 36 => 0xd68c64d4d6827ea1d67efbc7d6701066d660aba2d64732f5d644891dd6279e91d61f368cd616fdb9d616616dd5fe0fffd5f60309d5e245bed5d51448d5a576d8d59fc158d59f0174d57fac65d571cd3ad5443201d5220327d51f7162d51b0240d4fef663d4f171c4d4cbda4fd4b5a9d7d4ada4aed48c570fd466f399d4502960d43ec294d43d5fdad43a869fd41e742ed41890d1d4073597d3ff0dd7d3fcff7dd3eac63ed3d3e2c2d3c51035d3c17487d38ef467d384b116d3798741d36f2b91d35f5289d31fcf2ad30c0f25d30500dbd2d53f1ed2b65212d2a58e3ad28da698d257e8b9d257bb66d252baa2d23889ebd234cc71d22ce2b8d22718d9d21f9782
  | 7, 37 => 0xdc733d9ddc638a74dc21e8aedc190e34dc06615adbebff0fdbe12258dbb727cedb72b025db5ebb5fdb48e004db38506adb36583adb27b5cbdb08856fdacbcc35dabcacbbdaafbd94daa212fcda868036da803c01da7508a7da4e3c2ad9e0ee8ed9b29c82d984ba31d976084bd95bb36bd91a05bad9137c0cd8ed43cdd8d69c0bd8d63aa6d8bf10e2d8bbc538d8b20ce6d89a5df8d88137bcd871e3f2d8697810d8316a54d825c4b2d809fbf4d7f80d61d7e72b1dd7e2a853d7dd9946d7d7b214d7c8ad1bd7809995d76dd3b0d74112a8d73f0427d734ab98d730eb34d71460e3d7120befd6fbf4abd6f560b4d6ebfbb9d6e7a459d6d828a2d6b7954cd69896cd
  | 7, 38 => 0xe23f74c0e23704bde216bc02e203a75be1e4d452e1e47322e1c8509de1b9431ae18ec5f2e11a875be0f9e26ae0b9caaae05121e7e0279900e017b384e0156377e010dfbae00d26c1e00a998bdfd018bfdfb96348df99d6a4df6e211fdf5c7fb8df47a5a2df38302cdf3078b4df2874b7df03824fdf01c6fbdef2f70ddeeb28eddeb9fbbcdeab3724de9849e3de9060d1de7fa84dde665dd6de4dbcd2de49630fde480db1de41b497de3eec65de3b6f58de251063de020722de004be1ddde2f58dddb82e6ddd77731dda28608dd8cd8e7dd864f99dd82a33bdd580b4fdd2587bbdd22f5f6dd193586dd190d68dd06e3d7dd06d371dcd300c9dc8c6496dc7a461a
  | 7, 39 => 0xe7001d28e6e489dbe69551c9e67c845ee645392be6343ff9e6341ff9e6318b73e630c51ee62b425de626c786e60feb89e60d4725e60ba14fe5f2c308e5eb41ede5e1b3ece54ede62e54da7b3e54da510e5465ba0e529538ce51c91fce51820dde50d18f3e50cd6afe50bc1f0e50ae1dce50a5805e4ddfc46e4d6e0a3e4c791c3e4aea01ae4a63fcce4966ad9e46f7636e437d42de4326a25e4052d0ee3c78bf5e3a5dfb8e393ae03e38f2d78e381f648e36cb144e35d0570e356b114e32f3b3ce31bb6c7e31208eae30df211e307b181e2d452cfe2d0f16ee2c8a1c0e2ba2073e2b50a36e2a13387e29557f5e2913956e28a04cae283c095e27552aee2719236
  | 7, 40 => 0xec20b13cec0e5227ebec8f1debdaeb21ebc72650eba52384eb9e1ad9eb9e1840eb9304d6eb883869eb7e1f2aeb768f87eb7035d8eb584f55eb49207aeb222eefeb1b88f2eb1614baeaddda93ead47602ead3dda5eacca4d1eac36ef1eab44034eaafa4b9eaa78c21ea997467ea8b3a97ea5edef2ea59e197ea20e6d9e9f04b37e9ed8871e9e08265e9cbd531e9c3c2e1e9b84d21e9a0ee09e987797ce985868ae9840b59e9719d1ee964c3aee95e1494e95775c4e94b3002e93f5524e91ed803e8f39748e8c7fbc5e8bab8e2e881f5cbe87cb960e8538ae5e84b73e1e8336057e818e80be7e40de4e7baf5ffe79d5b38e774765be75621b1e7364468e72b167b
  | 7, 41 => 0xf1de31ecf1bbfcddf1bb55b5f17b4c7bf165d328f1195156f1153c05f1136c38f0faafcef0e4d49bf0c49457f0be3d76f0857a5ff07b02c5f06a7954f06957daf05ab396f04f03a7efcc536eefa703a7ef9c31e1ef95be8def7db586ef7ab892ef6b2279ef341603ef335fc1ef2ef44eef2e9b0feefb1f23eecbebeaeead141bee803053ee2d6990ee2c4487ee2bf35aee216c91ee13701dee12c54dee10cbb9ee0e2995edd63798ed90dda1ed8d83bded564a06ed531e88ed105b43ed00522aecf958ccecf6989eecf31a6becdab5d9ecda6537eccd7a93ec99ef6dec8da1dbec7a169cec72facaec724ad7ec4ae460ec4713e2ec3e49e4ec3b58c1ec28e3f4
  | 7, 42 => 0xf6af0441f6a34e17f68f2ba7f68a4761f6782e31f66671a5f640fef9f6404bcef62f77eef61f6178f6182104f61649e1f60d4914f6045146f5ece40cf5e05daef59f4fabf5611b7ef542c7dcf541ce0bf52de445f517e2e5f50ca84ff4fa1d32f4e0badbf4cc96aaf4c930adf4b303e2f4a423e9f48ea279f488d54ef42435d0f41c0488f3f82decf3ede294f3c24d30f3ae7779f3a8a818f396896af3892a6cf383c215f377e7e0f3733036f367d1f7f352ae9ff3507208f30990fef3031826f2f55546f2d760a2f2d4a8c9f2d2b8d4f2d02965f2cfac70f2b92298f2b4b585f2abe031f26c7b8af25261f5f23f930ef21bf636f2091ed0f1e406f9f1e29650
  | 7, 43 => 0xfddd6bbcfdcbce57fdc7bfbdfda6a532fda28674fd676c26fd03f230fcd4c3e5fcbdfd78fc8bca0cfc672583fc1f4ed7fbdaa587fbc7748afbc1bc8dfbbcb1d0fb97cb86fb88fb78fb8746a9fb7b6c74fb71c623fb6b81eefb6b568bfb5a9245fb53f69cfb50f6a5fb3e6e67fb2e4632faecaee7faccba93fab83a19fa9321d7fa59d27efa4e962df966a265f964d1c6f95815e4f955981ff9534468f90d2e07f8ff74ddf8b9bb21f8abf666f8973bb2f8961f61f87cc516f86cdc6ef848f742f821a1bdf81ff185f8037aa5f7f54a0af7c46fa3f7bd9af9f7a99bfff79c03faf78e65b6f7813a1af760f6a9f7239106f6fb34a4f6f4507cf6d0dd36f6c05a35
  | 7, 44 => 0xffff0634fffea3a6ff86098aff7d1322ff6c9957ff640b3dff3d1588ff2cfa84ff1f3eceff123350ff0402b5feff5658fec97545fea4321afea365bffe9066eafe8ab026fe7e7e7afe69f639fe5b2822fe24198cfdeaed64fde5287d
  | 8, 0 => 0x111d5c611106cdc71101c9f510dfc44d10af5719109989db108a262d0f88aeee0f310df40ed133ec0eb2ba8a0e532e160de1f81f0db6ae630d359d660d31a8270cf6d6570cda57470cd4669f0cd29d6b0cc838990cc3448b0c9500f20c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b203b970b15b6280af1fed60a4a180909efeca509c8d28f08719fb808165c680790ca2a07852a5a07695452075d3abb07540f0806d33f7406940e550626d89105a02dba059994e104be9b5d0499b2c10426a5410402104d03edab4903e5727603490f6b0346c6ec0327c54502f5fddb02c7e1c6020fff7e019bcd0d01737d88011dc73700f26ece00851c91002f4827
  | 8, 1 => 0x244d7067241a19e7240356ad23bebf2123937e852358f6eb2238b79e2232fccd2205790021f40ce021d460ea21b44742214b274120bd10b41e21c84f1e08fcca1dbf2e791d43fbd41d3ebfa81d291e511d22f2e51d0c61251cc1ea541c7f660e1c1160c61b9b06e31ad3e37a1ac982de1a52295d1a51558f19edd2a919959b0d1983ef5b196939d2194eea6e1917953718ed5c0818b98c20186b8f5c17c2485d17c02815179ba568178028051741648716c885cc1681b180167ebc1d161ad833155b0707147be17a147387c814445611140ddc3213ec0a3313b478a21373217a133606d9131d3b5412d88d1712b53745126ac74e122bc8a911f546a6117fcfcb
  | 8, 2 => 0x3922a4603889bf72386dc6753860df7e380b1a5e37fc88ca36cd5a4a36aa1577368f6cac368987d23661bf2536496b5d35db239335c89bc935895b0435672767352b3a5934f9221f33e83ed833dbc03533c0c90033ac494933833edf333adb5732ba0bc3327c9e7a3265f7993263f9b831c32ec331ac1c0730b17a1b30797d6f3069bd2d301873802f21b87a2f1583e82ee5f83b2dbb214e2d7c3bfb2d6782ad2ce9fef52cd93b1d2b7a0cc62b5379482b384c952ad82ba32ad2a9b42a5066c529db6eef29ac83962974afef2900b4f728707047280d857f27d93e0027a4a97827928aca268e2ccc25e008592563fe1925029ba324f1d90e24c4815c24ba3ed6
  | 8, 3 => 0x4def43ed4d2f3c8a4d2e4be94cfebf194cf00d334c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b43cfa04b0d465449dfd61949dab08a49c137dd4937a4af490e14d748be36e9482cc71147e5621747aec13b479295b946d9577146cd9c50465f78f8464f440645d1eda1455fb1d04541e848452bb7f6449d41de4433319843cc419643cb072843a4cbbe438a0115436b49e542ed440f42de074342a809fe41cd32dd41a234a6414c6349411da5b740f62fdf40b9cff8409e34a4408d44063ff1a89f3fd89f2f3f6a22b13eca17bc3e22f7d83d88f5423d0bb5b13d084ce73c8ae61d3c2af9bb3c05e1c63b8c25f93b6b92a33a4a87f939a4d20d392a1219
  | 8, 4 => 0x611f665760f5b64260bf4dc96091d258608a602b60546a1f604bbc7e6013f4555fecffb25fb55da95f6ce3e65eec2d245eea3ac05ebd6c475e4e7aea5e471a635d45da195c6c86d75c5597f65c0fa18f5bcd8fcd5b92ecf35b1760205a9a336259bf3e135975055f595bb8d4589696e458871ddb58845ced58652e3d56cdce4e56c6698056a65876563d6c9d563a36375619d07f560409b255fdc57d555e780a552f3dc75514da2a53fc1e2653fb90b353e9ff78538ed0be532b31af5310cae852c6dafb52b2351452652dd552377d0751c2129951bfab7251529dc45123e0195111b38450c1bb7d509f8ca3509cfade4fed6a864fc5f4ae4eecb50d4e828a57
  | 8, 5 => 0x7437449d73f742fa73be14ec73b74bd973a4843a739f2b3971e3fb2171801e4470e422b070227bd6700149d46fef2b266f014b916ef5715c6ee55b736ecdfb846ea16f056e3ca8b56e323f016e05b5cd6d42739e6d16df326cd46e566c96dad26c8cdfa26c7692176bf88c416bf5ec266bf2d3266bee9c076be6e1566be3cd786bd02c766b3d020a6afb3f026a314b0769a97cd66999900369904ec96952e2d9690b8184690b0d396874221a67e36ec2679e3ab86722ad006716b47367108e52664a2e4d6640f86d6616fde36608c413655e0be1655be55d64ede0156438425e63ff7f4763e033f763e020e463ce023662a89ff7621b7fc5618d750561318505
  | 8, 6 => 0x868acfaf861b4d85861a5c8185db428985b3ccb1859d96c68513d73f84fccbd184d2c17584d0ab2d84689b4d84135e9584013fe783b31a7d836cb1a6836a9b7e83490ab08319913682fc9636824f20f6824ebd7681a2fbbd817a7030816c4ed8813745fe8130b34b8128f3f380b18522804dee4d80067e947fbb0c1d7f82a65d7f1e4fa97e2a903d7dd7bdf57dc3c7c37db0481d7d57e2b57c3a52057b9abeb87b901b097b7c8fb07af98ef17ac297f57a7938dc7a51c30479fc07f67985c0977937382479200ff078e4f5a2779b444e76e1ad9c76cf8eee76b73a4776abcfae7673e45e764401fc76374ac775b7bbb0759045d87584e273752fd481751d0c7d
  | 8, 7 => 0x95f9626495cb9afe95c8700795b97c50958aec4594ea215094e3c1b294dbd1b49452b81d9406f9df93a06ffc93080b4c9301e1e192e1305c92427637923c767591ffdd07917f8e9791505196913e368f911bcb6190dec3a290c13cd39097011990943691902d5b0c900cc7b68faa1b9f8f95124e8f66a91b8f0252678ef731fc8ed4acb68ea1b5b78e3118c78d452c7b8d44af8b8d29a2818cb80d3c8cac4f718c7501948c53b6888c27a7848c1ee6088c0b847c8bfac0a48be8a1f68b9a7c8c8b3625d88b1d15ca8ac1d3288a3f96dd8a361f8589bfb9c889941c66895dd9a18910560288c8f86088c3fb858899f1fd881c49d687a84624877f470c86ac8c48
  | 8, 8 => 0xa5937c4ea558841ea54e664ba4c9dd97a4c92733a451de4ea42a80b8a429100fa404d723a3d3d878a304b735a2729855a26835d3a203df1fa184c90da0bdc985a08ce91fa05927dda04f7c21a039bc45a022680c9f574e1a9ec303e29e9b8e0a9e34edaf9df24a1a9deb9d439de491ff9dd97e959dc6e8679d3b975e9cf9c3bc9cee05e09c4dfd449c26fc249c0a3ca09bed4a379bea8a5f9bce994c9bca85189b94a72a9b87d20b9b237b579b0e75849b0132a19a8d182a9a80d3c49a7af97c999e3acc99661cd8991cda3d98e639c898c8770b98a7fe4397a2ad8897941ecf9790a9e0977c745d97181da996f519d996bc0ec5966e67f096608734960bbbd9
  | 8, 9 => 0xbb5f66ffbb553d6fbab4727aba8fd8e1ba7a062eba11faf3b9fc0058b96ac126b9653685b940c30cb8db3bf4b8b93da7b806c79fb7acf0edb7794bf6b750509fb71cf227b6c414e4b6b375dab5e0fc76b535655eb492f31bb41a71fab399a266b2a876d2b1f1f8aeb19e29acb1846315b158ad0fb14a7c74b0e39820b0b62913b0b06ff8b0316723afabcd08af359018af1d0a4eaef48215ae35ed45ae08364cadb8d1c0ad70b361ad1f9a1cacd99b96ac584a90aba98afbaba7945fab7128a0aaea7c7eaabb0592aa70fe3da99d0106a9536d8da8fc3611a8aceb64a888922ba8211e54a7de7870a7787976a6ea9da8a64e8b36a5ef21d7a5dd0329a5c5513d
  | 8, 10 => 0xcf54f589cee4c42bcedaf033ceca0d03ceb7c1d8ce904c00ce63f497cd93f8ddcd79adfbcd52d7cdcad7f953cacb121cca94fea2ca93785dca8c625dca5b3b4dca1e5d15c9ad816cc9983151c98e47ffc972257ac90dcec6c8f91191c88323f1c87c4895c82a4e78c7fd48dcc7abb727c66c1ee5c629c73fc613a061c5af49adc58557c3c4cca2acc33bcbb0c3101f35c2d474bfc242cba7c2157f87c18ac36bc1522335c11b76cfc0edcc81c0c29e03c088584ac026c9e4c02126d4c016ba9bbfb0bb14bf942fc8bf75efa6bed6e330bec4c482bea1bb17be2c3e52bd95ab3dbd880469bd4946fdbd15572dbd124211bcc844cbbc64b401bbec788ebb7faa1f
  | 8, 11 => 0xe3cc9162e3bfbaace286305de2760958e268fe58e2182b15e1f09bdde1edd638e1120fd1e07b3ab3e010dfbadfcb65f5df5c7d15df0b1436deae0fc1de2570bcddb2f137dd44ebefdc851221dc06615adbff73e2dbe0235adbcf7b96db747efcdb2c04c2dafd40e0dae1e332dabcacbbdab6ff36da70651bda025fd3d99ad6ebd982c8fbd963f390d916e5cfd848c9e2d80e38fad7cf11d9d7c3a15ed7c1c93cd753c3f4d749a837d6d37c15d69e5019d676da41d6363344d5be2d13d58f793dd544585fd53a39dcd4c65289d3f99519d35f5289d2b37aa2d2a1a93cd277431ed271ba71d1c37e0ed175aa0ed111535ad0bc3a17cff609b7cf931936cf7791e2
  | 8, 12 => 0xfbcfa734fbadfa39fb3c38d9fabb6945f98cef47f8efc2edf87f3071f779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f5b49804f5944dbbf4ed8e48f4da989ff46969daf42e45c1f3c7c4c5f39ec08ff36e4cfcf2084b3af1af9c79f0715766f071128bf05ab396ef2e9b0feecba126eeb98278ee9a4055edacebaced71f1d3ed6bfb6ded6973f8ed070007ed03ec8becc677f9ec9f0221ec61777fec4713e2ebf3dd49ebeba476ebe13684eb5881baeacf38b1eace13c6eac36ef1eaac3b0bea5d6b67e9f914b3e95ac8b5e8f3ed30e8a9e5dbe78c552be76e1fb8e72b167be6c3db03e6918e0be68136c5e62388c3e5856fa9e50d18f3e45de151e4386609
  | 8, 13 => 0xfffdfc59ff652815feceb7ccfebb539efe96364ffe5a0e72fcd4c3e5fbd97b37
  | 9, 0 => 0xfe971ab2f9554771f92dd199c68acfd0c43bc065c0a94172ba47a138a0e187959437159c8ff96af68f8b65ae8302b3d669904ec962a89ff74e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100c40a00000d02148140000100071028000021040205000000801c40a0046041210c00006a882421838004135484300002320b08260800000410288100000188051028009405841304001320b08260800000414208100000004071028000000084105001302081c608001050c210c00006c82c2098200000210c0205000008418240a0006914104c100000082421008011405841304000828a192608000004121081d2a8c1922020300000000000030008264a106080000084104804000008242101104d543084400
  | 1 => 0x800502460c0010484038c0000001282090200000410812050000020992408001000e048c18006c08242180000412101230000000688144040000050038814004082805183001802140a306000004298840a000008010081400001080310280000000000080003420814608001040a038c1230ca10a072030000034402205000004880c40a000004000881400c010a091830004102812304000006010040a00000840388140000210629028001a10412304000004000c40a00000500288140000180011028000034081205
  | 2 => 0x1aa861086000000080008814006a28042983000000400a205000006210040a0025494104c10004202c209800019510002306002002001c60c00000c4008814008c280429830001a250413040031820908600000000602881400ca08205182000000000000a001a80b0826080026440048c18006a88242180000002100220500130208246080040140214c18000001407102801181040a3040000042082404000008410481c006c082051820011910484300000342081c60800000002004140000000208810000000002105
  | 3 => 0x2286a0826080006915104c11b28a02c42a0300194104123040008284a106080030040048c18008c12a209820000000000005000800102460c0000090100814000000005082800c050085306000002099040800000d101881400c010a011830011835441304001b02082460800000c421081400000a201102800410588530400102a010a60c0063115104c10000008005102800002400e202001aa8401460800104d5210c1c008a12820982000003000a205001b04a88260800000910088140040080091830011545041304
  | 4 => 0xe0046416214c18000000405103000004540e20000000050244080000115104810000000062082800580280e306001b0a010a60c0046041038c10004a90001183001082500e304003282081c608000001610481000c010a071830000032508204000820702460800000002144140000000208848011450085306000002800440a00620d5104c100000000420810000004006205003108a88260800000d0104814006c882421800000024041205001a84a08260800000d0008814008a99005182000000080a205
  | 5 => 0x8a99240000000000284100000210051020000010412204000006480c40000000c9038800000018a621028001a2140e306000008a08240800000810088140000082051028000035041204000000008220e000000e0488100000000648810000002812200000004280440c00000001004140000082421000000032412200000000501c4080000041430800000002c2090000000410c1205000000000000000460c9018c18000000c09100000d821402306000000001420400000812008180000218421000000000006105
  | 6 => 0x8401c40800460c9100c18000301c091830000032012204000008a80440c000000000003800001aa42103801094200e306000004000440c00000414348100000218031000000000006102000006a80440c00000020388180084a10201830000035081206000000000000400000003104080000082091000000205885306000008a814408000004110081400000002088080000210122000030a8401c60c000000003840800000826290000000324c5200000000301440800000000000100000200011030000030002206
  | 7 => 0x30a8400460c00000060388140000000848838004151508304001b04281460c0056085304c180000100071030000000000001002286a10a60c000009500881800001aa051020001a25440306003284281c60c0036085048c18002090a071820005905901306000000918040a00000c020081800000006008280000450c9204000000702440c00460c9008c18000018a42102800001040e204000006a02440000000c00188140000190051020010942002306000002a192400000011420481800000000708280000000c8102
  | 8 => 0x2080c40a00000c5038800000000000005800000500a206002320b10260c0006885048c18008c82c64983000001040e205000006282440000001141048000001014091830000050085206000006a90840000450d4204c18002c82c609830000025012204000000000001200000000284040000182601028000000108104000008a1924000046085038c180084a10031830000203812306000000001420e000000021040400000004208380000104c92000000086014400000280e048c18000002c64900000003040a205
  | 9 => 0xc0026440038c18000021284102000001000e205001b20b10a60c00000d5104810002090a09182000005250c200000006a082400000180a048c18008c10a01183000020280e3060010a0102460c0031514214c18000000000006801954204030600000001182040000000120408004281c091830000015402206000008a09a400001000a038c180000000648800000010509204000000102440c0046081038c180000080071030004143484300000140b10a60c0035514214c18000018a05102800004350c200
  | 10 => 0x34a2a1060c0000145324800006a02c42983000000180e200001b0a090a60c000014c104800000012003102800002141220600000648824000036081048c180000080091030000032406205001b04a88060c000000010441400ca00c05183000060280e306000006481c40a00000c1018814000001c03100000850080e306000008a8824000065085048c18000002420102800003040e205003286482460c0000041300814000000060882800412140a304000004002440c0000000000030000001409103000001040e200
  | 11 => 0x10a0101460c00000412008140000000620808000020412206000006288240000000950188000000102601030000010402205000004a01c4080046095100c18004c8800518300000450c5200000004201c40000000810188140000000030808015821501306000000501c40000000c11008140000102071028009532440306000000001c202000010832081000428140718300000310062050010a4a082608000010020081800001920510000000300402050010a8a08260800000852008180000200071030000015480206
  | 12 => 0x98204000009510481000001aa20900000001000a206003284082460c0036081028c180000128091000000010002206000000000c20e0036416204c180000182401028000000012107000000b21040800000c100881400ca102071830000021481206000000010220a00214d4104c1000001022010280000300122060010a0b082608000000e0488000020a284298200000000c9105000004098040a000014c4248100000102801030009542040306000000018a20a0016416204c18000000064082000002040a206
  | 13 => 0x2122080000006038818000000020880000000010d100000000018a2000000000324410000021003103000002040e2060000042a0240c0000109018818000010a07103000003240a206000006282440c00000000484000000192829000000043440206000000021a20800000004304000000000090820000000006100000008a10a4080000000028400000028284103000004140e206000000001c2000000000038410006a10a409830018c45485306000826a10a6080000085018814000010a071028011405885306
  | 14 => 0x8681440c000000032441c000019284103000000000000f000000019020200000d5420818000022a409030000000100106000008682440c0000114324818000008242902000000180a2060000042a1a40c0000115214818000022a649030000001812204000008a10a40c0000000414400000002c629030000042040206000006a10a40c0000109100818000000001083000003140a206000004281440c0000095100818000002c42903000000004110400000001082000000000424400000000c09103000000280e206
  | 15 => 0x8081c40c0000000434404000021a0110300000454c1206000006081440c0000000300418000021003102000003240220600000002182020000054028818000020a0510300000058c1206000000021a20e0000000134400000020a091030000030412206000000301c40800000002004180000000090808000035085204000006a90a40c0000105038810000028a84103000000000a106000008400440c00000c5214818000021a0310200000058812060000084a1040c000014121481800002100710300000214c9206
  | 16 => 0x6480c4080000101028818000010a09102000000008110600000002082020000115314818000020209103000002500e200000000001c20c0000041434800000021a4210000000324122060000000210202000010d0288000000000070838000005905206000006488040c000010d018818000002c64903000004140a204000006281440800000c9018818000010a6090300000414122040000062824408000010d028810000021a031000000041485206000004281c4080000016404818000021a09102000000590d206
  | 17 => 0xc9106000000020a20800000000184180000000840830000000006104000000018a2080000000214410000000062883000000010d106000000008020c00000003044180000000828830000000101106000000021220c0000000214418000021264900000004140e200000008480c4080000109038800000020a09100000004240e204000006481440800001090488000000192091020000042402206000006a90240c0000000048418000021207103000002140a204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10000040300400004000080100000
  | 5, 0 => 0x541b0601a0241906017058150500204c12044090400403c0e0340c02c010040a024090200701805
  | 5, 1 => 0xc81a068310c02f068160b82d0b02b0a8130a4280680909c260942408c1a088210801f078090741c
  | 5, 2 => 0x108010bc410ac2701840038090fc3e0842c0143d0041b0f03b0e8390e0060d8370d835004340cc18
  | 5, 3 => 0x15053004511483c1441c1404f0184e134160244c12c4a1244811c010c80c0000e11845110430b02a
  | 5, 4 => 0x1640918439180280dc5f004590e4531785d170090044716c5a1645800457068180e40d158550602c
  | 5, 5 => 0x1586d1b05e0046b1a85c048301a43e1881e1a0670040419865190520f86304c1a004621243804001
  | 5, 6 => 0x2401004741901a060451cc591b80e00472058711c048004010bc011886f16c0913001134011b824
  | 5, 7 => 0x43e1f0061347b06043068010047a1e4021b4471e009198391a439188091dc2e1d809150511d46d
  | 5, 8 => 0x88820082502481004170508016416004371b4011fc15078091f87d0200717c040046814c3900467
  | 5, 9 => 0x2348c0e42f0243c0048b05c010688a2240916c8821c180044616c5f1608621484158720248315801
  | 5, 10 => 0xbc0124459098010b876004382204309051004591a0901e08f054040041e0040e20045164580048e
  | 5, 11 => 0x970f49600433248010042321001254200341f0e01d118010e8940444f24c9217c0b0c466
  | 6, 0 => 0x2a0a72981a2949225872010a428c891401609ca2284a027c2c2781a2749c26c9a104992605206810
  | 6, 1 => 0xe43d2c4990782c2c0ab148410780e2bc412b8920b0a00f0010a8ad2b0410c4152acaa04010248a9
  | 6, 2 => 0x2f4bc2ecba2acb9010b410039054b81700f2b40d0acb70c8152d8392d4182d0042cc0a2c84110415
  | 6, 3 => 0x3083b2c4391d4ca1e0c90789b320c7004c6004bc24815314a904cc430c012dcc23044128cc02fcbe
  | 6, 4 => 0x33cb72a4d3224502d0b2348410f43c058d104049104c31d4d0004cf2a0ce334cc32c26108c92ac88
  | 6, 5 => 0x33c123809837c310c4de3742529caf324dc3385036cda0f42c1d4d93609f35cd6104c9354a026cd4
  | 6, 6 => 0xe88e3981004ce53703e280c1264ae190c90a050390b035c9928c901484138cab1484902478388e1
  | 6, 7 => 0xdc101e0100181a264c82b416318ee2aced3b0413ac923a8df3a426148e800440280522ece7210cc
  | 6, 8 => 0xc4db104882d0c7054e8104d7108f2040cd178e1310041a4f43cce534c5c3c8b333cad3c49b3c0ef
  | 6, 9 => 0x3fcfe2ccfd17850280093f0fb3e83317006100523e4ae39089104253e001318f73d8c33d431124cf
  | 6, 10 => 0x3f810004501d4a01e10707c01418ad05841108503b041414f5318b7410ea40c5240901188f5400ad
  | 6, 11 => 0x434aa3190c2b43d1042328092318504181042c413f86442909384c9408a105862380cf420a02b8fe
  | 6, 12 => 0x44c3b2b115124a0164c9451134484326cff2b4a6178c20551133d100405943c5c438752b459010f6
  | 6, 13 => 0x2b4224651837d171203642ca024878265161a4981884942c9b418c627c153bc64388a0345013b441
  | 6, 14 => 0x1a492148622b8410991630d1d094e5340ef0043a248092e904188a00591c2f11b4684112cde1b48e
  | 6, 15 => 0x49d264943d4582b490ed48c410186d040e11452224822058f52b5214811f478df3549b3a0102b4e1
  | 6, 16 => 0x4c0a0420c63852f098314b801380781e12d104c04b0920e0161912b3c92a2f8864a4ab3952815015
  | 6, 17 => 0x1689e3249d1e0a30ac993f80e02d16459322803344c013cc1047531375164b10a2642b33812104b2
  | 6, 18 => 0x4d24d83a024e832475324ab281354d069280d30d8311e0624b8bb3a0091b4ef2b9330d8fe220d6
  | 6, 19 => 0x4e93910075398a34406d0d8104e09b3aca04dccd1489907ca03f8013d460308401b4fe2809902492
  | 6, 20 => 0x10942380aa31141215401e0c61e0c40593f2f0233a0414f93d0fcc04b13c0404104841281084ecc6
  | 6, 21 => 0x2394934c165214726546040365150b294882b8b34d5264d0ad0894433c2b18c7850cd440cad44099
  | 6, 22 => 0x33d3f384a352c2217c102e492058a3088a1018013d94a3d4781b4af1412f374980989f33c01194fe
  | 6, 23 => 0xf4b3098413280906844408a00980453c25124ca040222654e3e404018aa33c2b104b35354c29c10
  | 6, 24 => 0xad531e0a22802b3b4c2548e1098011d551200a00044e42c6a3d4b43087554106304c50e8b207831
  | 6, 25 => 0x1013c0e0e6561574ed562d0f24a90a554c90c42b398e528154148360ac06090b32642b3d4411050d
  | 6, 26 => 0xbc3644c41018a0394f65315e1bd5d33d5c56c4136d302815a0c4e3410d743c800c1592490c44cc6
  | 6, 27 => 0xf8882aca7308993ec9958484458bc108994dce6324e0004b128c703f9601d4363f95f308782b872
  | 6, 28 => 0x148012dcc9104bb2648942c09591491146c02499004981e14558d62524a9470892f0cf1e0504f036
  | 6, 29 => 0x5966409431e0ae4dc41338800f8992b0cf1488804010248a94b4df24840059370195a2b5650fc9b
  | 6, 30 => 0x1043d2f0cd5a4101e00102ce60542b2a4420810d5a04959d3e0049204114428d54a089328593d549
  | 6, 31 => 0x38418319165ac523954a3e16a2ec101e4a8328ac49ce8264bc004e12b1152e90d0053c33c41324d6
  | 6, 32 => 0x2805028cba07501024094347c0c0883856f364b333c165016e38cad4b0a01ed6d1a0e10ed384056c
  | 6, 33 => 0x4a00734841380d4080125c4751e001010bc018ed138cf2e89d0546e5c09902555524492b49245016
  | 6, 34 => 0x42c0932974338c9125644bc230690c454a05cca34f4ae5c8b7040a732c593180909408310c92f884
  | 6, 35 => 0x428df35101004525e13f4bcae26577210413800632cd410499571762b47f474b1059535d5403092d
  | 6, 36 => 0x2b5015f80b5f0400e5692b4b75f52c4ccb91492f5917c5eca0435032249905d7a1b88e5e4cb05814
  | 6, 37 => 0x2f0861b8cf14957284411b89c3840404472078d21e0c20109c5e8b21e0092f498324e04d883024ae
  | 6, 38 => 0x228c0079821e01b0743f2f8e521cbd2e48444c3d2a4751040902d012bd812a980104105fc412e4b9
  | 6, 39 => 0x544412dc412653d4cd8507c20004125901643984104a72dc754590b28072524781e18307d6a0441e
  | 6, 40 => 0x5dd8808ca007d6a319873b0a061823074c9384a3404781e039410ab3d4e15a075304172b01e1e042
  | 6, 41 => 0x1043d32478280bc2dce828d4a02d8b2e86e32d8a4dc3d4dc785fca309d6f08142418ed49cd342d89
  | 6, 42 => 0x264992b53d044ab265863dd8c1e0fe2381044c220f09208ccf380db324c5324f65b0780ec4135cf2
  | 6, 43 => 0xe0ec644b4104e1501900591c0e0412b8892cc3207cd7138ae63c40638895cd8d2c4041c8ad45801
  | 6, 44 => 0x58b108cee080d530878650c607ca3004380104123d1430d9364809218385681d2ac780f5371b841
  | 6, 45 => 0x380c92643e1b8780f072654501b8c20f8155d98506ccb2a13b104755d437474ad37d012e556580d4
  | 6, 46 => 0x664e02a4b73d84136c99660e74fced1b8780856b2b4bc2781e39c7565c3e350f660d960b8be21823
  | 6, 47 => 0x1c96b4b1713258809cc91d472024ad288410887204041054721002506cac2f0c949c992399a384b9
  | 6, 48 => 0x2f49f675770f4ba24c2c2744167009108ae1e02a2810b164495ec752b49f42d9b294211c81633c1e
  | 6, 49 => 0x548492b98f125a1060321e184680fe280ec2cca467c275c4cb31886468a06784113c78280ed224fe
  | 6, 50 => 0x28c062b8c940ccb4580d49cb13143112404280f60617706cad0409242c2c370893502a060092e452
  | 6, 51 => 0x384d8690062d030098cb149a32c872148c9238a0019a243ca80c88e1042107899338cf3d0063f822
  | 6, 52 => 0x264e02647527cf3694f74dcb7265084b03c
  | 7, 0 => 0x2d1ad430a32656b5ac926b1ab5d1aa6a58827da833ce84dc78308163acae5d0ad2f9a7264f8385a6
  | 7, 1 => 0x269b8555b73e0786d88e2c1a9281b56b5b4699b3265a76b5b227c9f27c786c4406c0e26bc9d555ae
  | 7, 2 => 0x709c0704a329cb02b8ed2c88e2bca0701bf49dbe6f4b0041bc49594385bb3acb0385ba265a76e571
  | 7, 3 => 0x71dad10499714e160c044a5c62edc5628c22f8fe38442430896c899651c42ec99309c33adc128078
  | 7, 4 => 0x3899c4a52772cbe2816f728c86f597724f872099104ed44d882f9bd2bc782ec75709af621901e16b
  | 7, 5 => 0x4a4c874c992acb233c9d3aca7419d2321d1740eb73d586b5ce734c57016f320be27dcc1d4ed38597
  | 7, 6 => 0x620be33501280c97593f2b8a769cf8754cd73c784a1aa701d433ce13a1ad335d449cf85bd5543089
  | 7, 7 => 0x264e15cca76c9d8384f82807549c9d238ac5cdd76bc922dccf5f1041e0751d5520f441335ad7049f
  | 7, 8 => 0x29d5e275dc67173430d52b983264ab76dcf768cf76430281ae700be385aa348af30dc5711bd2b8cf
  | 7, 9 => 0x501b2265d455499774e16f8e06b9c9264c633d4060dc36cdad3ac75281c4318784a4be404996d940
  | 7, 10 => 0x780c260c5069cf82e90f77dc95048e2dca06b4f869d806f5d672dae2bdb27508e439c51d516778ed
  | 7, 11 => 0x2f849701d1350b772db527dca1098349dc03518849d3f33cf8784781e1c34a4753e0a04a53f69c78
  | 7, 12 => 0x33cd2671454f5061e04078d0e2b19c2ace11009f71129495e2319ba718756f49933ccf33c756d5c8
  | 7, 13 => 0x6d58a0410b2750c385ab7a0c93252979ca9798a043ca038937794ae29dbd791ad3e033704cf1e1ce
  | 7, 14 => 0x505b541cc3281137a44227d8a3b092708cf33da61d5d6264c22bd581e0d22809f4a49d3894278c9d
  | 7, 15 => 0x7588e70581679c63851360dd473cf85550c1e0a51e1b244d062e907281297a8f83483d705ba2f8cf
  | 7, 16 => 0x3e1af6b4e14f4b46f5ac1d4c23e0e1385e36adc52bce273cc928cf8384301e1bb280495c5db38588
  | 7, 17 => 0x7b0ed3e0cf3e0a0431057ac301e1b2431e923929410af2c878281a628152309c7011b52f89f33dae
  | 7, 18 => 0x504a027d887b4cf3ad9c748e14115c6f8752f8a7265c1385a72cdc13b5056ecc67515c554b34113f
  | 7, 19 => 0x281291e0a02f030650403190c3b5e974dee2cca06b499314e156141148e11e1d4641553e0b340dad
  | 7, 20 => 0x3e1d2670e2280a06b5e641db54588e350506b1a76e8e14393f458cf548e16b1d0710be6bca06b9c6
  | 7, 21 => 0x28da87584260d9c704a128dcf4fdc01e15238529494ae33ce11e116750a3555ba281e97bd8870155
  | 7, 22 => 0x6c8ac2bca02bcf85147844cac2b8aa265f37c9d2384997c4162f10b101f04a4e127c416f4e12f8a0
  | 7, 23 => 0x309831e1bd554c92254242d83750a03e17c4dcf86e4cf670c6560f81e1ad4dcbe2b1f4275c578c9f
  | 7, 24 => 0x60ca07d8c2308412650c309cf265f56d4161e0753ac892f9ad42ca74ddc13e1bb6984227ce16d5d4
  | 7, 25 => 0x1e0f8041f07dd0e384a74dc991e0e1771d51e0df054a70edae69dc6104781049910145548c2620ba
  | 7, 26 => 0x5609b2807875040358a7384bb67092430cf10499439293859c33d80715cc1d47871db2698ba1d4be
  | 7, 27 => 0x7e5a87d8787e1ac38529389dc758785bc997d8ed505c6109c22f0401d50e1e0e12bcbe3ade36bde9
  | 7, 28 => 0x265256b5ac33cad040a727dfb140cf3aca0418784a47573c16384a0281c67e9ac384cf6b10c1e0be
  | 7, 29 => 0x71cf86a9cf3849f700ad71c9b4fce8384c96d49a505aa49c427f0c9384ad148a0384421e075758cf
  | 7, 30 => 0x1d4a01e0a049ce13f5286b89f4fdfe699453e1c678d73281fd3b4cf3849f430e00588e058be2813f
  | 7, 31 => 0x1d6021e0e1309f0238a0516012a4a0100a06ba00308be3e0f87bdf63ad40699ff33c891409f3e01e
  | 7, 32 => 0x3b099040e11e0a02dceb33cbe281c4750f82395533cc270ca04809f80ccf6f050238787592970c9d
  | 7, 33 => 0x741ac6fc8e104c5725c626527280d66f5a6248ed7a4cf1e0786b0b3458cf6b9bd2f0e129da6810c6
  | 7, 34 => 0x6409f280c569dfb42c8e266063488e81489430cf7549f314e873cbe33dc07e9a74a4a069c4233ceb
  | 7, 35 => 0x10a0560b473c990c1c7238c2700b73f8d43b59c6b4e1384cf49e07698a5385de6e9c5561cb29d81
  | 7, 36 => 0x5ac782b9e9431c9318c95adeb3e0c3749cf0409d6b4a073d3f629270f4b32f9a63e208698cf49c75
  | 7, 37 => 0x5609d82ccf7a4f81e20a431aa33ca7389e32641260dcf1e1e26e8494e9ad825bd308d54fdbe1e0d0
  | 7, 38 => 0xf4306f5ad830787189d1e0991d5b26a9c7041f61d4b7309c527c501e1b245db52f8a0771ad29daa
  | 7, 39 => 0x6220e60dad149837d8fe3e0751d583495af308417690c3e1cf5c5c11d581834e12c8d428171104a0
  | 7, 40 => 0x7b55833d8369c9b478b7100be29c753e1c14a49f70dc71e09f2bca01e1ba8420f2807870d0c2813f
  | 7, 41 => 0x280ab1d4cf6f4e21e0be280a94a478504122f87849ccf1e1e96c9ff6f4a0698cf70c500407828d97
  | 7, 42 => 0x1d4be7accf2f8c6621b0784a93e1bf621f13e0786d45063dbd041cf264a91d5c2750cf554e26e9ab
  | 7, 43 => 0x280e1385c733dcb33d88264ed27dcb319aa4a47569ca7555ac4a4e26a878824cf108a7308c21d611
  | 7, 44 => 0x2c0e86f594508cf241bc1d600670f8280cf6f0c26f8d00f5010f4c2280a769a122f8787389927db5
  | 7, 45 => 0x41c53b4be704d4699c3788eb6b8c93b5584861333ce1239ae2edaf33ca37d5be350a00c1e729d58
  | 7, 46 => 0x63d972bda62b8e173d25710cf6f4a040e1533db2755aa280754fc40850993e1b24e8c62f9c333c99
  | 7, 47 => 0x71dae1d49f7aca0384c223a17224be126161e0c26c9c72ccc8265a12e899104bc6f4cf6fc9f308c2
  | 7, 48 => 0x4389f69d0c4fdae4a44133cbf2b810309f128d6b4387875cd465155808cf335cf7150c3adc0480b9
  | 7, 49 => 0x651a7059af65c782c8e13e0a069929554f828099284f81d5c34a5ad310e1622186b44027ccf33db4
  | 7, 50 => 0x27ccf7b8a03192760c99148bc3acaa699bd69d71281b53e1ef2f9a66b9a20789910588384413f9e4
  | 7, 51 => 0x265d0282191d4507c0a05ace11e1cf430a72653827d066e1a62e5426b1f5225c649d0677cc9779a6
  | 7, 52 => 0x58783510f105aa86ce13ad2730a13280c96ca1a5aced431c72ac412810b280c96719729d29699b2
  | 7, 53 => 0x8089d7589f405b26b5ae8696b6adae650103e1b2650494320473dd6621cb87583238e11d61c6b4a7
  | 7, 54 => 0x1e1c54049b69cc3504a3879f84e1ce7edb9265d5318a0249a7078be100cf265016b5a6698a02b8be
  | 7, 55 => 0x2b9292f9971d4f86061f6b0991e1c328cf8281c01e078265cb3e1b21d4c2101b51e1b3040995c4be
  | 7, 56 => 0x6207563d0727da63853f6d4b46f55c27c7873d291e0df4950c505cb699ee675713e18838a2029e14
  | 7, 57 => 0x3509f389c13e129280d269c7872ccf225e0384c21d529731b228092780cf6f5d9430992f9ff35004
  | 7, 58 => 0x560b21d5a6701f9265291e10460dc5605ae1e152105cb28c9f225293420d2648e481a726478481c8
  | 7, 59 => 0x38475810ab6b49974d072f8104fd8f415c0280e17bcb4388b3104e16b0d2380cf78e184fdc2239b8
  | 7, 60 => 0x72594280782dce16ecb3380786f4cf705d438555701ce27c106b89973dbb6fc786aceb7da186b9a7
  | 7, 61 => 0x6c8cf6b9cb5ace11e0786b18888404740c945a1c1e09d6edc152dde1e0042816b6a889759ae69878
  | 7, 62 => 0x385e333dba280e1704f8248cf2bcbe49dad1050530ca7282196b1076b441238a01d49d430751d588
  | 7, 63 => 0x7d8e12384128171384785c4e1385ad4a4be2cce127d582815533d9c6dcf88250c265fd778a34a478
  | 7, 64 => 0x759cf28138828d2714e1384cf280e1888780f60083cb71e1b52b9717d8f8750a0555ac4a4ac384e8
  | 7, 65 => 0x100a0385b24a529554784a4cf2f90b33dd8264a74fccf4e18f1021e2650e2f95833d05280b4430cd
  | 7, 66 => 0x281e6281291d5cf2f89972cbe791bf705c71e1ad2cce188c78281071e0f82f1aa225e94e0a06cdcb
  | 7, 67 => 0x83c04264c2418a07acbe2f8be43c7873c496b5ce1e0ae60c781041033dc5671d85bc784a4e12e8a0
  | 7, 68 => 0x70d2528041149ac2249f33cce6b4cf738a0265e16e8a0309f81e0a3109c76b499419c50f5406bdc9
  | 7, 69 => 0x7a5731e1af7cc8e6f8cf6b4c20f5ae33cd20418f2c9d433cf878c10670d2264c92f9051e1a74a416
  | 7, 70 => 0x4fdc629c7828050078752b8cf140c26b50b700be265ed32452715f6109ca2f8b31e03b6f5be50478
  | 7, 71 => 0x2e50c2ad3f309ad105ef101584f5d0845d41d4d22f8a02a6214fcbe104a333c893854f62140620cf
  | 7, 72 => 0x714be70478845b02f9ce7d09d4fc41698992b9ad505a63b0e1280d2495d42f8784a5e33e1cf33da9
  | 7, 73 => 0x266243b04128154385f84a4f8388752c5c57b60e280416bd745057c6b5d67d9dc308e25d0120c078
  | 7, 74 => 0x4f4c22d1e96709978dae29c7533ca06e9c643ca77593f29d0e3ae146dca71412929dbf6b4756e099
  | 7, 75 => 0x318be555bd264782f0782f9d57b5f61e0c22818138506102256c99c340e13b5412f8c21e1c71d4c3
  | 7, 76 => 0x430167f5046fcec49daa2809f318fd2c5d64fe261e0c2325b033c8e281802f8756b5ad6b5f37a5bf
  | 7, 77 => 0x348c9325d5308a038621384421e050104b333ce169c7533dae6b15830a13325b44fd066f5af730be
  | 7, 78 => 0x6b1aa3adad561ba43145324ae828d45549d5d0991d4ed60ccf50a29715888a1e9348ed89da7784a9
  | 7, 79 => 0x3e1be2f8a733cf85adae70dcd6f8e133e24841168a9e9264d41d5bf2f9d269e196b9c42f9f638583
  | 7, 80 => 0x430a52822b72dde238a779cb31e0781e1ee6f4be2de24294b06f4cf73d3f281ae309c7325884a527
  | 7, 81 => 0x74078430783e1276b0d4295e969a0f670c26e9881050b33e2c6d57c6b57c698a538541840a027d0b
  | 7, 82 => 0x384f8431587f4a03accf4949f7149b3e0f8879de6f9b27b9cf28078701c32f0be2b9bb5601571dd6
  | 7, 83 => 0x508a06bdbd1d5ed1e10c010787515c5bdad29cc8431ad4ddbe6f62375cec27e181d4782749949499
  | 7, 84 => 0x6c9ba1e0782809d57099384cd6d8e1324e1620c6770780f53d600922b9ad23958699cf1d542570af
  | 7, 85 => 0x604ed2e4c927d2772d9e71c506214164010309be1d5ae309b27a4f8431a7495016b6216b10c33cc3
  | 7, 86 => 0x1e1a61e18360ca03a1e733cbc670c94a4e25cda66c9e07016b69841041cf495df699cf33db21e0f8
  | 7, 87 => 0x27c78494cf386143850c325a62481e238be890cf2660e2814030929281ca281fc7052772d0c2f9ac
  | 7, 88 => 0xeb6fdbe714415ace133dba2757127e2d4a4c27d8ed6c89d1e07534841
  | 8, 0 => 0x7393f280784a62230a301d4a733c7829dc48bc78870f829ccf430783e13f29de83e2226ea178b878
  | 8, 1 => 0x8da326fe3587231141e8710f88bcbe1e0a0698788ba308d0c273a333e0c24fde88c47860dce8ca31
  | 8, 2 => 0x308cf27daf88a2229cc28e630308788d07885ca7871ad29e388893f8c878620a7888a78dcc2724f8
  | 8, 3 => 0x2f8cf430f88c8a76b4c21e07888a397a1e8265ae29c7833d0f30a351e0be7a2228d4c28ddad8c89f
  | 8, 4 => 0x33c780c2308e8cf33ca01e2338887827ca7309af1e0781e2308b9ae3e22e4a4784a4e127e3a3e129
  | 8, 5 => 0x6f4cf1e23b1e2308ce318e5291e07833c788e4c233e2e29c782387838478308f88b8788c0c229e3b
  | 8, 6 => 0x6f22e60dad27cc20c0c21e2301e1a72808e8c4cf3847530a221e23c1e23a309c427c788709f8b9ba
  | 8, 7 => 0x3e0a01e22230a2e8e0a76209f309ad8b8781e09f6fe223e0f88d89f889e82f87830a1c698e11e09f
  | 8, 8 => 0x3e09927c781e0c229c78308cf8f23029cf8308be8ba3c308a71e1ce3e1af29de8870c229cc230878
  | 8, 9 => 0x69dbc265bc8c07888a1730a2e69cc28ce3c29da71e22e8d10c27c788b94227ccf29cc229cc28c9ae
  | 8, 10 => 0x6ec788d0a78ba324fe2e29cbe29d3f8e1c91e1ac4fcc21e1e86b2378c9ac6a8cf8bdbc725bc1e1e8
  | 8, 11 => 0x711ae8c4c28d4a7726221e23c8d4a71e1bd1e0788bca7308f86b4a7888f83e0f830a347a09f70ca7
  | 8, 12 => 0x8f0e16c8c2385e885d4230a1730a356ec7829ca733cc28f1ba8e5ae8d1c98c0788f1c230830141ae
  | 8, 13 => 0x1e22f7a1a7280a733e178e8be29e3a6a9a67a23b725ad8c2176aa398cccf3e0786a93f30a2f8d9ba
  | 8, 14 => 0x8e8cf8d23c6f4502f878309e88d5bd7263370da685cbe8e0f870c781e1c970e2f8f1838d2306fe31
  | 8, 15 => 0x7a23133dc229e3530a171e1c230a398e5c21e23529ca727e2e29e34509ba88878872326bdbf8bdbd
  | 8, 16 => 0x6c9886c8c28ddc98ca39724c28d53f6ca1c431bb8c89f8e6366ee2f6ec9f889af8d0a78cc7833c78
  | 8, 17 => 0x26478870cf8d49f69e2e309ad69e2e4323988a348c49f69e3a3e1294a478308e1888f86ca2e2389f
  | 8, 18 => 0x7a2177a23a1e0c28ce2f8c23260ca727e39308781e078280781d63a888788cdac33ca78e9e869e22
  | 8, 19 => 0x3e0788c5c427e228ecc2308788e8f88c6301e2378cc78870c2620781e07871231308787a0f88ccc2
  | 8, 20 => 0x1e0f827c9f888cf7a1ad30a3a8c63327e222647827cf88722e4a4c28da3c8d00429d298710c4a4f8
  | 8, 21 => 0x8707830a3c29c78308788bc787a1e829e316e9c48f2178b8be6b6222822e889e833c788c8788da1c
  | 8, 22 => 0x7a0784fc784fe3b308be7a2353e1b23861770a343e07830a3733e221e22e33e1c2f9e8724781e0cf
  | 8, 23 => 0x1e22e6bcc21e234724c28ba393e0cf3e0788bc788e1c9308f87a1ad1e08e1e22e85ce17a1bf8be35
  | 8, 24 => 0x1e1a629e3973878308cf29cf829d838d4a76b4a730a2e8887828075870e18d0c26fe358bda7309c9
  | 8, 25 => 0x3e078238a78c8788bc784fe2229db26ca336ca3c7a0c26ca2e6223b8e4cf27c9f2823229ccf8e90c
  | 8, 26 => 0x772318f13f33c993e0f8
  | 9, 0 => 0x308a71e0c24fc784fc784fcc24fd3f4fc784fcc24fd3f3093f4fd3f4fca729ca7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 8 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 9 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 10 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 11 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 12 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 13 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 14 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 15 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_272 : ∀ i, 272 ≤ i → i < 284 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 284 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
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
private theorem z6_656 : ∀ i, 656 ≤ i → i < 670 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 656 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 670 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))))))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 504 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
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
private theorem z8_144 : ∀ i, 144 ≤ i → i < 159 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 144 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 159 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18433534339436380113 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131954__k11_aux

theorem PEqualNP.Outside.V_meta_131954__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433534339436380113 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433534339436380113 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131954__k11_aux.upper, PEqualNP.Outside.V_meta_131954__k11_aux.lower⟩
