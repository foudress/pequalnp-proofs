import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112542__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffccffcccc0000000000000000000000ffccffcccc0000000000000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0ff00f00000000000000000000000fff0ff00f00000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0ff00f0000000a0a0000000000000fff0ff00f0000000a0a0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcffccfc0000000000000000000000fffcffccfc0000000000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcffccfc000000a0a0000000000000fffcffccfc000000a0a0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 90), (34, 98), (40, 104), (42, 106), (50, 114), (56, 120), (58, 122), (66, 98), (72, 104), (74, 90), (74, 106), (82, 90), (82, 114), (88, 90), (88, 120), (96, 98), (96, 104), (112, 114), (112, 120)]
def r1sG : List Nat := [26, 34, 40, 42, 50, 56, 58, 66, 72, 74, 74, 82, 82, 88, 88, 96, 96, 112, 112]
def r2sG : List Nat := [90, 98, 104, 106, 114, 120, 122, 98, 104, 90, 106, 90, 114, 90, 120, 98, 104, 114, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [123498971949154, 123464511545960]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7807ecf0e219db40f6dfff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d5fecf4e35bdb55f6dfffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 92), (40, 104), (44, 108), (52, 116), (56, 120), (60, 124), (72, 104), (76, 92), (76, 108), (84, 92), (84, 116), (88, 92), (88, 120), (96, 104), (100, 108), (100, 116), (112, 116), (112, 120)]
def r1sG : List Nat := [28, 40, 44, 52, 56, 60, 72, 76, 76, 84, 84, 88, 88, 96, 100, 100, 112, 112]
def r2sG : List Nat := [92, 104, 108, 116, 120, 124, 104, 92, 108, 92, 116, 92, 120, 104, 108, 116, 116, 120]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [110278997204072]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd45ddc10
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001010101010101010101010101010101088888888000000008888888800000004400440044004400440044004400440202000002020000020200000202000011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc78e4c7adf80f819f7018a7ffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7ae5cfadfd5fa7bf763aa7ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 53), (28, 92), (29, 61), (29, 93), (37, 53), (40, 104), (41, 105), (44, 108), (45, 61), (45, 109), (49, 53), (52, 53), (52, 116), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (97, 105), (100, 108), (100, 116), (101, 109), (101, 117), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [21, 28, 29, 29, 37, 40, 41, 44, 45, 45, 49, 52, 52, 56, 57, 57, 60, 60, 72, 73, 76, 76, 77, 77, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 100, 100, 101, 101, 112, 112, 113, 113]
def r2sG : List Nat := [53, 92, 61, 93, 53, 104, 105, 108, 61, 109, 53, 53, 116, 120, 61, 121, 61, 124, 104, 105, 92, 108, 93, 109, 92, 116, 93, 117, 92, 120, 93, 121, 104, 105, 108, 116, 109, 117, 116, 120, 117, 121]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [111382820576360, 97982048725084, 93790898841692, 83821074396520, 49603875203125, 93716678980980]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x19893c1e061836be
  | 4, 0 => 0xea97c718d726c1b8754c4e7b61e0a24115a71b90
  | 5, 0 => 0xd114b9fec15a9f789503a6705ee488035983a7df465ad9753c5e64ea32ef2d3b1c2f2d930f7abb98
  | 6, 0 => 0xce189fc0ab927ca7a22344f89edf3e568b63455073bf584e54ac22930437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc888888888888888b0303030303030303030303030303030cccc0000cccc000088880000888800033333333000000003333333300000000c0c00000c0c0000080800000808000030300000303000003030000030300000cccccccc0000000088888888000000033003300330033000000000000000000
  | 0, 1 => 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc0000000000000003333333333333333888888888888888888888888888888880330033003300330033003300330033c0c0c0c0c0c0c0c080808080808080833003300330033003300330033003300cccccccccccccccc00000000000000033330000333300003333000033330000
  | 0, 2 => 0x3030303030303030303030303030303c0c0000000000000c0c00000000000000000000333333330000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830188203
  | 4, 0, 0 => 0x228694508294418204208e04218a04
  | 5, 0, 0 => 0x110638148a145a960104d48140a1360950114d7a54085182950388a135404508e950104d625404429695
  | 6, 0, 0 => 0x428cd8259c4428cd6221463a588a309a96220cd625888536496011426a5488335206
  | 7, 0, 0 => 0x88519a96
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff31d743c0ff31b9ff03fc031037ff0003fff00003c000034000f03180fffc00031d4000f0fc0000
  | 0, 1 => 0xfffc3f39fc0000003ffffccb33231d77ff0f001c110f03fc00c7400f0ffe3eeffffff00003c0ff03fc0f
  | 0, 2 => 0x3c3f00ce460000000c600000fffc000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffd7c5ff35f9ffa3fd4ff47fffaaaffff55a17d4d747d685f535d1fffeaabfffd697f5fea2ea
  | 0, 1 => 0xa5e82b28b800000014d15ccb33273d75680a001c115f17fcd7e7e97f5ffe3eeffffffacbabe8ff53fd1f
  | 0, 2 => 0x283a00ca0605a0280d7454005550000a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf70f7166c356b2e13f9e26153b5f75ca
  | 6, 0 => 0xc3e03a50aed23dd2aa938d87328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(26, 90), (28, 92), (30, 94), (34, 98), (38, 102), (40, 104), (42, 106), (44, 108), (46, 110), (50, 114), (52, 116), (54, 118), (56, 120), (58, 122), (60, 124), (62, 126), (66, 98), (70, 102), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (96, 98), (96, 104), (100, 102), (100, 108), (100, 116), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [26, 28, 30, 34, 38, 40, 42, 44, 46, 50, 52, 54, 56, 58, 60, 62, 66, 70, 72, 74, 74, 76, 76, 78, 78, 82, 82, 84, 84, 86, 86, 88, 88, 88, 96, 96, 100, 100, 100, 112, 112, 112]
def r2sG : List Nat := [90, 92, 94, 98, 102, 104, 106, 108, 110, 114, 116, 118, 120, 122, 124, 126, 98, 102, 104, 90, 106, 92, 108, 94, 110, 90, 114, 92, 116, 94, 118, 90, 92, 120, 98, 104, 102, 108, 116, 114, 116, 120]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [110287618990696, 123464612210786, 97128074994266, 110321844511348, 110287620692584]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x19862d160592019a
  | 6, 0 => 0xfb022fceef1d8f7477c76deb5cca1e8f4d54fdfa4900c2cb3960d27e
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa000000000000000154015401540154015401540154015402aaa80002aaa8000000000000000000055550000555500005555000055550000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaaaaa80000000000000000000000055005500550055000000000000000000
  | 0, 1 => 0x5500550055005500550055005500550000aaaa0000aaaa0000aaaa0000aaaa000000015555555400000001555555540000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x632155432105
  | 6, 0, 0 => 0x8432c768632b764632a764632716863275698463268432706
  | 7, 0, 0 => 0x8463276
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
  | 0, 0 => 0xffffffc00000381fcf1e7e0ff800000383fe00fe071c1e78b365800679bab5dff0000000000381fc0000
  | 0, 1 => 0x3fc7e030e181f007fc07e003ffff00070000003fffffc0000fff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffe2babfcf1e7f0ffaa3f81fc3fea8fe075c5e78b365894e79bab5dff9555fffe22babfcf1e7
  | 0, 1 => 0x1d454030e180f0055c07e001aaa8000700000000003fe5557fff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9c9dcc0d1a2731a4e989b570147cb630814e06d240ed1bd00
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(21, 53), (23, 55), (26, 90), (27, 91), (28, 92), (29, 61), (29, 93), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 53), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 61), (45, 109), (46, 110), (47, 63), (47, 111), (49, 53), (50, 114), (51, 55), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (56, 120), (57, 61), (57, 121), (58, 122), (59, 63), (59, 123), (60, 61), (60, 124), (62, 63), (62, 126), (66, 98), (67, 99), (70, 102), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 98), (96, 104), (97, 99), (97, 105), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [21, 23, 26, 27, 28, 29, 29, 30, 31, 31, 34, 35, 37, 38, 39, 39, 40, 41, 42, 43, 44, 45, 45, 46, 47, 47, 49, 50, 51, 51, 52, 52, 54, 54, 56, 57, 57, 58, 59, 59, 60, 60, 62, 62, 66, 67, 70, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 89, 89, 89, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [53, 55, 90, 91, 92, 61, 93, 94, 63, 95, 98, 99, 53, 102, 55, 103, 104, 105, 106, 107, 108, 61, 109, 110, 63, 111, 53, 114, 55, 115, 53, 116, 55, 118, 120, 61, 121, 122, 63, 123, 61, 124, 63, 126, 98, 99, 102, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 90, 92, 120, 91, 93, 121, 98, 104, 99, 105, 102, 108, 116, 103, 109, 117, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [111425835657314, 51811521946165, 97990674625884, 111391442494056, 97093731693914, 95924325725556, 123464629053794, 98232099758938, 111317754405492, 95998512031834, 65005829253173, 111425667883636, 111391477947234, 81613494760802, 124512095265396, 98180358616410, 98058924340585, 94824814032226, 86995354608218, 43255139752546, 87063805778530]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 7
  | 5 => 112
  | 6 => 946
  | 7 => 2213
  | 8 => 980
  | 9 => 51
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe6349bded203de75c32a001741b6c38f31bad85d2abd560321f00b4c
  | 5, 0 => 0xa103101da085bc1d9d0274619b1e23b699c7c7da99336d50990a948193e64273934d83e493293ab59324ec4d91187aff8e31cd248bd29d808612935880588a587fe36bf47ea860596dbe1cdf6ab8d27568a780386692ca1f6227a20961fe765061f19827611c4d7f607c78535cc000385c58b01f5b4500af56b02b6054b3651052e363424ef846bb4ceb90164adb37ad48df7996439a8f2540d2ec9340781fca3e7357ca3e11b1b83a942869396def9c38a0eb323449217f3447de0732fbddd12edbfee228e4d8d02719769f1d68de021d66af3f151808bb139ba1a711af01900adbc2e30a6f8c960a5cb2c3093681a6078972db077508fe05e9ce610126aa11
  | 5, 1 => 0xfd9ff6fcfbbeb12efb05ddbaf993bb32f3d4e964f2deb0e7f16995e8efb38931ec439086e762b3eae655e383e4c2c366e275561adefa7567de1e2591d7fcdf97d2ba8749d242144dd23f4a85ce78c52fce601b24cabce6b6c874e72bc70aab0bc6c7d08cc4e1447dc4cde698c48b86ebc38b184cc0d1f8f6bf127542bad36c65b7e80749b7c02675b3712926af8be4d0af2fffb2acac2d0faca289feab8e0290a858bdf1a7378416a6873075a5a507a4a3e8bc8da2d9f9c5a21c3e98a17d6911
  | 6, 0 => 0xf16fb550f0b7e600ecdf4140e7baae10e4d66af0dfdc9e40de28d020dd5866d0dcb57400db140450c3e09770bf56b000bf11fd20bccfe5c0bb358110ba6eef90b49cb500a90d43b0a4e036c0a3fac8b0a355b380a2f024c09f864fd09f6570c09ec091c09d72b6009d210e409a901a908e809e808e67ca208c0d53e08c08c8c08a86306081038eb077eb0bd0754b099074b642b06fb17e206f3842406aeda6f068bedfb064e051a05f94c7505ec6cbd05b6353104e9cd90047c4d1004506ed102edc79c02c7bd4c0268b3cf025e0c740239c64c02146c2a01dded3201c6b55201b1e6520197a754017ce8800174c905010b2f6d00c32991003fdc580017c70e
  | 6, 1 => 0x1d8a25a71d352c221cd7db4c1cd5ff501cb50fad1c9292171c651ab21c0e6c1f1b3346611b1668801a877b5d1a7343021a265f2819dbbd351959c0b918b362b618a914c6188d5866185704d1180bce0d17f6bf5a17f2eab217d1e8d617a3884c171e68f216c44f99164f6b1e162ffba31604d3b71553285d1539506014d380b114b1784314af797b14820ea51476218714384f3713f2462213dda385138a250513810d09134344e8133f39911334eba1131f4d29130c8f7a12f62ab612dbdb5f12982248123f87e1122f5f2711cc76e7119b2d2e111bffc7111b181e10c15f0410a91f8110591fd610549991104ed1e6104bf2900f8c32a00f4c90980f49456c
  | 6, 2 => 0x307d121d3055b3d3301361452f909cc32efd46872e99a3882cebedb02ce4040c2c9394cc2c5189ea2c45ef2c2c256b482bf8ac102b5266962ac074222a17a9e129fdea51295071f8294dec1928cf7487289b7bc6288f6f402871bef0280315b127d4f65227ada729279412a9278116e7274de0562727a5cf27123f3326e0b03e26d6cf5e26ba35f8259638ff2505982424ff3a4624dfea89242868b723f4fccb239b21872365a387232f8d6f2299893b221f35b721fe232b21c6e517216ee216210f666a20cd8206205a881b2023ae7d201a584d1fed9b801fbd429c1fb82d731f94b4031f5d135a1f45397f1f000f431ed06e2e1de7b5b61ddd67c61dc1ab66
  | 6, 3 => 0x4248348f424413e1420a4ef64203bb3e41f8eb4d41f25cac41af822d41aa544340f7fddb40de287b406b17813fc8f61e3f9176583f8ac88b3f4349bb3e7398e83df2c24f3d18ce7a3d0e808a3cded9e93bf587a33bdfca733b8adb3e3b0e78373a77cf6539f35e4839d55cb339c51cc5399f5f5f39863b1839707c883880733038745f2137e1ea7f37c30aa637aecd1437ababdd37a15ded378c8031375906b93701c371369bd173364602ee35d747ad35ce90a435a3f7bc358083e2356adb913545c6a9350d72e834b30835348a0fab3449217f34320670338c4613336b8a023277f9f632010d8131c554d631ac5882312380623101187d30f6fcf430bbd796
  | 6, 4 => 0x56bd98f556b8194c567bf216562713c15623e7535607dbb355ff9dfb55eac773558cff3c541ac5a55341ad4c530319d852dfba0a52715d6451e414ef51c871dc51aa519c5150765851079a245055b881502fa91e501a361c50068fd84f4093164ebe155d4ebd79cd4ea6dab54e811f224d81c8ef4d70c40d4d29c5ee4cd9b3624c1312ed4be8ea374b3794944b14a8204b09e39f4aea80f34ac0d77b4a722e714a219f004a08ab6d49f20a0d49c0cbf149a2998e49984b9e491f834c491731a94892bf24487d0113476b2b00473dd5be46fd14e246d9b8fa4642ad3745ea4ce445d0f51845a49857457e65b144dba55944a2bc234418f5f2441694994266cd14
  | 6, 5 => 0x65785f77654fd4b064b3d58c645534e264442cdd634764096335d8b362c2c7b9628b6c5f625508b6624a658b6245cf5b6244c95c621fbdf561fe765061b3dab661858f626162416c615eb975613d9524612e9985607e56d8604be5675fcc97555f9f22a55f923f9e5ea43aa85e4f6bd65df7629b5de27ade5d8e2e015d83120b5d78c41b5d5d07bb5d3febd55cf1de105cdfbef65c7337a15c48ab4c5bf1ebf55bbe0abb5bb3103d5ba723175b9783c65a9ff8315a98b8395a22d7b25960bc74594311d4593663bc591270ca58c74f8958665daa58378f0f581d81315812f43d57e91b0f57c7f3b657bda5c657a8074e5795499f578fc169575c547257219bc1
  | 6, 6 => 0x76cc867a76c4483476b6160c76a1113175ae54e6756cf2637557dab8754ea0d7754df3427505cc42748700b073dafe6073baf77673887f70737ade667362472971f3a7cb71c796a671712b9b716cbe317139ce12711c4ef170ffba6670d26df0707c9ab9702b4f857009635a6ff968b26fca19086f09b6a66eb06af06ead52ac6dedff5d6dc662886dbd49546dafc5346d1829656c4e4fb56bf034d86bb728726ace4f5f6ace234b6ac3d55b6a9b3ad26a01ee9269ea25df69de19f369c6e5cf69ad6b9969aadc7469951f44698e5249696edc94695fc4eb69127b5168fe834168b122dc686ad0dc6861185368507c0a67d056d065e7b66e65dfd136658fad33
  | 6, 7 => 0x88138e3d87d998d987231ddf86da593a868597038678879c8666e3e185f0ea9f85573e3785383ead8500852684c6b8dd849069b68472edc68468caae8428644383d4d8e683c33e81836b2d9e82dc59168299b2178271247c818fecbb81452aba812efffb8125aaa680e95cc4808fc40d8079d1fd802097607f825dd17f54d1e87f3d10e07f3477ae7f3348367ef4bc1e7ea98a4e7ea860597e7c186d7e47644d7e2819847df936ad7d3f109f7d1bd2cb7d111a5d7cf5e7e77c260b1c7c1d81f77c0e5bb27bea158a7a9fdb987a82e5ef79c867be79c62280799c2460799b9cfb78d42ba978cae98c78a26ed3784b980777f444277767aed17727dc8676d4d81d
  | 6, 8 => 0x9a41f6e49a32d3f79a15b961993439e698508fa397c271fd97be5bbb9766a44b971519bc96fa178996c37659967b0ade95f78675951da4d694f379a4948ee8fa94060d619304abb992fe0a2692619ceb918796dd91698826914bf73f90b0a56f90afb8a69082a71c9071a45c906507589014557e8fffba5c8ffa1e2d8fea71078f9fde3c8f733b188f692f878f59985e8f0ac6168ef31ea38e5314c98e2670c58da3315b8d8f95dd8d81ec268d7eed9d8d7b300e8d672fb58d2d49eb8d2326d38d0766b48cf978fa8cdb9e198cc63b558befd71f8bb660eb8acb675c8a8de6eb8a0ff7cc8968740189283753891de963890e09fe89025e8f881d3a2788185ce9
  | 6, 9 => 0xace9d278ac343948ac2f0038aba9a6c0ab9f58d0aaaf808baaabbfe6aa99cc56aa548321aa01199ca9e6bfa2a9d2d6c8a9c3b083a915365aa86ee679a8697700a7e36a58a7be92d8a7a3c8d1a74eb6d7a74b81dea6873075a676a436a67553c0a66b05d0a6681eeda65da558a5ece41da5b970dda5657956a4115c28a3b5dc47a3618f58a3467600a2fb416aa2cd01cea29774d5a22eeceea225edf4a20e77f0a1f67768a1da417ca1905331a169a27da12af9bba0d16571a0951ecfa07aa61aa05a13529f75db4e9edd09289ec0ebfc9d32eb259d0e81a29ce20ade9cc046629cb5ef6e9caba17e9c9f5e2a9c65bfc19ba615049b8d484a9aff2a3d9aafcde6
  | 6, 10 => 0xbb8f0ce9bb7f0bf7bab1916eba9ab84fba7b9026ba78e074ba3e9c41ba278a0dba1a5619ba137af4b96bb5bcb96108cfb917ea7ab8f3a1e3b8d8af7bb874273ab8118c6bb7b2e124b795f9b9b70fdd23b65d81f4b65ab9e9b64c8e3ab63c6d86b56f9833b484353cb48222d7b4666059b455a13db3e66072b37d4853b3360cd1b322433fb2ed937eb2e978ccb2b0f3a5b276b982b2557f42b21a17efb205025db1ddb914b166215db10e1822b10ade8bb0678527b0073111afbbc5cdaf88d621af56dd70af4c8f80af30d320aeff87bcaefa7f8baebf6d90ae44850fae1dd969ade59f87ade38f72adc2399bad970ceaad7780a5ad56a50dad04712eacf4bd2b
  | 6, 11 => 0xcd198198cca1170ecc925df9cbf44919cbcc0ceecb78c11acb63135fcac3d673cab31ab1ca6ce962ca66455bca2fc0cdc9dff85cc9abfb8cc960d482c959d2ddc9439cb4c8fba7ebc85293c3c84ae134c7e64869c7870dcfc7226c3cc6c86755c618a6e0c5c2e94ec54e713bc4b05c5bc4042703c3877ec6c37d7643c3744c4fc34e7400c297756ec1d53033c17ea20cc14d4ac5c11ed75ac0ffd72bc0a1650bc083130fc08088f8bf88f8bbbf5f408abf446e33bf2bf3f8bf191d62bf14e7ddbf06ea5fbea111e9be7dc8a0be650d77be5121e3be4908aebdf8c20abd55330dbd2b28f8bd0eed2fbca670e3bc3c3f50bbdce0babbdc61afbbcc9c4ebbba9e34
  | 6, 12 => 0xdef0f0a9deb011d1de8e7d8ede17a98bddb95492dd86a813dce627f1dcd949c8dc43102cdc418c11dbf61e99db9dd3e1db9af458db3c9237db32b517db11c148db0bf9dedb077358da26b056da212812da01e6ded9d90e9cd9d63d5fd8f9859ed8d8de04d8d6992ad8746a21d833c5b1d809d7f2d7ffbb14d7d45b0ed7a7b1d9d76bc312d64e9fddd4975b9cd4878acbd482d852d42aa891d4205aa1d3f1e9acd3ecfd70d38c93b1d38245c1d37976b0d34e9126d31ace27d27cb947d1fcf940d1dae6fcd19020d9d16b3118d12f4592d12d4ba0d0b3c200d0b0963bcf9b16b1cf6c454dce2ffaebce0f6823cdcb14e3cdb99ca7cdb0f178cda6a388cd450ccf
  | 6, 13 => 0xf02812f5ef243276ef22867bee5b90eded315e2cec8a0ef3ec331d71ec2c82f6eba46be8eb450315eb3ab525eadc6d9eeaa1b000ea3528abe971edebe9554d2be92231d4e8dffbfae89a164de861e93be7f3f112e7c8cfc5e7ac0757e78c0238e755bbf3e737287ce71e5f16e71776f3e704dad0e64e12a9e6284eb4e5df723be5a08416e569f858e5573aa9e4c531f4e4bff245e44672fae3e5d85de3d02c57e3acb87de3ab3faae34217c4e324ed04e324e514e30d8435e30c0a33e26c8ddae2538373e24e1539e219ed05e1c1183be193c9bee17a7bc0e1288c2ce0ee79e6e0c50ae2e0a272b6e092f454dfcc1049dfb814cddf4548b4df0fcc34defb7913
  | 6, 14 => 0xffd25157ff8d8d43ff563dabff3698dfff237274ff044a4bfede3ffbfeb0d464fdf46fe1fd7da9cefccbf5e1fca3a56ffc8ff7dbfbae5de2fb50d050fb403bf9fb2a693efae63c19facb1d95fa939cf7fa1040bff9f19d7ff9eadec3f7bf9134f7764da3f77232f1f7644e26f7504353f74b0d6af739adcaf685af05f67c7166f67313e6f6667339f5d78a13f53c62a0f4e39875f4b68bc3f490ecd5f416134af4119046f3aa9a4cf3a8a783f38339b0f27fc2aaf265b12cf2062fd5f0ae4d37f06d4267f03260e5
  | 7, 0 => 0x7b3f6a5078b162f0752c675072b8fbc071bb60806e6a5af06d0221406cb4f9006ad35a006a079db0693111506702c4b066f4cbf06381701061fa53005f3e1be05d95f5205b0d54a0585680905674f4a055959710538722e04d04f7504cf7e7604c8ed3704c274a204c119b9049854cd045ad5920453a716044817e303d7999b03d1490503747a5c03652a72034829b80346024902fb3fde02f837d302f1115b02e5a45102d6b59702c3a51a02c14a7a02af43b6029d95b7023627df0218019b020acf8001e3fbdb01db182601d9bbc601c0a2e7016eee09012c01f6012619740125e31e010daddf010131ed00e3454100bd337000bc689c0056996900086ca6
  | 7, 1 => 0xe18e35e0e150fb00e0908ff0df55ab60ddfca3d0dcb57400db144a60d4d055b0d37c6c30d1cb5990d1898a10cb7cce10cb1462a0c5b59e90c52c6710c5044100c33e2950bfb55720bee46010be626c50bda75390bc8369e0bc434c20b802fe30b5267ab0b37ca880b2abbb60b0790860afae5690aef37990ad222a80abe48610a9bb57a0a91bd830a8a9ccb0a7d81440a5779500a56a2dd0a3f68350a3ba75e0a35e04f0a19aca20a16031a0a15f3e70a03363809ff173d09e8b8d709a901a909928d3a098f4acd09657e6d0929abb70909518d08ff05a508b4d95c089a90f10894db8b0891d3ec087b95a00877477e0854b334081038eb07fc343f07dca6b8
  | 7, 2 => 0x14e9bf2214a27132146ac20b141c46bf13feeb2a13db80c413cca60e13b60eb113b0aa69138e48961385109f1384daeb1383946d137d159a1360813613563346134d365e134c178f134094ce132dd71f130fd46b1302902812d7441512c994d312b330c81250a6cc124f981e124a94ac12456c1d1216783e120f6c5a120d0f3e11ec4a0911bc74d3118354f3115b8623115a7d08113ef7131129b4bb110fb50c110d86001101aadf10ffcc9c10f75cf310e836ae10e2a6a910c2f50510820ec210048b0e0fde9e740fd4a5750fd243600f77fa9b0f69f3ba0f53520c0f4dab8f0f2cc6050f2360c70eda3acc0e9ba7580e977a600e6fa2b50e64937e0e43e6f2
  | 7, 3 => 0x1c1b4f211bfc3ee21bf5e1041be5404a1bcad3701bbca6341bb491571baa94c31b93884a1b80cfc91b56186d1b1bdf051b1668801ae00c811ad7126d1a91231c1a8af6b41a82b8fc1a468bb51a35a33b1a265f281a1219a919f6988819edad7f19c4bac9197b085e19574436191cc7be191b9f8b1911519b19011df918784c761874ded0184c389d1815c0da180bc52117f731ec17e67a6017c43b9017bce826179f56e01776e90c175e0d31173fb09716ebb48e1670b2c316672ff0166030cc1641208d163d2d17163885b1163044fe162ffba3161f05b615f333cd15e7beba15e1007b15d8484815d7f26815977f87158ea45c156458fb155cd01c1515822c
  | 7, 4 => 0x22296db42220601b221f1fc421f97daf21e82cbc21dba33e21b89a8621af3d442174f911216ee216214ee9ae2119934a20d44a1520c844d420c57e8d20c0808320b16fa020ae5540208cfc252086e9f0205b4efb2014f6c6200418631fdd55ed1f93c0b81f8615fe1f5c86281f413d501efb0e661ec9a6f71e8a09ba1e6bce7c1e50b53c1e40051e1e379ff91e2ef8a01e2e27a11e08fd5b1dfeaf6b1df8bd821de2f30b1dc5bfeb1db97ebd1d5f1f341d524b421d30fdc01d2f111f1d1a6fe91d1043301cfaceec1cf922f11cf746f51cf6aac91ceaccc41caf01861c9465591c8e841f1c71e4881c6614f51c4dab911c402d061c3f3a7e1c355ec21c2ddfdb
  | 7, 5 => 0x293a71f9292c36b029018c1128fb3b4428f0bc2c28e7344628c82b4228c747de28b48a2f28b0b6e52891e9e227eb5c7527e6dd35279dba68278b7ca527780b052773b8db277030e42757fe68274327e3270a080326fe810e26df6f2a26d01b1826c7b76426994b11267a268c267858ab265d7657265113e6261946f326089d15260419142601cbfc25ba031425b1b486259602d1258993a2256d331d2559ce48252dcab12526dfc9252081eb24a7126b2465667b245e3bae2457c973244f05732449b05c243de98923e7ab3f23daaaca23d0c4a523aa1506233bb589231f235d231151c22304fb0d22f80cc922ebc6ca2273fc402271615e226a3c47225358f3
  | 7, 6 => 0x30ea050630e72e5730c7cc3530c1874830be6335309e59c23096061d306f2de5306723463052beca3034a8ea2ffe65202fbed9f72faa9d392fa77c282f996bda2f81dc8a2f5384f62f4f3ae72f3605002f1cdf502efc0c8a2ea2529b2e7a9d432e54f4a02e4abda12e30869a2dfeff862dcef4e22d8fa4172d88ec4d2d0d35552d054bb12cd8c6212cd3970b2cc663a72cb4dc712c8d2da12c46766c2c3c23272c0bc31d2bf82b272bef5f272bbf38c12bbd11232b895bc02b2ee6b12b18875c2ae907422ab88a292ab34bc72a71b0ff2a6d5a422a6cafb52a6230c029e4108d29e3487529e0b7ed29c0dace29a826732992d30e296f9c58293cc1c1293bf0c2
  | 7, 7 => 0x3821de0e381e1c9037ccf38237c2a59237adc7d637a50d97377e35a03705f30736e0461736c2c61036bd191836a54b32367d290c3667248b3652973f364a8554362ac5c036269e4a3615600935e429ae35c8ed5935bce9133582d567358083e235595bd235548116352a87163516e8f5350afef934ffb5ba34fd8f9434f5a8ff34ee810e34c0a98034b1ebf2349c32e3349b6d7c3435bb983403f10633b6e42433a2557d338cd1a733754981336bcf1033476c91331ca41b3315346132c06a0632869453328181fc32806625327dfa05327a3587325fc724324b965f32399eb13233e70f320abe713204fa4d31db9e16318250eb3164e7e8311bb38730f8a768
  | 7, 8 => 0x405f465d403878c83fe461e13fd7371e3f66c3a93f61959f3f4384b93f4290713f2e5e1d3f0ca2f23ee733033ecf1afe3ec509dd3e9e3d9f3e9d45643e5784fc3e3769f53e1573a43df1af803dbcd7213d7addda3d6d90453d3953f53d2edc593d2176a73d1f488b3d18ce7a3d0e808a3d0b30453ce21ad63ca71c6e3c766e513c26095c3c08f4103bce382f3bcbb1963bac22e33b8dcaae3b6018463b4f2ebc3b30234f3af7f12a3abcb91e3aad92d93a6dfa2b3a6769953a24e7783a14a5ed3a12801f39f0b0df39c0a704399419c33991c42d3988666439799c4539707c88395d73d23918ae37390150a33900664638e8bcf238b4604b388dab27388c8e93
  | 7, 9 => 0x48be5a6148a6f85548a0f85a485aadf048471d1648447428483e998a47d3edab47b238174793b53d478b1c16477a0f9a47629c2a4747644a46b7f8f446a7880d466de1674663f4dc4634331746250cd246189aea461307bc4605893145f90d0d45cebaee45a8854c459acc5245553f88454df6fc4537fad14521cb6c4518c833450872be44c5664a449aec0f44902830446036eb4405252043ed5e4243c39038431e5fe6431c03ea43180e5042e5da05428bfec1428814b9427d6d00427afdc5425cbab8424ae69e4230800941f4a30541e127b141cdbb2941bfbb26419026f04141214240f7fddb40b90f6640b0f8cf40a9261d40a27009406ff8b6406732c9
  | 7, 10 => 0x4fab3d424f9b58fd4f6f3c6c4f6ec1b74f56601e4f52bb704f475a144f2366ae4f1a640e4f18773d4eeebebe4edfaee24ec155aa4e5062214e50438c4e04f6154e0283ef4deb8f024dd37e114dd2f6ac4dab52544da104644d9eef3e4d9dd3c94d4045134d3320ad4d1dba7f4d00fea84cfe34a34cb89b3b4ca055284c9b77ea4c83a5fa4c7868a14c0a31dc4bf060da4be9b81f4bd606374ba9c4c84b9847dc4b5bdbda4b4d97c54b1f58a54b0bc8984afd6da54af7ca634ad8304c4ac391134abd17144ab3b23d4a8bac234a80849f4a77870c4a716f154a49732f4a2528ee49dd75b749680422496638ed494dc8ea4949d3de493c1125491384b748d96bda
  | 7, 11 => 0x56cf2e8f56c64e4356bd98f556b5173b56b3e7e056a610fd5676f0ec56650c9956485b66563011c75600458e55eca32755e5f96d55d15a3455ae46e15584b287556ef3b35542dcad5497707f54907275547a41505476faa35471611c5455a11553fe502253e2c52953da855c53b74a9a536513015357a39c534895165342b96e533f520a532dee84532700b9531b7752531613a65302960f52f646eb52e892b352e70f8f52dfba0a52bede4352b0354c5292a509528d876d5238f412522f72ed522286b1520dc3fd51cb9941518a81b5517d032a5171bdfd512a4ed850ffbcde50a89573508c019450216f3b50163bdf50145d9c501371764fdc9dd44fd24aa6
  | 7, 12 => 0x5f9f22a55f8594755f57bf115f19dd415efa1cd85ee1b02f5ecd89fe5e2af37d5e240f755e0501665ded0e415db06e0b5d9fc2ae5d448e255d0b8ef85d0687fb5ca815a85c9bbd775c6f06355c69f2f15c5f392f5c5e68305c4483305c27e4395c13339a5c10f28a5bff5dc45bf9ce315bf1ebf55beaa7ec5be9bf4c5bd01a9c5bcfa0de5bbb63e35b7aa5f55b2f385c5b0364165af9d14a5ae63bb05a9e3d925a7d058d5a7aa1765a659f515a3f1ea55a2c7f715a25d20559d13eaa59cac03a59b96e7759b0721d59ad5abb598bd1275843081a581dde97580d951057f14a7057e3f66c57d5f08357ba3e1f57774306575a42055744d1d657105f8756db7eb1
  | 7, 13 => 0x67be211367ba188f67a33ad967886c8367626fc1675cdf6967501ccf674db0906747949567429e446706b16a670364cb67019dd066f00f7066ebbff066e2dce066deb58466c92d0466b227d966a7d9e9668c1d8966645d6365f834e665a3f96a65a24d6f65a0e1d76599a71c6566451d6550fef965148ae765019c1564e4a61b640873966403b65763ea43a363c5e81263686534635720586335d8b362e40f5e62d1bbfe629bae85627e36556265fbe862270064621fbdf561ba7c1961b945d7614187b86135c44a6134f11b612176f4610e0eaf6105ed1760da198d60c1455560b4ef9f60927ba8606b45c5604f7646602730d0601236de5feac0205fe8db15
  | 7, 14 => 0x6f2616a76ee727976ed9ebf36ece9a516ebad0bf6eaed9536ead52ac6eabb4126e93a4626e3170506e295eb96e0f47026ddd75e16d97da976d83f4d96d61a6ed6d5cf94d6cf2dada6cf2899a6cec92016ce793366cc13a4b6bf5dc346bcf0e766b9178b06b828e3b6b7f01cc6b78404b6b34f9f16b12ba756b03f0276aeb39ee6ae51d006ace234b6ac5e3956ac3d55b6ac05b686a91573a6a5d6d8d6a38353a69fe468069fb154c69cc241969be48e169b666e9699a39c26989a0f66974e50a697306c76931d896692ad355692016786900398868da98a768c83129689cfeae6884795d68825ff8687f3cf66849dfc268493ead681958196810f87c67f50e07
  | 7, 15 => 0x78bfb35978975718788830f178869379786ac26e77fcaf7477f6ef0277e914aa77a55e4077919002776d562d76f61fc276f2570576edce1f76e0eed276c258d676bc47ef767f722f7675243f761b003275eb62dc75be4e0675b65fd375b5bd0575ae762f758df98c756f97c5755e06ef75490a0e751f57d874ffc07c74d94f2074cc9db374bdfad97484993f7480cfe8746f70fc743ee0ce73ec8ea573760925737288607337f78f7318b35072fb49e772f18487729ec80572395a88722e46e57209d05371f0a60171d4fb067199e6aa7188028c71618046713c407e70dab2b370bf0e7c70abd6ca709007b3708c04e0705a60a2701ab0576f61bd9c6f41c2ea
  | 7, 16 => 0x7fa386e27f7b8afc7f6643967f1603c37ebd748f7eb5b3787eaf71887e6a77537e1cc0b37e1641fe7e0913087df936ad7dd0fff87dbea5f77d814a4c7d65569f7d4e079d7d475ee27d3bc4377d2177ed7d172f8c7d0df1417d0d2faf7cd4847c7ca4138f7c7d772b7c4de4f57bf5e21c7be6b32d7bbd82d77ba719f27b87862a7b7453dc7b6994847b57b2a27b34023b7b2246947b205a2c7ae2c92f7ad042277ab94d377ab87c387a9f789e7a939a467a6cb7da7a5ea1907a43d3547a3115a57a2dbd727a290b2779fb0e4979f31e1879e9af6379a807f879a21aeb79945916799058d5798b3f537933baae7918179b7911f3f078ddd36878c7fc7178c3b678
  | 7, 17 => 0x875bae1686fba0df86f6840a86cc72ee8698f6258687d549866b0c84865fd6458645f25586388b14861c2e0f85c8c0fd85ad787d85a16367859960f1858b4554857a9b80857885dc852758b684dd550f84b54a5f84a63bd98494356b848f9194847892e48472edc68462995284554d61844183cf840328a083fe0d7283d4d8e683af9dc383af0ef983a310fb83969ad58395fa12834dc40283420aeb83273451831cc39282f8317e82c4cca782baf9bc8286d9c8827399558266625e82649a2082483f67824457ab81d4f8b681b1346081ab1ba081a802b081673100816145a28142ead8813b656d812d36fe80b0623380a4b7f0806bd0108056f254801ede11
  | 7, 18 => 0x9014557e8ff2cada8fd751e68f8a772c8f7062738f5dd3288f4736618f0e14ce8eea1bbb8ec6f8408ec594d28ec322f78e51afca8e1d882c8e0bc07a8e0b7c748de891008de4625f8dcc95fd8da333cb8d4f442b8d4c72af8d44168d8d33e3ab8d32f1478d30e9e78d28ae598d2739828d1a424e8c82decf8c492e8e8c484c108c4392808c3351a28c2a1e4f8c02c9bf8b7174458b5a067d8b33a4318b333b408b313f378ac96ee18a9a6df88a3541e589c8886b898eedb2898c180c8973e9a48972a068894af0a089497ef8893f3108892a843a88bb8eed88856b3a885a80428850a225884e307c884a06e78839a48e87ef607b87bd0df287ad3a82875cc5a7
  | 7, 19 => 0x979656a29766a44b975d36c29737e7709736616197332a1496ec295d96d51fb796cecf1f96c5f825965f42d896416d52962e593b9621f42295ff3493957ad5039575994b95588faa95567c7d9503056194fe525c94c26a9994b7e2a994b35c5a949cb6d394750ca2946084ed9441725a93fa080b93dbdd1893d7ceca93d1fa3b93b4f316937bc7e49346e56693455bfa9334d6a19316363692cbdb9a92c9a7e9929ff4d2929de29c9248a4349247986191d10b0191c827d091a2186d91748ace91519451913362cd912d4e199110daea90fd115890faa97290e33b3890ddca9490c20f4b90c0102f90864efd9079741d90243caa90210201901d9a77901b65d2
  | 7, 20 => 0x9e522e459e4b06549e46e2ae9e1e2fe69e176ecb9dbfc3e49dba3eba9db3b2ca9d487c209d45d37e9d3b65509d39eba59d1992669d12b76f9cf785229ce7d7389cda10aa9cbc98229cb6e0b29c8b4a339c89ed749c8707669c8253ef9c5450049c1267809c05d7fc9b8d484a9b7673659b7335b09b1f3d8e9b0e5f319aff38ec9a90102d9a8db0ae9a74c3bf9a552cae9a3e72399a383f6a9a29480f9a1ae87b9a03611b99f4be9d99e19a3299d39a8b99c3a88c99a96ef699a7df6a998ff0809982f66d996a544a993a6305991a769d9907b8ee98dce24798da5f1e9886f9ef9871d7489841accc983f724e981c1dba97c46bd097be88cd97bb0c7997a19848
  | 7, 21 => 0xa644f92aa641fffca638dc61a616e4bfa610798ba5f12649a5df2d46a54b9c4ea5112a3ca4d3afe8a4b183f9a47ea962a47dd863a476667ba4639b05a44f2b4aa432a3cda4291be7a41cfef3a3f671d0a3f43a8ba37e9414a3597091a3248fb8a3120dc9a2ee4973a2d6218ba2d4b0bba2af6169a23c6f93a23591f7a22880fea22520e9a209c314a1ff49c0a1d88848a1bba7cca1b19ad6a1996e1ba1774b44a14e09a6a117e473a0fb21b0a0c97d86a0ba5741a0b09e5ea0a291f7a07aa61aa03607f4a010f3e0a003669f9fe3b1b99f8d96e79f73db939f4f3b7b9f2dd7079f25729f9ef5815a9ef185e49ed032089ea443139e9a6f8f9e7e74ea9e5a14da
  | 7, 22 => 0xacabc3d2ac9d4b7eac65e7a8ac5bd2c7ac564c50ac2c6002ac2a84c5ac1fcc24ac16f3faac1622fbac124d99ac0bd50bac004ad6abf6a317abe451f8abcaee65abc0a075abb4d6dfaba17a17ab8d39dcab3d6574ab064891ab00c198aadd1ef4aabb13fbaa9420a4aa8805b3aa7de29baa5056b2aa467097aa1d5a1ca9f41e6da9f31830a9e6bfa2a9e4f828a9e43a3ca9be5ca7a999d69aa9979555a98b533fa940e727a92d13a9a8e9570ca8b2df49a84ea237a82e5aaba8229c73a81a9119a7ef1521a7df69cca7dcc229a7c51076a7be92d8a7a34756a7803ad8a74de5aaa71f7285a7012062a6d67604a696b787a682edf5a668c145a664adcfa6572f44
  | 7, 23 => 0xb3c3bd06b3a1fe6eb3360cd1b30edb23b30ac071b2f71c90b2df2d80b2d23b4ab2c8fd75b2789a5bb2754e97b25f9167b20f071eb203ce36b1ff00b9b1dcdac7b1c24a7fb146292cb10d29f4b0b64245b07ac4c7b03d9177b03068afb02d784ab028fdf2b0040d53aff6235baff5525cafdb9bdcafbc58b3afaa1dc6afa095e0af7d8e39af7c2f46af716426af6debc9af6cdfe6af56dd70af4ca8e9af4c8f80af489187af30d320af2ac814af1c85d1af1bc730af0b3023aeb1f0d4ae996afaae5b70d8ae470306ae34a141adf88a58adc0bf04adbfe1a6adbefb81ad97e07ead673362ad5428b2ad49e388ad3a037dad116071acc4bd5cacbd1471acadb6c1
  | 7, 24 => 0xbb4add57bb45d26abb3b416bbb0557aabaf17080bace1b3bbac6341ebabe8c3ababbfff4baae640cba9cd7cbba856c5aba7e2584ba4e8a93ba3e9c41ba1a5619b9d1c433b9b809ecb98cfd61b9795196b951b987b94cd0e8b9375b9fb9113bbdb8d73c9cb8ced7c7b8c3dad5b89a4bd5b87a7b33b876b4d8b874fc83b8648361b845b87ab7c8b347b7b2e124b78e6097b777c4cfb763fb3db75f0935b6fad843b6c11026b6a0808bb67ec999b6783b91b60e8ab9b5f18713b5e91c9cb5dcf018b5afe1ccb5a4d64fb57b861fb56e394bb55bb435b5582c3eb5386053b4f05d68b4e61b95b4ca4e05b4b86120b45b3c1bb41304f0b4098ec8b3dd09e5b3cdf45b
  | 7, 25 => 0xc1dcdf04c1afc908c1af5cdcc18604b2c17a63ddc1609695c13f4979c13b6b54c1322c55c12ccdb4c1275bc5c0f7b388c0c99b53c0a1650bc082a4b8c0684832c05b6139c047c27ec042572fc041c7febfec47b6bfd37632bfd151e2bfc356fabfb5d86fbf9f4a40bf96f89dbf83f7c1bf7ad17dbf6b8354bf6b2baebf5f408abf3a9d18bf2e94b3beb67797be86551cbe0edd4dbdec3783bdd6c696bdcde662bda6d551bd816734bd767ab2bd67066dbd4bc386bd4b99ecbd3034d4bd0ec8cabcf52ed7bcdc24c8bcd2cea5bcb82618bc7877c8bc62989dbc5c52a1bc42ac35bc2fee86bc21c0afbbc864ccbbc5da1cbbc40b66bbb0548ebba89afdbba7e2a8
  | 7, 26 => 0xc97b1a82c963e4c0c94813a0c945605bc9288a81c8fba7ebc8c84686c8c49cb4c8958e33c863d337c861f688c83e3575c825cba5c813aa97c800b15fc7adb006c780eba3c7560acdc719b769c712a89fc6db6c58c6ca3cd4c6c25750c639b204c5ff39a1c5fefeb5c5fd5b5ec5fce653c5f4c71fc5ee990cc5c6048cc5c05a0ac5bbbe75c5baed76c58e4a6ec56fb8e0c56630fac55a2346c5464492c537b917c53386e3c5321e52c53154c8c526a1a9c4f0cb8fc4e94653c4a55fa2c4a27a40c48290e4c4556c58c4552337c43be9b6c42598aac3a8c66bc3a682a9c38904b7c3877ec6c35bdff7c2d8d9ffc292d9e1c24e5a2fc244f79fc21db6f2c1ef4465
  | 7, 27 => 0xd02cc86ad008803ecffc8818cfdc7e25cfcce651cfbc28f1cfb91cbfcf8fac33cf875697cf407144cf38cdaacf007eb0cefcf6b9ced644e2ce514290ce30afc8ce2ffaebce28f730cdd53e1bcdcaa175cda85886cd886acdcd7581b5cd46c8e9cd3d5fe9cd3421fbcd2dcdf1cd2b7e07cd274301cd09fcbaccf1fc32ccb3a59eccb0237dcca9240dcc9ce5a2cc9c318dcc88d239cc56b154cc493475cc478247cc3dd6abcc057ca9cbea7d14cbe94350cbd7cb9acbce7f2ccb82671bcb7e32e3cb761153cb64243acb582380cb24dcb8cb214f4fcaef4076cae51e18cadd409ecad1201bcac3a190caa40be0ca8941b5ca5a5edec9f7080bc9e74de4c9bb2ccd
  | 7, 28 => 0xd6cee20ad6711ffdd654ba97d64c5e49d63069a2d6076318d600bbaed600ba5dd5fe0f03d5e11923d5d1d8d7d5c87293d5beed2ed5810646d58069dad5669d3bd554ec4bd52c3a82d4f3ebffd4d7b492d460756dd44bf036d441a246d43ee6d4d42cda16d40d082cd39c51fed382c7acd34c6c91d345fb93d33c15ccd2f06e18d2d081b0d2c617f7d2bdc401d275bea4d25b7666d240b5b8d23315a7d202a09cd1e85b86d1e7f89ed1d9204fd1b12bfdd19d6137d18c78bdd17678aed16d7dc2d163a3b7d14c61b5d140a754d130158dd127e10ed11341d5d10ec562d10b98f4d0e8f49cd0e5aa67d0e2cf0cd0daff20d0d19668d0743ad3d064dc19d06336b0
  | 7, 29 => 0xdc7605b3dc61a627dc4ff650dc475d5cdc3e8f5edc223d35dc198727dc185a64dc164b26dc0ef2b0dbd46349dbc2816ddbbc3bfddbbbd8b2db8b9fa6db57c61adb33a2eadb2d4183db2135bedae8fa02dab666a9daa84752da87eeb8da7d8061da706628da1b93c2d9ec8cf9d9e945bed9c529f5d9baf25ad9aee5d4d9a07129d98bbf86d9804336d975f546d969bdaed944bbf7d9371d77d936c051d92f797bd8ca2c7fd8c49050d8c02ba6d8b3a6c1d8ab8c6dd87068ccd833a1aad82b1f97d823e535d81694bbd8083958d7a57b10d79fc674d761f70dd74b9fccd739dc77d72c8f8dd72631afd71deeddd71006a7d70bc4e8d6f70c71d6ecf6dfd6cf9d79
  | 7, 30 => 0xe4d0d922e4b6ccabe4ae3a4ae49d734ee485ba91e473c037e43dce63e41a6e12e3fe676ce3e840e8e3e02e5be3c85480e3b596d1e36fac04e36cade1e35b3fbae34634a9e329c42fe31ab5a9e2ecde1be2a40986e29433f2e26f5cdee2443485e23a58aee21090ece20b14a5e1e899f6e1c859c1e1c74f9de17911d7e14ef3e7e13de105e1366727e0f8803fe0ecede9e0cf0ae9e0ac26eee08e32fbe0656ffee05786c3e0277a65dfc005fcdf7e4a35df358e02deea97d0de50faa1de096a95ddb4462cdd9a92e1dd749ccbdd6ea5dadd5f9754dd5f7297dd5737c6dd4ce9d6dd455094dd3a5e15dd2d80fcdd008727dce627f1dcc80dccdc9f5b07dc8abbce
  | 7, 31 => 0xec581153ec546516ec48cf8fec1a5c24ec1a55b1ec0c0acfebcdba36ebc656c8ebba1f91eba62559eb9773f1eb8a2c20eb50b2f4eb477ce2eb1ba777eaf91bcfeaf38a52eaf33fcaeac536a7eab89a10ea5ac554ea31e3a4ea2c7e8ae9d2a346e9a35f3de99c96b3e9003228e9000c28e8bdf12de8b96856e8a85c02e89776d5e84f7ceae81538b7e7f9ecdfe7f3f112e7ea176ae7e1bd1ee7c77049e7bf7392e7bdf8c8e776ca17e776c717e74ea068e74bdd42e73c13c8e7241447e6c04563e676e192e668c321e65905a8e64eb7fce62fd004e619fd63e603d098e5e4a01de5d3c32de5abbc3ae592816be575d4bfe53031e4e5170c23e4e67999e4d3fea7
  | 7, 32 => 0xf47418e3f469caf3f4264e6df40ddffff3a53ff6f3667e36f3643e79f33ec79ef3250db1f2f19ae5f2c866d9f286f8d1f264f621f25056e8f236e2b7f1ee5b8bf0cbc6f1f0b3f493f0a88649f08e2ed0f0771b39f02e46a4f0231878efeb3a30efd9d97defd58197efc495ccefc2b789ef660c43ef5f6388ef57b508ef189e53ef005496eed2b9b3eeaa9cb3eea940afee9f484bee9ac4e2ee6744aaee5d2287ee587d50ee49f8caee0f2c2aee0badebedf7ac00edbf1e98edbdd211edb1d2a7ed970bf3ed853575ed828e9eed721131ed6113afed4a3ecaed32a9ffed328da2ed279227ed10be9eece846cdecdbce4becb0f16cecab5698ec953893ec8630b2
  | 7, 33 => 0xfb3c0fc5fb3a3182fb28ffe2fb0291e7facdb0a8faa82b37fa7ade33fa73d564fa6d2ca9fa5e78defa0c2668f9edf692f9eadec3f98b3b6cf9573119f94afaa9f92f15eef926833ff90d2aacf906bdb1f8cce7b9f8aa079bf880d5c3f86e9ce7f85763bff8534844f84907b6f8150662f7f60feef7c4f1aef7b2ee89f7aedcd5f7ae3510f7a652a3f78595cbf77d9447f76914c4f766e720f75ce064f75b0221f7481018f737c9bdf6fc0241f6f0d14df6cd4f05f6c7e8b2f6be407ff6be1b59f68db5b2f66241cdf6371d7cf5f49226f5ef30d3f5ae9f7bf55daa45f523895df50b5f9ef4d3bca8f4cad83af4a67251f494b28ef4920bdcf48dc47df477ac21
  | 7, 34 => 0xffe836c7ffc39132ffb18372ff836b70ff797c13ff7515ceff719462ff4a72cdff237150ff0e5f39feff169ffe9349c5fe399fe7fe170010fdf39789fdd85e3dfdac0e7dfd9c6aa0fd8d0b63fd82303efd450104fd44abd8fd42e1c3fd0d391ffd0886c5fcead502fcd36892fc834bf0fc792c06fc6db308fc67ec09fc5978d2fc305541fbc6e395fb9fd784fb61839efb44f4a7
  | 8, 0 => 0x13e213d413e03d4013d5d67113b9b29913b0aa6913a622901398ef50136e7e031344524f13172ba712afea6012859ef0127e0843120d0f3e12034bf411f2fca411aa665d1134d98b10fb98ac10cf47f7100ddd37100673930fd78a7a0f5b4b4d0ebf39420dc84fe20d8df5e50cf90b1c0c96cc030c5d09e50c5937bf0c51f0e90c3965cf0b179fc80b0609310adca4e30ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d60a1983df09de22d109c00ece09362f25092d7b59090539cd072f7f9a072b44210632ec640542e9eb04e2615e03c5ab72039fa6b50335e21d030b9f2e02c61e3b029f3d030207384501dbcf0801203cb50028e6e600274461
  | 8, 1 => 0x26c7b764263c19f42629e4ba2603f20d25ece7b725c7729b25050bbd24bbdf5924582c84242898c823c8f7f1239cfdf323511c7e22e70d3a224ab5592240676921fceae3216a7a5e213adaef211ed87820e98c7920d53b2f20d44a152073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31e1f0c7f1d6cc1251d29cf891cf51ab41bfa5e071bcad3701b7a5e6c1b458e0c1b37b0251b1668801afe2ed51ab26ac11a8a871e1a69146e1a468bb519d9378519cec22119adf713194af0fa191da05119056fde18d249fc182316f117d0b1b817beeb92179e925316fa6d0e168f19c116410bfc15ecdf7b15c9f8f4155cd01c14e4c638143b447a13f18257
  | 8, 2 => 0x3517af4534fd8f9434f2412834ee810e3415ef49340a2dc333fa8a6f33dee00a3380ffa7333debc032624d2e326090e2321af59831e4c1ee31caa44b316461b03157935130f8a76830dfb2f830be633530672346304d10ac2fa0f73f2f407caf2ee480802ecb0af82e8161812e5e87332e5ad0f42e1d54c32de250752d9c2f0a2d964cd22d8fa4172d5db3a82d194d4a2cfa0dc62c75d4d22c54b4db2c07c3d52bef5f272b7606152b6edaf12b6276682b61d0852b1fd4852b18875c2adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad929ea602029cf964b299e18fb292cd5a028e43b1e28d3e30728d33cda28c93b4a27fbd7272770017726e916e9
  | 8, 3 => 0x4729fcca46a7880d462e36a1460f732745ec0c414553225e454ab35b451c491b44cc331244a1f9124464ac9d4424224d440aae1c431145a44273a13c4210a9cf41bedf38416b83fa41579f7d412b806d4129e34b4123d2d440bb7374403b100f400668273f6bf1183f565a033f3c68383f22939f3ee651823ea9d6383e8e344a3e70b6583e26646d3db6d5af3d421e443d4090303d09ae7a3ceb48163c82caf53c5548163c1a0eb13bef7fd43b772aa23b6409d33ac240543ab9038339def1f939d339623991c42d3958a0f3394fb8b4392c4c5d38b5980338334b8d379bce5137839df33758d8c136c21e2336703f89362d840b360b263135a63ddb351f28e7
  | 8, 4 => 0x583fe4dd57a264895709eed656dea97556cab36256bc14ea568219115627727b55b5695755b0691a55802c59555817c955432b30551c322b551bf51d54faa4b654b439e85497707f5471611c53af9a6d536d36bc52ffcd5b52f4ce4052d9dbb352c7434052993f32528778155259d3f65214412e520cb61851e8ca4851b693ab5024b8534fd860234fb656414f3dc68f4f23b3f54f18773d4ef8d9b44ee79c974e0283ef4d8b8bdc4d654bd94d625a1e4d54562f4d4d1ae64c976bcf4c3413564c197ce34beff0934bc1e32f4b7de2204ad6c4c94a80849f4982a83a48ecdfec48c49ed048812873485d335648262bfc47aa8650479eb2bf479b573f4747e7a8
  | 8, 5 => 0x6633c4bb661c891c65ac0cb865a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1648b31c763ea43a363e72fb76357205862e151656256236e623d59bb61f8a7b861da8d7c61c4ca0961aab76f619d587e6182ff0961437d3a612176f460de9ed75ffebdc45fe8db155f9f22a55f42f66a5ee1b02f5ed814615ec4e5225e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d2be6265d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c9213c65c6d87de5c5f392f5c5e68305c2fe5c95c13339a5c09abb45be9bf4c5bd7019d5b9c324c5b104e755b03cc9f5abc8ed05ab1743c5aa50f235a659f515a3189ca5a2c7f715a126cd758d9d41758afec95
  | 8, 6 => 0x73effae773d6544573c806ee739aba4d738e4b2472de8bd972b23c177265fc27724be98d723112c27159e163712eded371246430709007b36ffb47d66f18262b6efb5b9c6ece9a516ecdba586e9f6f316e6019a66def1a866ddf9bf86ddf391b6dd00a476dc9ac696d7021b16ce1db266ccba2d86caaddd26ca5b7746c9dac1a6c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6c0355d96be59fe46bd100ab6bc50eb06ba28d866b6945db6aef6af06ae51d006ad2bbe86aad1ab56a98c82a69df908669a020e96990f250698745fb6905f1de68cac957689a8b936810f87c67f4ec4c67c383356722695266a83bea66a00faf6696369666849277
  | 8, 7 => 0x8379858d8338b34d8335bccb8319792382912c538269d1828245fc6c823aeeab81a96b4a81825f168160916380bf2f2980761e00805cdfa18059a252802bb5fe7fc58d287f4e6f717ee18e567e66cd0b7e439ce07e29b6107e29734e7dbe67387cc8d37b7cc55b347c29ac4f7bf5a68f7be7163e7be224367be06ce07b71e4607b6994847b4f81ea7b0410d47a915ed17a72d5957a4f05177a4a86af7a32246e79eed83c79eac4a479925e63799058d5796de2c77947844078ddd36878bbf1df78684b4e781bbe887761408c775fe21d7719b25a7703944876ce82737656ba3b7610422375ae762f75a33844756a51b37506df3b7433b9e77432ac4a73f2d574
  | 8, 8 => 0x92239134916cbbed913ca0a89117501e90f3b9b090bff9e990bb5efa9089b001904481bd903fd50c9016997d8fd5b8278f7e85b78f7d2c1b8f532f108f0d1f5a8ebfc4d98e51afca8d9f7cfb8d9263128d8d8c8c8d7050208d217f1f8cf9d90f8cf5db518ca426748ca08ee28bfe1f158bf9ac1f8bd5dd3d8b485b348b46ae338b313f378b1feaf78af104c38aebb8cd8ac9c9408abc432d8a80765f8a59084f8a31c07589c8886b896c6154891d8b73890870db8900296988f3d1a288d9bf08887fc317878f7c00873abcfc873a7812869920c38679d8ee863e8dca860986fd85f541f485ac8cf985a5fba685618e7784c7ef068494356b84554d6183cb0ce1
  | 8, 9 => 0xa2856c09a22ad984a1b7ccb9a1798e48a1227608a0996627a0580e3aa01ea3699fe86e8d9fdffdca9f7083209ef185e49e7fde839e57715f9ddc40279d9b0b2d9d7dd3be9d74f3089d5b548d9d4346a79c975c789c8387569c702a6a9c5450049b3bcf879b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a6434249a412a469a24df759a1ae87b99f3538199eba47299d191d899563c299953801d98a02c339856c76d980b9786973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d969dce7696207c3895f6170295aafc0f9579d74f9575775e95244d069462b9ff943c37c09430861d93ef512a93b4f316936e5d7d92586433924c0e4492251e76
  | 8, 10 => 0xb6e81122b6d8d75bb6b9fdb8b6b87180b6ad522db5fea94eb54ee1f2b428e0a8b4005fd8b3a73663b38e477eb38388a0b36f1e86b359fd8cb3294770b3098fafb2eae545b2c58594b2716118b270e6dfb1c7f7b8b1b9b89cb1b2272ab1835a13b12b8a76b0ba412eafe6373aaf3dcd76ae9e95c5adeac070ade478c5adb40031ada8e087ad8f2f48ac857047ac4113c9ac0707d9ac004ad6aba938e9aba72f48ab8d39dcab8343f3aaf8f363aaab0016aa8f5ebaaa83b7faa9167427a90a9eb1a8b166afa7a52599a7a34756a7451c10a7325707a69ea38aa61d6b52a6132c8fa5e1048ba5131d6fa4bc5e18a46ebd41a443ceb6a3bc95ada381d7eaa2dc573e
  | 8, 11 => 0xc93813c2c92832a7c8ddcc02c8056c20c7bf2e41c78ef939c74fc98cc749d4ecc712a95cc6160ec4c5c05a0ac5abd254c57e8c6bc520b378c4c3a943c4724e40c4068671c3a8c66bc397ce49c35c2706c31a71ffc2f82f95c292d9e1c25b793ec24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c1162fb5c0b1d38bc01f313fbf6ba5fcbea0b357be9151c1be3cff8dbd29a123bceb6dddbca76cc7bc99bf6dbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071ba0fad65b9b6b765b9a9397fb94a71c2b91fb8a3b917cd8fb91526ddb8c3dad5b8a6039ab89cf869b7f3667ab777c4cfb763fb3db7304f88
  | 8, 12 => 0xd980a4dad95c10dbd92f797bd8bf007fd8a058a1d863f1f0d833a1aad76b586dd7575791d744e4e4d64c5e49d5d1d8d7d56a2110d54d50f2d4f48d21d4950c5cd4555e61d4289873d4029aa7d3dcceafd3c2bc15d3261dd9d303e22ad2ef3c3dd2e7ae7fd271b2e9d220727dd2093797d1f2a976d1bae1c4d170931fd134612bd1300d07d0a58c92d08ef8b3cfa4cb5dcf7e006acf1e1ca8cee4c0d7ce88a557ce514290ce21b05ace092ae1cdfdc547cd75390ecd3d5fe9cc498e70cbfcd68ccb9ed109cb64243acb56f0a8cb10881bcb0bf4d2cb078035caada87dcaa8a944ca6f605dca5a5edeca247a61c9dc7472c9a9074bc963e4c0c95ae30ec949d226
  | 8, 13 => 0xea1cb7a9e9b49d18e9b0e5b2e98d012ee955a311e9310227e92179cde90c618ae81538b7e7b46f4be7ab06f8e7a23e5ee6c9add1e6b6c017e6666fb2e65117a9e646e807e642a797e60659a2e605e7c2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e4491768e3e7eb29e3db6be9e3c899bae39c45fae293db94e24d3f82e231d891e1e9a166e1b418c1e19a597ce152439de02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cddd836026dd2676c2dd076f96dcdb46dbdc6d9039dc400327dba8f6f6db9cc1d4db8dcdb0da67937eda3bba91d9d02d79
  | 8, 14 => 0xfc1715cdfbd7cab9fbb805a1fbb7c077fba678c4fb8c9ad2faea3f8cfa7fc083fa3b72c5f9305a69f921b10ff891dd94f8213c27f7e6f7f4f7c4f1aef7705476f6ba45b7f65a6128f60a30a3f5fca222f5d284e5f589f083f52ca743f4ea3e47f4e5aef1f4afca68f4a87c20f498f3c6f43ab31cf3a764faf39a63bcf2d80fa1f2cdd8a2f2a3282df28e22a6f2301733f1b3c92ff1585dc2f1551f9cf0fa02bdf0f93e04f0ed0e96f0c94cbff0af7675f09d6ea6f07ed1b1f06e3af4ef56e089ef463ff4eef680fbeee682d4ee9ef714ee5db8d9ee43f5cfee40ed3bee18f3a5ed6113afec628b55ec49cb77ec02065ceb9a0147eb9773f1eb6e52dfea5ac554
  | 8, 15 => 0xffa59132ff6babe3ff42f187ff27f417ff11ddb5feb4916afea82cddfe9888c1fe1aa226fe02d276fdf39789fde618fefd6648a9fd23babefcfd74c7fcd07d12fc566e63fc519ce6fc481500fc278b8c
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35ac004ad6aa83b7faa11191f4904481bd85e9baae823aeeab7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000fcfcccccfcfcccccf0f00000f0f00000ffffffff00000000aaaaaaaa00000000ff00ff00ff00ff000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00fcfcccccfcfcccccfcfcccccfcfcccccffffffff00000000a0a0000000000000ffff0000ffff00000000000000000000
  | 0, 1 => 0xffffffff000000000000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffffcccccccccccccccc0000000000000000fcfcccccfcfccccc0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000aaaa0000aaaa0000fcfcccccfcfccccca0a00000a0a00000
  | 0, 2 => 0xffffffff00000000aaaa000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000ffff5555ffff5555ffffffffffff00000000ffff000000000000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccffffaaaaffff0000aaaaaaaa00000000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffa0a00000a0a00000ff00ff00ff000000ff00ff00ff000000ffffffffffffffff000000000000000000000000ffffffff5555ffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fa0a00000a0a00000a0a00000a0a00000ffffffffffff00000000000000000000
  | 0, 4 => 0xfcfcccccfcfc0000fcfcccccfcfc0000ffff000000000000aaaa000000000000ffffffff00000000a0a0a0a000000000ff00ff00ff00ff00a000a000a000a000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000aaaa000000000000cccccccccccccccccc00cc00cc00cc00ffffffff00000000f0f0000000000000
  | 0, 5 => 0xcccccccccccccccc8080808080808080cccccccccccc0000cccc8888cccc00000000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f0a0a0a0a000000000ffff0000ffff0000ffff000000000000f0f00000f0f00000a0a00000a0a0000000ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333
  | 0, 6 => 0xcccccccccccccccc8888000088880000fcfcfcfcfcfcfcfc0000000000000000ff00ff00ff00ff00aa00aa0000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a00000a0a0000000ff00ff00ff00fffffffffffffffffffcfccccc00000000fcfccccc00000000fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 7 => 0xfcfcccccfcfccccca0a08080a0a08080cccccccccccc0000cccccccccccc0000f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0fcfcccccfcfcccccececccccececccccffff0000ffff0000a0a00000a0a000000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffff000000000000ffff000000000000cccccccccccccccc8888888800000000
  | 0, 8 => 0xcccccccccccc0000cccccccc888800000000ffff0000fffffffffffffffffffffcfc0000fcfc0000a0a00000a0a0000000000000ffffffff55555555ffffffffff00ff00ff000000ff00ff00aa00000000000000ffffffffffffffffffffffff0000ffff0000ffff5555fffffffffffff0f00000f0f00000a0a0000000000000
  | 0, 9 => 0xff00ff00ff00ff00ff00ff000000000033333333333333332222222222222222ff00ff00ff00000000000000000000000000000000000000ffffffffffffffffff00ff00ff00ff00aa000000aa000000ff00ff00ff000000ff00aa00ff000000fcfcccccfcfc0000f0f00000f0f00000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 10 => 0xffaa0000ffaa0000aaaa0000aaaa0000ffffffff00000000aaaaffff00000000cccccccccccccccccc88cc88cc88cc88ff00ff00ff00ff00ff55ff55ff55ff55cccccccccccccccccccccccc00000000cccc00cccccc00cccccc00cccccc00ccf0f0f0f0f0f00000f0f0a0a0f0f00000cccccccccccccccc8888888888888888
  | 0, 11 => 0xffffffffffffffffaaaa0000aaaa0000aaaaaaaa00000000aaaaaaaa0000000000000000ffffffff0000ffffffffffffffccffccffccffcc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00cccccccccccccccccccccccc88888888a0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 0, 12 => 0xffffffffffff0000aaaaaaaaaaaa000000ff00ff00ff00ff00aa00aa00aa00aaffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ccccccccccccccccc0c0c0c0c0c0c0c0ffff0000ff000000aaaa0000aa000000ffffffffffff0000ffffaaaaffff0000
  | 0, 13 => 0xf0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0cccccccccccccccccccc8888cccc8888f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffffffffff00ff00ff00ff00ffccffcccccccccceecceecccccccccc00000000ffffffff00000000aaaaaaaaaaaa0000ffff0000aaaa0000ffff0000
  | 0, 14 => 0xff000000ff000000ff000000ff000000ffffff00ffffff00aaaaaa00aaaaaa00ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00ff00ff00ee00ee00ee00ee00fff00000fff00000ffa00000ffa0000033333333333333330000000000000000
  | 0, 15 => 0xffffffffff00ff000000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff0000eeee0000eeee0000ffffffffffffffffaaaaaaaa00000000ccccccccccccccccffffffffffffffffff00ff0000ff00ffff00ff0000ff00ffaaaa0000aaaa0000aaaa0000aaaa0000ffff0000ffff0000ffaa0000ffaa0000
  | 1, 0 => 0xff00ff00ff00ff00ff00aa00ff00aa00aaaaaaaaaaaaaaaaaaaaaaaa00000000fcfcfcfcfcfcfcfca0a0a0a0a0a0a0a00f0f00000f0f00005f5f00005f5f000000ff00ff00ff00ff55ff55ff55ff55ffaaaaffff0000ffffaaaaffff0000ffffcccccccccccccccccccc0000cccc0000fffff0f0fffff0f0aaaaa0a0aaaaa0a0
  | 1, 1 => 0xffffffffffffffffffff0000ffff0000ffff0000ff000000ffff0000ff000000ffccffcc00000000ffccffcc00000000ffffffff00000000ff00ff0000000000ffff0000ff000000ffaa0000ff000000f0f0f0f0f0a0f0a0a0a0a0a0a0a0a0a00f0f00000f0f00000f0f00000f0f0000fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 2 => 0xa8a88888a8a88888a0a00000a0a00000ffffffff00000000ffffaaaa00000000ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ececccccececcccca0a00000a0a00000ffccffccccccccccffccffccccccccccff00ff00ff00ff00ff000000ff000000cccccccccccc00000000000000000000ff00ff00ff00ff00ffffffffffffffff
  | 1, 3 => 0xffff0000ffff00000000ffff0000fffffafafafafafafafaaaaaaaaaaaaaaaaaf0f0fffff0f0ffffa0a0ffffa0a0ffffffffffffff0000000000000000000000ff00ff00ff00ff00aaaaaaaaaaaaaaaa0303ffff0303ffff0303ffff0303ffffffffffffffff0000ffffffffffff0000fff00000fff00000fff00000fff00000
  | 1, 4 => 0xf0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0ffffffff00000000eeeeeeee00000000ccccccccccccccccddddddddddddddddff000000ff000000aa000000aa000000ffffffffffff0000ffffffffaaaa0000ccccccccccccccccc8c8c8c8c8c8c8c8f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffff0000ffff0000f0f00000f0f00000
  | 1, 5 => 0xf0f0fffff0f0ffffa0a0aaaaa0a0aaaaffff0000ffff0000ffff0000aaaa0000fffffffff0f0f0f00000000000000000000000000000ffffffffffffffffffff00ff00ff00ff00ff000000000000000000ff00ff00ff00ffaaaaaaaaaaaaaaaacccccccccc00cc00cccccccccc00cc00fffff0f0fffff0f0fafaf0f0fafaf0f0
  | 1, 6 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f000000000000000055555555ffffffffffff0000ffaa0000aaaa0000aaaa0000ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ff00ff00ff000000ff000000ff00000055555555555555555555555555555555
  | 1, 7 => 0xffaaffaaffaaffaa00000000000000000000ffff0000ffff0000aaaa0000aaaa0f0fffff0f0fffff0f0fffff0f0fffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaa00aa00aaaaaaaa00000000f0f0fffff0f0fffff5f5fffff5f5fffff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffa0000fffa0000aaaa0000aaaa0000
  | 1, 8 => 0xfcfcccccfcfcccccf0f0c0c0f0f0c0c0ffff0000ffff0000aaaa0000ffff0000f0f0f000f0f0f000f0f0f000f0f0f000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fb0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0fffffffffffff0f00000000000000000
  | 1, 9 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000ff00ff00ff00ff00cc00cc00cc00cc00fffffffffffffffff0f0f0f0f0f0f0f000ff00ff00ffffff00ff00ff00ffffffccccccccccccccccaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00aa00aa0003033333030333330303333303033333ffffffffffffffffffffffff00000000
  | 1, 10 => 0xffff0000ffff0000fafa0000fafa0000ffaaffaaff00ff00aaaaaaaa000000000000ffffffff00000000ffffffff0000ff00ff00ff00ff00fa00fa00fa00fa00fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffffff00ffffff00ffffff00ffffff00f0f0f0f0f000f000f0a0f0a0f000f000
  | 1, 11 => 0xccccccccccccc0c0ccccccccccccc0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffaaaaffffaaaa0000000000000000ffffccccffffccccffffccccffffccccaaaa0000aaaa0000aaaa000000000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 12 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffff0000ffff0000ffff5555ffff5555ff00ff00ff00f000ff00ff00ff00f000ffff0000ffff0000f0f0000000000000fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f000f000f0f0f0f0f000f00003033333030333330f0fffff0f0fffff
  | 1, 13 => 0xf0f0f000f0f0f000f0a0f000f0a0f000fcfc0000fcfc0000a8a80000a8a80000fcfc0000fcfc0000ecec0000ecec0000f0f00000f0f00000f0f0000000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffffff0000ffffffff00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaacccccccccc00cc00cc88cc88cc00cc00
  | 1, 14 => 0xfffffffffffffffff0f00000f0f00000ffffffffaaaa0000aaaa0000aaaa0000aaaa000000000000aaaa000000000000fefe0000fefe0000aaaa0000aaaa000000000000ffffffff5f5f5f5ffffffffffffffffff0f0f0f0fafafafaf0f0f0f0f0f0f0f000000000a0a0a0a0000000000f0f00000f0f00000a0a00000a0a0000
  | 1, 15 => 0x5f5f5f5f5f5f5f5ffcfcfcccfcfcfcccf0f0f000f0f0f000fff00000fff00000aaa00000aaa00000fcccfcccfcccfcccfcccfcccfcccfcccffffffffff000000ffffffffff000000fcfc0000fcfc0000f0f00000f0f00000ffffffff00000000ffffffff5555555500000000000000005555555555555555
  | 2, 0 => 0xcccccccccccc0000cccc0000cccc00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f000f000f0f0f0f00000000000000000000000005555ffff5555fffffff0fff0fff0fff0aaa0aaa0aaa0aaa0ffff0000ff000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
  | 2, 1 => 0xffff0000ffff0000ffff0000ffff000f0fffff0f0fffff5f5fffff5f5ffffff0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0aaaaaaaa00000000aaaa0000000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00fcfcccccfcfccccca8a88888a8a88888
  | 2, 2 => 0xffffffff0000000000000000fffffffffcfccccc00000000f0f0000000000000ff00ff00ff00ff0055555555555555550000ffff0000ffff5f5fffff5f5ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f00000f0f0f0f0a0a00000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffaaffaa00000000aaaaaaaa00000000
  | 2, 3 => 0xff00ff0000000000aa00aa0000000000ff0000ffff0000ffff0000ffff0000ffcccccccccccc0000cccccccc00000000ffffffffff00ff00aaaaaaaaaa00aa00ffccffccffccffccffccffccffccffccffffff00ffffff00ffaaff00ffaaff00ff00ff00ff000000ff00ff0000000000f0f0c0c0f0f0c0c0e0e0c0c0e0e0c0c0
  | 2, 4 => 0xaaaaffff00000000aaaaffff00000000cccccccccccccccc5555555555555555ffffffffaaaaaaaa00000000000000000000ffff0000ffffffff0000ffff0000cccccccccc000000cccccccccc000000aaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ffff00ff0000ff00ffff00ff00ffffffffff00ff00ffaaffaaff00ff00
  | 2, 5 => 0xaaaaffffaaaaffffaaaaffffaaaaffffafaf0000afaf0000afaf0000afaf0000ffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ffaaff00aaaa0000aaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000a0a0a0a0ffffffffa0a0a0a0ffffffff
  | 2, 6 => 0xfffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffcca0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000fffffffffafafffffafaaaaaaaaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafaf
  | 2, 7 => 0x55505550555055505550555055505550ccccccccccccccccccccccccfffffffffff00000fff00000f0f00000f0f00000ffffaaaa00000000aaaaaaaa00000000ccccccccccccccccffffffffcccccccc8888888888888888aaaaaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000
  | 2, 8 => 0xaaaaaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0ffffffffffffffffffaaffaaffaaffaaffffff0000000000ffffff0000000000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffffff0000ffff0000ffff0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00ff00ff00
  | 2, 9 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffffffff00000000cccccccc00000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffffaaffffffaaaaaaaaaaaaaaaaaafff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 2, 10 => 0xffffffffffffffffffff000000000000ffffffcc00000000ffffffcc0000000000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fafafafafafafafafafafafafafafafa
  | 2, 11 => 0xffff0f0fffff0000ffff0f0fffff0000aaaa8888aaaa8888aaaa8888aaaa8888ffff0000ffff00ffffff0000ffff00ff55550000555500005555000055550000aaaaaaaa88888888aaaaaaaa88888888aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ffffff00ffffff00ffffff00fffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 12 => 0xfffff0f0fffff0f00000000000000000ff00ff00ff00ff00ff00cc00ff00cc00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffffaa00aa00aa00aa00aaaaaaaaaaaaaaaa55555555000000005555555500000000ff00ff00ff00ff000000ff000000ff00
  | 2, 13 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0afafaaaaafafaaaaafafaaaaafafaaaacccccccccc00cc00cccccccc0000000003330333033303330333033303330333fc00fc00fc00fc00fc00fc00fc00fc00fffff0f0fffff0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f0cccccccccc00cc000000000000000000
  | 2, 14 => 0xffff0000ff000000ffff0000ff00ffffffffffffffffffffaaaaffffaaaa55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffffffffffffeeeeeeeeeeeeeeeeffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ffcc0000ffcc0000ffcc0000ffcc0000
  | 2, 15 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffccccccccccccccccf0f000f0f0f000f0f0f000f0f0f000f050505050505050505050505050505050f0f00000ffff0000f0f00000ffff00000000ffff0000ffff000000000000000055550000000000005555000000000000
  | 3, 0 => 0xff00ff00ff00ffffffffff00000000ffffffffffffffff33333333333333333030303030303030fffffffffffff0f0fffffffffffff0f055555555505050505555555550505050aaaaaa00aaaaaa00aaaaaa00aaaaaa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaa00000aaa00000aaa00000aaa00000
  | 3, 1 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffaaaafffffffffffffff0ff00fff0ff00fff0ff00fff0ff0003030303030303030303030303030303fffffffffafafafaaaaaaaaaaaaaaaaa00000000ffffffff0000000000000000ffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc
  | 3, 2 => 0x5555000055555555555555555555ccccccccccccccccccccffffccccffff00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfcffffffffaaaaaaaaffffffffaaaaaaaaff00ff00ff00ff00fff0fff0fff0fff0ffffffff0000ffffffffffff0000ffff55555555550055005555555555005500
  | 3, 3 => 0xfffffffffffffffffafafafafafafafa0000000000000000ffffffff00000000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fcccfcccfcccfccccccccccccccccccc0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 3, 4 => 0xffff0000ffff0000cccc0000cccc0000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff00000000fcfc0000fcfc0000fcfc0000fcfca8a80000a8a80000a8a80000a8a80000ccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffffccffcccccccccccccccccccccccccc
  | 3, 5 => 0xffff0000ffff0000fcfc0000fcfc000000000000555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaa0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffffffffffaaffaa0000000000000000ffff0000fff00000ffff0000fff00000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 3, 6 => 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaff00ff00ff00ff00f000f000000000000000000000ff00ffffffffffffffffffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffffccccccccffffffffccccccccffff0000ffff0000ffff0000f0f00000ffff0000aaaa0000aaaa0000aaaa0000
  | 3, 7 => 0xaaaaafafaaaaafafaaaaafafaaaaafafffffaaaaffffaaaaffffaaaaffffaaaafffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ffffff00ffffff00ff00ff00fc00fc00ff00ff00fc00fc00ffffffffffffffff00000000fffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 3, 8 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaafffffffffffffffff000f000f000f000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaa
  | 3, 9 => 0xff000000ff000000ff000000ff00ffffffffa0a0a0a0a0a0a0a0a0a0a0a0aaaa0000aa000000aaaa0000aa000000ffffffffcccccccc0000000000000000aaaaaaaa0000aaaaaaaaaaaa0000aaaaf000f000f000f0000000000000000000ff000000ff0000000000000000000000ffff0000ffff0000ffffffffffffffff
  | 3, 10 => 0xccccccccccccccccc0c00000c0c00000ffaa0000ffaa0000ffaa0000ffaa0000000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffffffffffffffffaaaaaaaaffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff
  | 3, 11 => 0x55555555555500005555555555550000fcfcfcfcfcfcfcfccccccccccccccccc00ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00ffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 12 => 0xaaaa0000ffffffffaaaa0000ffffffff0000fff00000fff00000fff00000fff000330033333333330033003333333333ffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffffff00ffff0000ffffff00ffff0000ffccffccccccccccff00ff0000000000ffffff00ffffff000000000000000000
  | 3, 13 => 0xffff0303ffff0303ffff0303ffff0303ffff0000ffff0000ff000000ff000000afafafaf00000000afafafaf00000000ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ffffffffff00ff0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 3, 14 => 0xff00ff00ff00ff00ff00000000000000ffffffccffffffcc0000000000000000aaaaaaaa00aa00aaaaaaaaaa00aa00aa000000000000ffff000000000000ffff0000000000000000ffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ccccccccfcfcfcfcccccccccfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33
  | 3, 15 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0ffff0000ffff0000ffff0f0fffff0f0fffffccccffffccccaaaa8888aaaa8888aaafaaafaaafaaafaaafaaafaaafaaafffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00000000ffffffff0f0f0f0fffffffffffffffffffffaaaa0000000000000000
  | 4, 0 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000ffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaffffffffccccccccaaaaaaaa888888880f0f0f0f0f000f000f0f0f0f0f000f00
  | 4, 1 => 0x55555555000000000f0f0f0f0f0f0f0f0000000000000000fffa0000fffa0000fffa0000fffa0000ff00f000ff00f000ff00f000ff00f000ffffffffffffffffaaaaffffaaaafffff0f00000f0000000f0f00000f0000000f0f00000f0f00000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0
  | 4, 2 => 0xff00ff00000000000000000000000000ff00ff00ff00ff0000000000ff00ff00ffccffcccccccccc0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fff0fff0fff0fff0ffa0ffa0ffa0ffa0fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000
  | 4, 3 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0fffffffff0f0f0f0ffffffffa0a0a0a000000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaaff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aafff0fff0fff0fff00000000000000000ffffffffffffffff5050505050505050
  | 4, 4 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000ffffcfffc00000000fffcfffc00000000ffffffffffffffff5555000055550000aaaafafaaaaafafaaaaafafaaaaafafafaaafaaafaaafaaaaaaaaaaaaaaaaaaaffffffff00000000fffff0f000000000
  | 4, 5 => 0xffffffffffffffff00ff00ff00ff00ffffffffffcccccccceeeeeeeeccccccccfcfcfcfcfcfcfcfcecececececececec00aa00aa00aa00aaaaaaaaaaaaaaaaaa55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0
  | 4, 6 => 0xcccccccccccccccc00cc00cc00cc00ccffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00f0f0f000f0f0f000f0f00000f0f00000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcf
  | 4, 7 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaa0000aaaa0000000f000f000f000f000f000f000f000fffccffccfcccfcccffccffccfcccfcccfffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffffffccccffffcccc0000000000000000fefe0000fefe0000fefe0000fefe0000
  | 4, 8 => 0xfcccfcccfcccfccc0000000000000000aaaaaaaa00000000a0a0a0a000000000aaaa0000aaaaaaaaaaaa0000aaaaaaaaffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc
  | 4, 9 => 0xffffffff00000000ffffffff0f0f0f0fff00ff00ff00aa00ff00ff00ff00aa00fffff0f0fffff0f0ffffa0a0ffffa0a0ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f5555555555555555555555550000000000000000000000005555000055550000
  | 4, 10 => 0xffffffffffffffffff00ff0000000000fffcfffcfffcfffc0000000000000000ffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000
  | 4, 11 => 0x33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00cc
  | 4, 12 => 0xababababababababababababababababff00ff00ff00cc00ff00ff00ff00cc00f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff54545454545454545454545454545454
  | 4, 13 => 0xffffccccffffcccceeeecccceeeeccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff000000000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ff
  | 4, 14 => 0xfff00000ff000000fff00000ff000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000fefefefefefefefeaaaaaaaaaaaaaaaaffffffffffffcccc00000000000000000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000
  | 4, 15 => 0xfcccfcccfcccfcccf000f000f000f000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000a0a00000a0a00000fffffffffffffffff0f0f0f0000000000000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 5, 0 => 0xffffffffffffffff0000ffff0000ffffffffeeeeffffeeeeaaaaaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbb5555555555555555555500005555000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00aaaaaaaa00000000aaaaaaaaaaaaaaaa
  | 5, 1 => 0xffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ccccccccffffffffccccccccfffffffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33ff
  | 5, 2 => 0x333333330000000033333333ffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f0000000000000000555555550000000055555555ffffffccffffffccffffffccffffffcc
  | 5, 3 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeeaaaaaaaaaaaaaaaaffffffffffffffffffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa
  | 5, 4 => 0x3333333333333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefe
  | 5, 5 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa
  | 5, 6 => 0xffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff00000000000330033003300330033003300330033
  | 5, 7 => 0xfffffffff000f000fffffffff000f00000005555000055550000555500005555fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00
  | 5, 8 => 0xff00ff00f000f000ff00ff00f000f000ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffcccccccccccccccccc
  | 5, 9 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00
  | 5, 10 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000ffaaffaa00000000ffaaffaa00000000fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x280602404401c020040440280702004401c030040b40280902004401c0601404400c02004004
  | 5, 0, 0 => 0x160240d0100c5000070442509023500003044220680f50000a058210240450000700c2007c0b500016014090100c50000a01c030780b50000a074020641c5000030581106c0050000a0241a0100c50000a00c02064185000030481105c0050000a058150100c50001400c1104c00500003048110400f5000070380d0100c5
  | 5, 0, 1 => 0xa01c2c0100c5000070141a0100c50000700c020041c500007044250102350001400c110380050002b00c110380f50000a0242a0100c5000030582203c0c500016044170a40050000a01c030201c500003058170a00050000a01c190100b50000a00c270641c50000a01c0e0100c500003058110981850001604417000045
  | 5, 0, 2 => 0x70442c03c04500003058110880f50000700c110943650000a01c330100c500007044350b00f50000a01c340100b500003044170cc0050000a058090100c500007058210140450000a00c060241c500032028070380c500007058170100c5028030c4300641c60000700c250bc235000030482e0141c5000160142d0100c5
  | 5, 0, 3 => 0xa00c020ec1c50000a074110a81c500003048110880f50000a00c3c0ec1c50000a058220100c50000a00c110a81850000a0583b0100c50000a01c3a0100c500003044170680050003900c110381850001d048110141c50000700c2c0e00f500032028160240c5000030481101418500003058170dc0050000a048090100c5
  | 5, 0, 4 => 0xa01c030fc1c50000a00c0607c185000030483e0141c500016044220d40f50000700c020941c500003058170000c50000a00c090201c50003900c110f418500003044250ec23500007058250100c500007058050100c50000700c060141c50000a01c020780450000a0240e0100c5000030c0110941c50000704811004045
  | 5, 0, 5 => 0x3201c160140c50000a01c2a0100c500016044220a40f50000a00c111141c500003058220a00f500007058440100c50000a10c110a81c50000a0181f000045000160442203c04500007048050100c50004200c160442250000700c2508c0c500003058111040f50000a00c3e0a81c50000a0740607c1c500003044221000f5
  | 5, 0, 6 => 0x30082007c005000160441712c0050004a048110141c50000700c2c03c0c50000a00c020780050000a01c130100c500003048110040050000a01c210380450000a00c4907c185000070140e0100c50000a01c061200450000a00c470a81c50000a0382d0100c50004600c1604417500003044220b00f500003058220e00f5
  | 6, 0, 0 => 0x7058050a02907180002807038290700c60000a00c121481f07180001c110380d0700460002b0581107c0f01180001c03144110141c60000705805140290718000ac4f0581107c0f600039074160441f06180001c03058051381c60000a00c1103815071800028030483e0641c60000a0481107c181358001300a074120441f6000420ac030581107d80001c03044050e81c6
  | 6, 0, 1 => 0xa00c120445907180001c03044050681c6000140581107c0001180002803048111601860000a0481115c1c01180002803048110d018600003058111582d07180002803058550241c60000a150160440907180000c12044090341c600003058110142207180000c16044250ec1c60000a01c030f80e0718001300a00c110382d60002b00c1614c1f03d800028030583c0241c6
  | 6, 0, 2 => 0xa0483e07c29071800028071201a0100c600046028030581117d8000280700c061781c60000a00c020580907180000c160441f1740060000a00c160440917180001c03038280341c6000070445b0380d0718001300700c110140e60002b00c1607c2803d8000e4030581107c1860000a00c161680907180001c03038500341c60000a058110541c01180001c03044250681c6
  | 6, 0, 3 => 0x1400c1607c2800180000c11014090381c60000a01c030e81c03180000c16044250b41c60000a074120443407180001c651901107c2360000700c630440507180001c11038290341c600003058110142d0718000ac160441f0a40f60000a01c031880e07180002803058111841c60006000c120440507180002803058110241860000a00c020c034071800028110241a070046
  | 6, 0, 4 => 0x700c161b40507180001c6c0441f03c0460000a00c091401a07180001c4f1b01107c0f60000a1ac160440901180001c030586a0141c60004c01c160440501180000c16044091a41c60000a00c120446807180002803058150a01c60000a0481107c1c135800028160445b0541c60000a058480b4040318000e4030581119c1c600007058110146607180002803058500541c6
  | 6, 0, 5 => 0x7501c740440e07180002803058220700c60000700c6c14c1f03d80002807044730102360000a0581105429071800028030583b0700c60000a0587204409071800028070440e0901c60000a1c4030440e0718001300a01c030181f60000a00c090a01a071800028110245b0681c60000a07416044090718000280305809070706000140581107c2900180001c031bc111b81c6
  | 6, 0, 6 => 0x4c01c160440516d8001300a01c030380c60007b1300a00c16025800028030483e1781c6000071e8160441f07180002803048111e41860000a0ac030440e0718001300700c160145060000a04409068290718000287800c110381c600016044050241c011800028030581117c00600003048110141c0018001300a01c0304413600007058480140403180002877058111d81c6
  | 6, 0, 7 => 0xa01c16084480118000280700c110387f6000030580502450071800028031f8110241c60000a00c7d0440e07180013007058110142960000700c12044010718000280700c730a02360000700c160b80507180002803058110241c60000a00c11024130718000ac03058111780f60000700c160447c03d80001c030443a0341c60000a0581f024040318001300700c16014286
  | 6, 0, 8 => 0x4c028030483e07d8000280700c060d01c60000a01c030448407180001c160440520c1c60000a00c120448207180002807044730a423600003058110880d07180005003058111780060000700c162040507180002803048112001c60000a074120447907180000c160443b0341c60000a01c030081e07180000c16014090a01c600016044050245b071800028030240e0700c6
  | 6, 0, 9 => 0x700c110148907180001c160441712c1c60000a1e0160445b071800028160241c0100c60008800c6f044090718000280700c730bc2360000a21c160440907180001c03194110381c60004c01c030440e035800028030442a0700060002b00c160448603d8000280700c112141c60000700c160941c0318000e4030583e07c18600016044050242907180001c03058050700c6
  | 6, 0, 10 => 0x4c02803058110558000e41d0583e07c1c600007248160440507180000c110240e0341c60000700c020801f07180002803008120241c60000a01c110380f0118000e4030481107c1860000a00c1207c182458002404c01c160440560000a23c03044130018002388d0581107c1c600007230160445e01180022c03058110141c60000a0581117c4b0018000280700c112287f6
  | 6, 0, 11 => 0xa058090a41c031800028070443401036600016044090341c0118000280700c0625c1c6000070584803404031800028030483e0d01c60009600c16044090718001300a00c110241a60000a0580916c1c03180001c03058050100c60000700c111101a07180000c12044050b41c60000a058110244b07180002803048112541c60000a01c0304894071800028931dc1207c1c6
  | 6, 0, 12 => 0xa01c161f0040318000280713c110381c60000a01c1112c33071800028030481117c00600000028070380403140001c030481105c1c60004c028070581126d800028030583e0241c60000a00c110d09a07180000c16044440b41c60000a01c03018790718002640a00c020641c60000a260030440e0718000ac03058110d00f60000a00c110ec2a07180001c16190110141c6
  | 6, 0, 13 => 0xa238930581f07180000c652801107c2360000a01c0314c0e07180001c4f058111780f600003058090a00d071800058110245b0341c60004c00c16044050258000280700c111cc3660000a00c160441f27d80000c16024500341c60001400c160443400180001c030581106c1c60000a01c16278040318000280700c112741c60000a01c110381c011800028030481107c9c6
  | 6, 0, 14 => 0x700c1129c0d0718000280700c0e0a01c60000a01c1116c0e07180002807044350b01c60000700ca60440e0718000280700ca50381c600016044090a40d07180002843058110241c60000a00c112902a07180002803058620241c6000a300c160442607180001c03058a20141c60000a00ca104409071800028030442a0b41c60000a00c120440907180001c03048111f00f6
  | 6, 0, 15 => 0xac028030481107d800028070440e070ab60000a044090a81c01180002807058112a81c60002b00c160447903d800028030181f07000600003058110881c03d80000c30058110141c60000a01c110382907180001c160448603c0460000713c160448603d80001c03048050700c60000a00c120f87907180023874058a907c1c60000a00ca80442a07180001c03044050a81c6
  | 6, 1, 0 => 0xa00c090a85007180001c74058111787f60000a00c120444806180005003058111e40060000a2c4120441f0718000e403058112c01860004c02803058090318000280700c0e0bc1c60000a00c160442203d80001c03058440700c60000a01c03044af07180002807058090100c60000a01c020641c0118002b803058110141c60000700c6f07cad0318001d474058110241c6
  | 6, 1, 1 => 0x90028070440e071800028032e4110241c60000700c161540507180001c54058110141c600007058111f03503d80002803058110247f60000a00c16044b8071800028072dc160441f60000700cb60441f07180001c03058112d40f60000a00c16044b407180000c77048110141c60000a00c090a828071800028110245b0a81c60000700cb30440e07180001cb200c110381c6
  | 6, 1, 2 => 0x3058650440907180013003058110240d60000a00c30044bc07180001c030581101418600007044050681c01180002807008190a41c600007058112ec0f0118000280724c030381c60000700c02058050718000281d048111201c600003044050382d07180001c03058110145c60000a044090a82907180001c030585a0141c60000a01c030a81c031800028032e8110541c6
  | 6, 1, 3 => 0x4c0280700c1103980001c03014500681c600007048111780f011800028160440903c046000071ac1604405011800028030481107cc060000a0485207c29071800058110142d0700460000a00c6c04409071800028070442c0700460000700c16044052fd80000c16044052f81c60000a00c160442207180002803044092f41c60000a00c1207c180318000e4160441f060046
  | 6, 1, 4 => 0xc301c030581107d8000281d0481f0700c60000a01cc20441f07180001c03058111581c600007058720440507180001c030442a0341c60008e00c1604405071800028030181f0b41c6000072c8160445b07180001c03014280681c6000070440516c1a07180001c1d058110141c60000700c160141c1c18000280700cc10707060000a00c1611c09071800028031dc110a81c6
  | 6, 1, 5 => 0x160440516c2d071800028030382d0700c6000390581107c2906180000c120441f0341860007b1300700c1601580000c16014500b41c60000a00cc50440907180002803044090381c60000700c651881f08d8000280700c2c0a01c600007044050682907180026403058110981c600003058a00440507180002807058c40100c60000a00c1104c2d0718000e4030581f0a0186
  | 6, 1, 6 => 0x700c160442203d80005811014290b41c60000700c7e044050718000280700c061201c60000a0481f000040318000280700c193241c60004201c03058111f18003200700c110380f60000700c1604405071800028070442c0a41c60000a01c0331c1f071800028160445f000046000070581105c1c01180001c1607c050100c600003058113180d07180000c16014280b41c6
  | 6, 1, 7 => 0xa00c1614c090718000280700c2c0e01c60000a0c0110d01c0118000c807058111780f60001d0481107c0d0718001300a00c110242a60000a058110241c0118000284f058110241c60002b00c1107c1a03d8001300a01c03058cb60000700c050381c03180001c160447c03c0460000a01cca0440e07180002807058480100c60000002816024040314000c80a01c110381c6
  | 6, 1, 8 => 0xa00c12044cf06180000c16298110241c60000a00c162940907180001c160141c0100c6000070581105c2907180002807044ce0381c60000a00c110541a0718000288f00c110380060000721c160440507180000c110382d0341c60000a00ccd0440908d800028120441f3301c60001400c1107c1a001800028030585f0a00060004c0280700c0206580001c03058170a01c6
  | 6, 1, 9 => 0xa34cd2044090718000280700c130700c600007058111f02903d80002807058050100c60000700c020480507180034477058110141c60000a01c110cc1c011800028030c0111cc1c60000700cd00440507180002803058090a01c60000a058110245b0718000280700c210381c60003900c160445e0618000ac03058113100f60000700c161f02803d800028160445f0a4006
  | 6, 1, 10 => 0xa00c111cc3b08d80002807008340700460002b00c160444803d8001300700c110141a60000a00c120442207180001c160145b0700c60000a07412044cf07180002807058730100c60000a00c120443b07180002830044340a41c6000030581107cd50718000281604409070ab60000a01c930581f1fd800028030483e1201c60000a01cd40440e07180002816044090a41c6
  | 6, 1, 11 => 0xb200c160440907180001c030181f0341c60001400c160444800180000c11014090681c60000a00c770181f0718000e4033641107c1860004c0280700c110b180000cd8044050b41c60000a00cd70440e07180001c16014290700c60000700c16044d603d80001c1400c110381c60000305811014150718000280700c330a01c60000700c161f03803d8000280704811078046
  | 6, 1, 12 => 0x700c0e0341c0318000ac030581f03c0c6000390581107c1813580002803044730b423600090028160440907180002803058112d07f60000700c111f02c03d8000ac030581136c0f60000700c1104c0d0718000280700c021cc1c60000a00cda04409071800028160443b0901c60000700c160f80507180002807044330a41c60004c00c16044050b580000cb3058110241c6
  | 6, 1, 13 => 0xa00c1237c1f0718001300700c160441760000a00c020481f06180002803378110241c60000700c120442507180000003058110880f50000700c161880507180010807058111780460000700ca10440507180001c03048110141c60000a01c020d02907180001c0305811014dd60000a370030c0340718000289300c160241c60289300c1207c1c001c000280700ca90381c6
  | 6, 1, 14 => 0x700c160444407180002816044220d41c6000071d0e10441f1fd80a01c03008310641c70000a00cd80440907180002803058150700c60000a048110241c0118001ec0a01c030381c60001400c1607c000318000280700c1f3801c60003900c16044580618000e403058110d01860000a01c121200403180001c0304473094236000030581117c17001800050030588107c006
  | 6, 1, 15 => 0xa01c1617c0403180001c161782803c0460000a01c340102303180002803364110241c60000a074020481f07180001c16044250901c600003058e30441f03d8001300a00c300443460000a00c090681c0318000280703828070046000071941107c0408d80038803048110141c6000030483e07c0d0718001300a00c160440960000305811024170718000280703850070046
  | 6, 2, 0 => 0xa04811024290718000280339c1107c1c6000e600c160441f0718000280716c0e0a01c60000700c6c07c0f0318000280716c0e1401c60004c01c0305805031800028e500c110381c60002b00c1604405071800028e40481107c1c60000a00c1202428071800028120440916c1c600014248160441f0018001e003058110141c60000a074120441f06180002803048091401c6
  | 6, 2, 1 => 0xa01c0e1402907180001c03058110147f60003202816044090718000280700c0e1381c60000a00c110884007180000c161f4110141c60003202807058480318000280700c7308c0c60000a01c030d0c907180002807058e90100c6000c800c160440903d80000c16044150341c60000a00c1117c3300180001c03058e80141c60004c0280700c110cd80001c03044170cc1c6
  | 6, 2, 2 => 0xa01ceb0445b0718001300a01c030083460000a00c110383b07180002803044090cc1c60003900c16044790618003a8030481107c0f60000a00c120f8cf07180002803058113181c60000a01c0e0a02907180001c16044050d41c60000700cb90440507180000c110241a0341c60000a00c120441f06180000c16014090700c60000a3281604409071800028070581f0100b6
  | 6, 2, 3 => 0xa058110ec1c01180002803044093c01c60000700c6c0440507180001c03044730342360000a00c160840907180002803058111041c60000a00cef044090718000281d0481107c1c60000a058113380907180001c03044052f41c60000a00c16044ee071800028033b4110381c60000a00c1204467071800028070443a0700460002b00cec0441f03d8000280300819070006
  | 6, 2, 4 => 0xa01c031b40e071800028030442a0541c60004c028070440e01180028c0a00c110a81c60003900c16044f5061800028070440e1981c60000a00c16044f407180001c03058113cc1c60000a01c030e828071800028070445b0e81c60000700cf2044f1071800028d4058110241c60000a01c031403a071800028030440e0b41c60000a058110881c01180001c160440503c046
  | 6, 2, 5 => 0x9800c160440507180002807058f80100c60000a01c48038040318001300a00c120440960000a00c160882807180001c03048111101c60001400c16044e900180002803008f707c0060000a00c16044f6001800028030583b0a01c60001400c16044090718000e4030581f0609160000700c110382507180001c03314110141c60000a01c110e82907180001c03044050381c6
  | 6, 2, 6 => 0x700c650441f0d980001c16044050700460000a00cfc05809071800028032e8110241c60000713c160440507180000007058050100c50000a05811088290718001300a01c030382860004c028070445b03980000c120445e03c0063ec0a00c1204419071c00028033e81107c1c60000a058110ec290718001300a01c030385060000a044090381c0118003e40700c110381c6
  | 6, 2, 7 => 0x700ccd0440508d80002803058220e01c60000a00c16044fd071800028030240e0a01c60000a0440916c0e07180002803008190b41c60000a00c160ec2f071800028030240e1401c60004c028070440e0a580001c03058530141c60000a01c030181f07180002803058a90241c600003058090341c031800028030441f2f418600007058110941c011800028030483e07c186
  | 6, 2, 8 => 0x700c160142807180001c160440516c1c60000a01c030381c0318000e4030581107c9c60007b028030580907180000c160801107c0060000a01c1207c0402d80001c03058a50141c60000a01c110388307180000c16044170700060000a00c022801f0718000280700c113fc2360000a00c270481f0718000280700c810381c600003044050242a0718000280700cfe07c1c6
  | 6, 2, 9 => 0x9900c120440507180002816024280700460000a00ceb0440907180002803400110241c60000734cd20440507180002803044220b01c60003900c1107c1a061800028030581105c0060000a058091401c011800028030585f0dc0060000700c1605c370718003ec740481107c1c60000a0741107cbd07180001c03058250a01c60000a074120f81f071800028110240e0a41c6
  | 6, 2, 10 => 0xa01cd204502071800028030483e07c1c60000a00c110ec1c08d80002807248110381c60000a00ce1044090718001300a01c030443a60000a00c160243707180000c110141a0b41c6000901300a01c11039800404030581107c0f600007058110141c2ad80018003058110981c60000a01c030641c02d80001c16044250a41c600046050030581107d80001c16044050a41c6
  | 6, 2, 11 => 0xa00c110243a0718001300a00c160443b60000a00c1241c1f07180002803044094181c60000a0580916c280718002643900c110381c60000700c110380d071800028030442c0b41c60002b00c160441f03d8000280700c0e0100c60000a0580916c50071800028070581107d056000074101107c0f01180001c03058050e01c60000700c160942f071800028030581140c006
  | 6, 2, 12 => 0xa01c030cc37071800028030445f0680060000a01c640440e07180002816024280a41c60009001c160440507180001c03044170681c6000071d016045091fd80002816024500a41c60000700cda0440507180002803058091381c600007058113580f0118001300a00c16044226000ac0e4030581107d80002803044330700060000a01c0305908071800028030242a0700c6
  | 6, 2, 13 => 0xa00c120441e00180001c030447c0680f60000a01c033dc1f02d80001c9300c160141c60001400c160450c001800050031f81107c0060003900c160444806180002803058110541c600099028030442a07180000c160447c0880f6000071281604405071800050030581107c006000030581107d0b03d800028030481115c1c6000030581107d0a06180001c03044050b01c6
  | 6, 2, 14 => 0xa0581107d0f0718001300700c1604405600003058111f02d03d800028031dc020641c60000a00c110250e0718000280700ca20381c60000700cd80440507180000c110242a0341c600007048110141c01180001c03044250702360004c028030440903980001c030440e1101c6000030581105c2d07180002803044090681c60000700cde04405071800028030450d0b41c6
  | 6, 2, 15 => 0x3048200441f00180001c03048051401c60004c028160440901180001c160444407004600007058114400f0118000e4030581f0600c60000700cd90440507180002816044091981c60000a058790000403180001c03058110400f6000071bc1107cad011800028070581126c1c60000700c050681c0318001300700c160442560000700c020640d0718000280318c110241c6
  | 6, 3, 0 => 0xa2b8030440e07180001c12044050a41c6000f900c160440907180a00c310c01207c1c70000a01c030441f445800028030f81f2f41c60000a058480240403180000c160142d0700c60000a00c300440e07180000c16044050241c60000a00c161b4090718000280700c2c0700c60000700c160441700180001c03048050a01c600007048110145b07180002803048112c0186
  | 6, 3, 1 => 0x7058111102907180002803058114501c60000a07412044b0071800028070580e0100c60000732816044050718001300a00c160242860004c028160440916d8000c807058110141c60000a00d130443b07180001c03058440a01c6000070581116c44071800028070442a0700460000a00d12044090718001300a00c160245060000700c161404407180002803044330b41c6
  | 6, 3, 2 => 0xa00c1620409071800028070445b0a81c60000a01c030490807180002803048110401c60000a01c030a85007180002807058114541c60000a00c12044190618000280700c550381c60000700c110b00d07180002807150110381c60002b00c120441f03d800028120441f0600460004c02816044090a5800028030585f0000c60000a00c020d02d07180001c03058170700c6
  | 6, 3, 3 => 0xa01c110a82907180a01c030191607c1c70000a00c020c0190718000280700c110381860001400c120441f00180000c12044680341c60000a00c160241c03180001c03058210141c60000a01c030440e17180000c301941107c1c60000700c161f00f03180001c16044ce0141c60000a058110248307180023c03058110140060000a01c031680e0718000280700c2a0a01c6
  | 6, 3, 4 => 0x71d0e12a41f07180002803044092241c60000700d13044250718000291a058112901c60000a464120441f0718000280700c340700b60000a074120441907180001cd4058110141c60000a00c11038be071800238740581107c7f6000070445e0680f011800028030481f0a01860000a00d180440907180001c030581107d17600099028030181f07180002803048110541c6
  | 6, 3, 5 => 0xa01c030cc1c03180002807074110381c60000a01c030381c1c180002892058110241c60000a00c124741f07180001c74058114701c60000a01c6b0440e011800028030449d0b41c60000a0440e0b41c011800028120441f0a41860003900c16044cf0618002404c028160440960000a00c3c0242a07180000c160445f0340060000700c11038690718000291b00c300d01c6
  | 6, 3, 6 => 0xa00c1248c1f071800050030581148800600007044050381c01180002803280110381c600003058110240d07180002803058090100c6000070581107d2107180000cd7058110141c60004c01c030481101580001d200581147c1c60000a0741207c280718000280700c062c01c60000a478160441f071800058111782d03c0460000a01c720440e0718000288e00c110381c6
  | 6, 3, 7 => 0x70440516c0e07180002811038290b41c60000700c050385007180001c03058a90141c60004c01c030581111180000c12044050241c60000a058640440907180001c033f0160141c60000a01c1f0380403180002803038280b41c60000a0445b0382d071800000030581105c0050007b1300a01c0303980002803038500b41c6000030c0110d00d07180001c030086507c1c6
  | 6, 3, 8 => 0xa490030581107d80002803058a20241c60000a00c120f8b00718001300a01c030442a60002b00c6c0441f03d800028070441307004600007044050382907180002803044af0b41c60000a01c03018190718001ec0700c160141c60000a01c111cc2408d80000c16044091101c60000a01c0607c1c01180001c03044330341c60000a00c120445e06180001c030140e0a01c6
  | 6, 3, 9 => 0x700c110b01c03d800028030443b0681c60000a344770440e07180001c161780f0100c60000a00c110242a0718000281d048111781c600007058050a01c01180001c033ac110141c60000a00c1604409495800028070381c0100c60002b00c16044b003d80001c03400110141c60000700c020d00d0718000280700c110f41860000a01c870440e07180001c1601450070046
  | 6, 3, 10 => 0xa01c03059260718002580700c110381c60000700c110150607180001c160145b0a01c60000a01c5b0381c03180001c031941f08c0c6000070580516c50071800028070181f0a41c6000e500c1604405071800404160441f03c0460001400c16044b00018000280700c130a01c60000a00c110881a07180002803048090700c60000a00c110e82d07180001c03384110141c6
  | 6, 3, 11 => 0xa0483e07c1c01180002807044130a41c6
  | 7, 0, 0 => 0xa01c030d01c08c0c70007501c8d0581107c1c700007058640441f0341c70000a01c1614c1f0a41c70000a4a8160441f4a41c70000a00cd8044790b41c70000a00c020581f0b41c70000a01c161e4290700c70009902803048110641c70000a394030581107c1c70000700c74058110141c70000a01c033341f0a0237000c80ac030581107c0f700007058111e40d0700470000a01c03058114a01c70000a01c030581149c1c7
  | 7, 0, 1 => 0x4c01c03058650441f70000a01c030452e0681c70000a01c030441f4181c70004c02803058111e42d70000a01c1607c5b0a01c70000a01c030585f0700c70000a01d2d0581116c1c70000a01c9300c162c01c70000a01c160452c0700470000a01c6b0441f0680470000a00c160441f0b41870000700c16178280700f70000a01c160452b0a41c70000a0441f0682d0700470000a01c1607c5b1401c70007501c74058110d01c7
  | 7, 0, 2 => 0xa01c030581f1381c70004c0280700c160452f70000a01c03058114c81c7000990280700c110381c70000a00c77048111201c70000a0ac03058110d01c70000a238030441f0681c70000a01c03044f80681c70000a01c03058114c41c70000a01ccd0441f0a42370000a38803058110241c70004c0280700c1107cbd70000a01c1d0441f0681c70000a00c16045300b41c70000a01c0307c1a0707070000a01c03360114bc1c7
  | 7, 0, 3 => 0x4c0280700c6c0441f70000a01c12044b00700470000a00ca00441f0681c70000a00c16045340b41c700099028030481f0a01c70013301c030581107c1c70000a01c03058551201c7000ac0280700c160441f70000a01c54058111201c70000705811178290700f70000700c16045090341c70000a01cd33481f0a01c70000700c12044480341c70008f01c03058110141c70000a01c1607c500a41c70004c0280700c160d00c7
  | 7, 0, 4 => 0x7b1300a01c0307c1a70000a01c030581f4e01c70000a00c020481f0700070000a01c03058114dc1c70000a01c030585a1201c70000a23c030581148800700007050030481107c1c70000a01c03058114d81c70000a01c03360112c01c70000a1ac160441f0b40470000a01c1607c28070ab70000a01c03058e90700c70000700c161e4280341c70000001c03044050681c60000a26003058111781c70000a00c164d41f0b41c7
  | 7, 0, 5 => 0xa01c03058110d07f7000990e4030581133c1c70000a00c16044f80b41c70000700ccd058110141c70000700c16044cf0341c70000a01c03008161201c70000a00c111200e0b41c70000a00c16280112f01c70000a00c1f0a01a0b41c70000a01c03058111205c70013b0280700c1607c1c70000a074160441f0b41c70000a00c1607c2d0707070007b1300a01c030593a70000700c16045390341c7000000e4030581107c186
  | 7, 0, 6 => 0x7058111e4290341c7000000280700c110b01c60000a01c03058111201870000a01c4f058111781c70000a01c03058114fc1c70000a01c111201a0700470000a46c030c01607c1c70000a01cb10581107c1c70000a01c032c01a0700c70000a01c030593e07c1c70000a01c03058113fc1c70000a00c164f41107c1c700099028120441f0a41c70000a01c03058114f01c70000a01c030581f0700b70000a00d13044340b41c7
  | 7, 0, 7 => 0x4c0280700c1107c0e70000a0441f068290b41c70000700c160445f0341c70000a01d450581116c1c70000a01c930581f0700470000000c16044050b41c60000734c03058110141c70000a510770581107c1c70000a00c120441f03c0070000a01c0350c1107c1c70000700c110d00d0702370000a01c03048111f01c70000a508030481107c1c70000a01c115041a0700470000a01d400581107c0470000a00c164bc2d0700c7
  | 7, 0, 8 => 0xa01c03058115241c70000a01cde0441f0700470000a01d4800c110d01c70000a00c770481f0700c70000700c16044053e01c70000a01c0344c110381c70004c0280700c120454770007b1300a00c1607c2d70000700c11120050381c70000a01c03048b00a01c70000a01c0305811120bf70000a00c16044482f81c70000a00d460441f0b41c70004c0280700cc50441f700046028030481107c1c70000700c77058110141c7
  | 7, 0, 9 => 0x700c160454e1781c70000a01c6b058111200470000a058111202d0700470000700c16194110d01c7000a302803058110241c70000a01c035341107c1c70000a01c030581107d4c70014b0280700c110381c70000a00c162c02d0700c70004c01c03058110d00d70004c0289800c160441f70000a01c03048a907c1c70000700c1207c0d0700c70000700c16044481a41c7000c801c031b01107c0f70000a01c030454a0681c7
  | 7, 0, 10 => 0xa00c1107c090381c70000a01c03058114081c70000a01c1d058111201c70000a01c03058480707070007501c74058111e41c70000a01c12044b00a41c7000750280724c1607c1c7000030c0160441f0341c7000f901c03058113e01c70000a01c03120500681c70000a01c6b0581150404700090028070581f0a01c70000700c160454f0341c70000a058115042d0700470000a00c16044090541c70000a00c160441f0b41c7
  | 7, 0, 11 => 0x4c0280713c160441f70000a01c4f058112181c70000a01d520441f5441c70000a01c12044190700470000a01c161c8111201c70000705003058114881c70000a00c7e0441f0b41c70000a23803058111201c70000a01c03058113101c70000a01c160441f1981c70000700c16044e90341c70000a00d50058110241c70000a01cd80441f070047000c801c03058112c00f70000a01c03120280681c70000a01c111205b0681c7
  | 7, 0, 12 => 0xa01c1f0681c0100c70000a00c160454a0b41c70000a00c16280111201c70000a0ac03058111e41c700000028030581117c0060007b0280700c1207c1c70000a01c03008110641c70000a01c160441f5541c70000a01c030441f5501c70000a01c160443403c0470000001c030581105c1c60000700c16044050700f70000a00c16045530b41c70003202807058112c01c70004c028070581107c0470000a01c1604486070047
  | 7, 0, 13 => 0x4c0280700c160452b70000a01d580441f0700470000a55c030581107c0070000a00c16120500b41c70000a01c03059300700c70015601c030581107c1c70000a01cd90441f0700470009902803048111781c70004c0280700c1614c1f70000a01c033781f0a01c700003058114bc2d0341c70000a01c111201a0a41c70004c0280700c161e40c70000705811120050700470000a01c030581f0600c70000700c112c01a0341c7
  | 7, 0, 14 => 0xa01c030581107cc070000a01c161481f0a41c70000a00c120441f070007000f901c030581107c1c70000001c03058111f00f60000a01c1207c280700470000a344160441f5641c70007501c74058a907c1c70004c0280700c110381c70000a01c161201f0100c70000a01c930581f0a41c70000a01c160445e070ab70000a00c16120280b41c70000a058111205b0b41c70000a344770441f0681c70007b1300a01c03058487
  | 7, 0, 15 => 0x3058112c02d0341c70000a0581f0b41c0100c70008800c6f0441f0b41c70004c0280700c1607c5070000a01c03058115041c70000a00c160455b0b41c70000a01c03048190a01c70000a01c160455a0a41c70000a01c03058111e47f70007b0280700c1651c1c70000a01cde0441f0a41c70000a01c033601f0a01c70000002803058110241c6000031dc120441f0341c70000a00c111781a0b41c70000a0581107c09070047
  | 7, 1, 0 => 0xa01c16044ce2c01c70000a05811120290b41c70000700c16120051401c70000a01c031f8111201c70000a01c160455a070ab70004c028070581107c5b70000a23c03058112c000700000028030c0110d01c60000a574030581107c1c7000423200700c160441f70004c01c03058111780f70000a01c03048110241c70000a01c03048115701c70000700d131941107c1c70000a01c6b0581f0100c70000a01c033341107c367
  | 7, 1, 1 => 0x9002807058115881c70000a01c03058112d41c70000700c16048110141c70000a238030581f0700c70000a01c03058f80700c70000700c16120050a01c700007058111200516c1c7000c801c4f0581107c0f70000a01c031200e0700c70000a01c03048115841c70000a01c1d0581f0700c70000a01c03045302241c70000a0581107c2d5801c70000a00c1d0481107c1c70000a57c030441f0681c70000a01c160455e070047
  | 7, 1, 2 => 0xa00c162801f0700c7000c801c030585307c0f70000a01c16044860a41c70000a01d660581107c1c70000a00c16045650b41c70004c0280734cd20441f70016401c030581107c1c70000700c020581f0341c70000a01c12044190a41c70000a00c020481f0b41c70000a01c033641f0a01c70000a01c160447c0d41c70000a01cd80441f0a41c70000a00c160441f58c1c70000a26003058110d01c7000c801c160441f03c047
  | 7, 1, 3 => 0xa00c1607c090a01c70004c028070581107cab70000a0581107c0916c1c70004c01c03058111e40d70000705811120050a41c70000a4b403058110241c70000a01c1f068290700c7000990e4030581107c1870000700c160441f0341870000001c03058050700c6000070441f0680d0700470000a00c1607c091401c70004c028070581107c2970000a00c16044090702370000a00c120441f0716770004c2640a00c120441f7
  | 7, 1, 4 => 0xa01c87058111201c70000a01c16044bb0700470000a01c030581f5b01c70004c028030441f0682d7000000280700c110cc1c60000a01d1b5ac1607c1c70000a01cd90441f0a41c70000a00d6a0481107c1c70000a00cd80441f5a41c70000700c16045300341c70000a01c030581f1fd6870009002807058111781c70000a01c4f058110d01c70000a01c03058a907c7f70000a01d1b00d130d01c70000700c16194111e41c7
  | 7, 1, 5 => 0xc801c030581f0a00f70000700c165c8110141c70000a01c165041c0100c70000a01c1607c000100c70000a01c031f88107c1c70000a01c1207c280a41c70000a00c16045220700070000a01c16045710700470000a5c0030481107c1c70000a01c161201c0100c70008801c031bc111201c70000a01c030f81f0681c70000a01c160441f20c1c70000a01c160456f0700470000a01c030456e0681c70000a01c165b41f070047
  | 7, 1, 6 => 0xa0581f0a42d0700c70000a01c031f81f0700c70000a00c160441f5dc1c7000071ac160441f034047000160441f0b40d0700470000a46803058110241c70000a01c03044130700070000a01c160447903c0470000a01c03058110141c70017601c03058110141c70000a01c03058115d41c70007501c743841107c1c7001740280700d730441f7000d101c03058110141c70000a01c9300c161781c70000a0581107c090a41c7
  | 7, 1, 7 => 0xa01c160841f0700470000a01c030481f0700b7000990e41d0581107c1c70004c0280700c160456270000700c111200e0341c70000700c1f0a01a0341c70004c0280700c12044b0700007074160441f0341c70000700c1607c0d0707070000a01c03008121201c70000a01c160455e0a41c700032028070581f0a01c70000a34477058111201c70000a23c160441f0000470000705003058112c01c70000a01c03058110941c7
  | 7, 1, 8 => 0xa5f8030581107c1c70000700c165f4110141c70000a01c120445e0700470000a01d7c0441f0a41c70000700c16348110141c70000a01c160457b0700470000a00c160f81f0b41c7000030597a0441f0341c7000c801c160441f0a40f70000a01c030594a0700c70000a00c120441f071797000000280700c020d01c60000a01c03058115e01c70000700d13044340341c70008e00c160441f0341c70000700c16044f80341c7
  | 7, 1, 9 => 0x4c0280700c111201a70000a51403058110241c70000a01c160441f3301c7000070441f068290341c70000a01c161205b0700c70000700c16044053c41c70000a00c16045820b41c70000a00c111e41a0700070000a00c16045810b41c70000a26003058116001c7000901300a01c160441f700003058a00441f0341c70000a01c03360111781c70000a01c030441f5fc1c70000a01c031881f0681c70000a01c030441f2241c7
  | 7, 1, 10 => 0xa26003058111e41c70000a00c16044480541c70000a01c921f81107c1c70000a23c030581f0a00070004c0280724c030581f70000a01c033841107c7f7000030581f0a02d0341c70000a01c031781a0700c700184028030481107c1c70009902803048110d01c70000a01c030581133c1870007b1300700c1607c0d70000a01c030581160c1c70000a01c920581107c1c70000700c16044050700470009601c03058111201c7
  | 7, 1, 11 => 0xa00c161881f0b41c70000a00cd8044480b41c700007058115040d0700470000a01c160441f61c0470000700c160441f0341c70000a01c16120290700c70000a00ca10441f0b41c7001861300700c160445e70000a00c120441f0b41c70000a00c160481107c18700007058111200d0700470000a058a01901107c1c70000700c162c00d0700c70000a01c1604434070ab70000a01c030581f6141c70008801c031bc1f0700c7
  | 7, 1, 12 => 0x700c160445e0718a7000160441f0a42d0341c70007501c03058110141c70000700c7e0441f0341c700007050160441f0700470000a344770581f0700c70000a01c030485e0a01c70000a00c11120090681c70000a23803058114241c70000a01c03048113101c70000a01c030597b0a01c70000a624030581107c1c70004c0298801c030581f70000a00c110d01a0b41c70004c0280700cde0441f7000990e4030581107c1c7
  | 7, 1, 13 => 0x700c160454a0341c70004c0280700cd80441f70000a01c160841f0a41c70000a634770581107c1c70000a01c03044346301c70000a00c161782d0700c7000c80280700c110381c70004c028070481107c0470007501c740441f0681c70000a01c030583e1201c70000a01c030581162c1c70000a01c4f058111e41c70000a00c1107cbd0700070009902803058110241c70000a23c160441f0a40070004c02803058111202d7
  | 7, 1, 14 => 0xa01c120445e0a41c70000a01c030581163c1c70000a01c03058116381c70000a01c160457b0a41c70000a00c16045470b41c70000a01c03058110881c70000a01c1d0581133c1c700000028070440e0700460004c0280700c120441970000700c120441f0141c70000700c160441f1741c70000700c160440516c1c70000a00c020c01607c1c70000a01c03058110ec1c70000a01c161901107c1c70007b0280700c162c01c7
  | 7, 1, 15 => 0x1c160445e03c0460004c02807648160441f70000700c16120280341c700007058111205b0341c70004c01c03058111200570000a074160481107c1c70004c0280700c1f0680c70000a01c160449e070047000070e4160441f03c0470000a0ac030441f0681c70000700c16120500341c7000c801c03058111780f70000a01c160447c07004700191028030481107c1c70004c0280700c160448670000a01c03058116401c7
  | 7, 2, 0 => 0x7050030581f0a01c70004c0280700d940581f70000a01c03284111201c70019301c03058110141c70000a01c03048111201c70000700c111781a0341c70009002807058110d01c70000002803048110241c6000751d0160441f0b41c70004c028070581151c0470004c0280700cd90441f70000700c16044050a41c70000a01c162c0280700470000a01c0305811120dd70000a01cfc0581f0700470003202807058111781c7
  | 7, 2, 1 => 0xa01c030441f0687f7000000280700c0e1401c60004c028030581107c0970000a00c160440e0b41c70000705811120290341c70000a00c16045220b41c70000a00cd807c2d0700c70004c0280700c1207c2870000700c160441f1101c70000a01c030599607c1c70000a01c162a41f070047000070581f0341c0100c70000700c160455b0341c70000a01c03058116541c70000a01c03048115041c70000a01c03058621201c7
  | 7, 2, 2 => 0x700c020481f0341c70000a01c030587c0a01c700007050160441f0a41c70000a01c030441f6681c70000a01c166641f070047000d11dc160441f0341c70004c028030581f0b40c70000a01c030441f6601c70000a00c770081207c1c70000a00d13058110241c7000000280700c0e0a01c600000028070445b0381c60000a01c03058114e41c70000305811120050241c70000a01c9300c160d01c70000a01c030581165c1c7
  | 7, 2, 3 => 0xa38803048111201c70000a01c16044ce1781c70007b028070581f0700470000a23c03058111780070000a01d9b0581107c1c7000c801c03058112180f700003058111782d0341c70009902803048111e41c70004c028070481107c2970000700c16045650341c70000746c03058110141c70000a01c03044090381c70014b02803058110241c70000a01c030589e0a01c70000a00d130c0110d01c70004c0280700c160455e7
  | 7, 2, 4 => 0xa00c111e41a0b41c70000a01c03360110d01c70000a01c030488107c1c70000a01c160447c0a41c70000a00c160441f0b47f70000700d9f058110141c70000a678070581107c047000321300a01c160441f70000a01c120443407004700000028070440e0a41c60000700c16044050381c70004c0280700c1651c2870280724c030581f0700080000a01c1604479070ab70000a674030581107c1c70000700c160441f6701c7
  | 7, 2, 5 => 0xa01c030d01a0700c70000a01c030452f0681c70000a1e003058111201c70004c028070581151c2970000a01c162c0280a41c70000a01cfc0581f0a41c70000a01da200c1607c1c70000a01c160441f6841c70000a01c030456e2241c70000700c161bc110141c70000a01c03008110d01c70000700c650441f0681c70004c01c030441f0680d70007501c74058111201c70000a01c160449e0a41c70000a01c03059a007c1c7
  | 7, 2, 6 => 0x33601107c2d0341c70004c0280700c161200c70000a01c162a41f0a41c7000070581f0a40d0700c70000a01c03044e904c1c70000a01c16044090700470000a01c160455c0700470000a00c12045a707c1c70000700c16194112f01c70000a0ac03058111201c70000a00c161e41c0000c7001a600c160441f6941c70000700c6f0441f070ad70000a00c160441f6901c70000a01c03048110141c70000a00c300581168c1c7
  | 7, 2, 7 => 0xa01c03058113581c70000a01c030581107daa700003058650441f0b41c70000a2b8030581107c1c70004c00c160441f0b40d70000a01c03048111cc1c70000a6a4030581107c1c70000a01c54058113e01c70000a01c030587c0e01c70000a01c036a0110381c70000a01c16045610700470004c02803058110241c70000a01c1107c1a03c0470000a01ce10441f0700470000a01c114c01a0700470000a01c03058113a41c7
  | 7, 2, 8 => 0x700c16045810341c70000705003058111781c70000a00c161f4111201c70000a00c160452f0b41c70004c0280700c160841f70009002807058111e41c7000901300a01c120441f70000a01c030580607c1c70019100c160441f6b01c70000a00c1107cbd0b41c70000a01c03059ab07c1c7000990e4030583e07c1c7000e201c03058110141c70004c02807058113381f70000700c160f81f0341c70000a01c03048340a01c7
  | 7, 2, 9 => 0xa00c6c0441f0b41c70000a01c3900c110381c70000a01c032e4111201c70004c0280700c120445e70000a01c920481107c1c70000a00daf0581107c1c70004c0280700c160457b70000a00c16120090700c70007b028070581f0a41c70000a01c03058116b81c70000a01c03058116b41c70000a01c03058111207f70000a01c03058111101c70000700c16045820341c70000a388030481f0700c70000a00c160d02d0700c7
  | 7, 2, 10 => 0xa00c770481107c1c70000a01ce40581107c1c70000a01c030447c0b01c70000a0ac030581136c1c70000a01c03058090a01c70000a01c160440916c1c70000a01c9300c161e41c70000a01c030595c0a01c70000a01c03058116c01c7000c801c03058110d00f70000a0581107c2d03c0470007501c740581f0700c7000000280700c110e81c60000a01c12044340a41c70000a01c1d0581107c1870000a01c03058091401c7
  | 7, 2, 11 => 0x901300a01c160454770000700c161881f0341c70000a01c030580e0700c70000a01c16045b30700470000a01c540581107c1c7000990e4030481107c1c70000700ca10441f0341c70000a01c03059610a01c70003202807058110d01c70000700c120441f0341c7001b20280700c110381c70000a01c033841f0a01c70000a01c16044c403c0470000a01c160441f2b40470000a01c034c0280681c70000a6c4030581107c1c7
  | 7, 2, 12 => 0x2803058110ec1c60000a01c160445f12c1c70000700c16194111201c70000a01c16044090a41c70000a01c160455c0a41c70004c01c03058111200d70000a01c16045b70a41c70000700c16045b60341c700003058111e40d0700070000a00c303341107c1c70000a0ac030581f0700c70000700c110d01a0341c70000a260030441f0681c70000a01c16044730901c70000a01c166d41107c1c7001b40280700c160441f7
  | 7, 2, 13 => 0xa00cc50441f0b41c70000a00c163dc1107c0070000a0593d0441f0700470000a00c120441f070187000070581107db90340470000a01c16045610a41c70000a634770481107c1c70000a00c1107c0e0b41c70000700c161780d0700c70000002803058110881c60000a01ce10441f0a41c70000a01db83481107c1c70000a01c03044482f41c70004c02807058112c00470000a01c12044790700470000a01c114c01a0a41c7
  | 7, 2, 14 => 0xa01c03058116fc1c70000a6f80700c110381c70000a01c030581107c1870000a6f4030581107c1c70000700c16045470341c70007501c160441f6f01c70000a01c1107c1a0700470004c029bb01c160441f70000a01c4f0441f0681c70000a01dba0581107c1c70000a01c161906207c1c70004c01c1400c160441f70000a00c020c01207c1c70000a01c121901107c1c70000700c120454a0341c70000a01c03360111e41c7
  | 7, 2, 15 => 0xa01c03058117081c70000a01c16044ce0d01c7000001300a01c030440e60000a704030581107c1c70000a01c0314c1f0681c70000305811120090341c7000901ec0a01c1607c1c70000a23c03058110d00070000a01c160444803c0470000a01c03045c00681c70000a01c031e41a0700c7000ea01c030581107c0f7000e200c120441f0341c700003058110d02d0341c70000a01c031b0111201c70000a01c030581f1fc0c7
  | 7, 3, 0 => 0xa13c160441f0b41c70000a01c030593507c1c70000a01c160441f0103670000700c160441f1a41c70004c0280700c160449e70007b0280700c161781c70000700d50058110141c70000a00c160483e07c1c70000a01c03058114401c70000700c1107c050381c70004c0280700c160447c70000a00c12044b00700070000a01c16044bc0700470000a00c160441f2f81c70000a01c92058114881c70000a01c160454103c047
  | 7, 3, 1 => 0xa00c160441f2681c70000a00c161e42d0700c70000700c111781a0700f70002b00c160441f0341c70000a01c03058114b81c70000a01c0307c500681c70000a01c16045b30a41c70000a00c1638c1107c1c70000700c160440e0341c70000a01c030581119c1c70000a01c6b0581107c0470000700c16045220341c70000a0581107c2d0700470004c0280700c162c02870000a01c03048790a01c70004c0280700cfc0581f7
  | 7, 3, 2 => 0xa01c161c81107c1c7000fb028030481107c1c70000a00c1614c1f0b41c70000a01c03314111201c70000a238030581107c1c70000a01c03058113e01c70000700c161941f0700c70000a00c16044090981c70000a01c03044480381c70000a01c16178280700470000a01c1107c5b0681c70004c0280700c162a41f70000002803044090381c60004c01c030581f0340c70000a01c1d0581107c1c70000a01c16044c4070047
  | 7, 3, 3 => 0x1c03058110141c60000a01c030481117c1c70000a00ccd0441f0b4237000070581107c050700470000a26003058111201c70000a00c162801107c1c70000a01c6b00c110381c7000c801c03058111e40f70000a01c030592f0700c70004c02807058112c02970000a01c030581170c1c70000a01c12044790a41c70000a01c03008cd07c1c70000a00c160452b0b41c70000a01c0307cbd0700c70000a00c165e81107c1c7
  | 7, 3, 4 => 0x705003058110d01c700003058111782d0700f70000a01c1107c1a070ab70007b1300a01c030581f70000700c111e41a0341c70007501c74058114241c7001741300a01c030443470000a01c1607c0f0100c70000a00c1607c500b41c70000700c160441f0347f70000a01c035181107c1c70000001c03058110941c60000a01c031b01f0700c70003202807058111e41c70000a00c30058116041c70000a01c1107c1a0a41c7
  | 7, 3, 5 => 0xa00c12044190700070000a01c03058117181c70000a01c16045410700470000a00c16044090681c70000a01c03058c40a01c70000a01c16044480700470000002816044090700460000a01c4f058111201c70000a01c16044bc0a41c70000a01c167141107c0470004c0280700c120443470000a0481107c1c0000470000a01c03058117101c70000002807058480100c60000a0581107c5b0b41c7000c802803058110241c7
  | 7, 3, 6 => 0x1c81300a00c120441f700003058111e42d0341c70000700c1607c050a01c7000070581107c0516c1c70000a01c0307c0e0700c7000074b403058110141c70008f050030581107c0070000a0581107c290b41c70000700c1607c051401c7000ea028030481107c1c70000a01c03058531201c70000a01c03045c70681c70000700c16044050702370004c028070581f0a00470000a01c03048113a41c70000a34cd20441f0b41c7
  | 7, 3, 7 => 0xa01c16044ce1e41c70000a00c16045cb0b41c70000a01c03044050381c70000a01c16178280a41c70000a01c030581154c1c70000a23c03058111e40070004c0280700c160440970000a3700700c110381c70000a01c16044c40a41c70004c0280700c160455c7001c802803058111e41c70000a00c770441f2f41c70000a01db80441f071ca70000a0581107c2d070ab70000a00c120441f071c970000a01c033141f0700c7
  | 7, 3, 8 => 0xa260030581f0700c70000700c160452f0341c70000a0ac033b01107c1c7000901300a01c16044b070000a01c160441f7300470000a00c120452f0b41c70004c0280700c160456170000a00c11120090a81c70004c0280700ce10441f70000a01c03334111202370000a01c030181207c1c70000a01c030440e0700070000a01c03044b02241c70000700c1107cbd0341c70000a01c03058115281c70004c0280700c114c01a7
  | 7, 3, 9 => 0xa01c160444816c1c70000002803058090a01c60000a01c03044730381c700000028160440916c1c60000a01c92058112c01c7000070581107c050a41c70000a740160441f73c1c70000a01c03058117381c70000a00c1207c280700070000a23803058117341c70000700c16298111201c70000002803058091401c60000a01c03058a51201c70000a1d0770481107c1c70000a01c03058114247f70000700c160d00d0700c7
  | 7, 3, 10 => 0xa01c4f0581f0700c70000a01c870581107c1c70000700c160441f7540f70000a01c030583e07c1870000700c1607c0d7501c70000700c16045d30341c70000a01c162041f070047000070581107c0d03c04700007058651901107c1c70000a01c03059410a01c70000a748030581107c1c70000a01c160454116c1c70000700c6c0441f0341c70000a01c03059d107c1c700090028070441f0681c70000700c160445e03c007
  | 7, 3, 11 => 0xa01c160441f5801c70000a01c16044050700470000755c030581107c0f70000a01c16044480a41c70009902803048111201c70000a00cd8045340b41c70000002816044090a41c60007b0280700c160d01c70000a01c03058117601c70000a01c9300c1f0681c7000990e403058112c01c70000a01cd3348111201c70000a0481107c290700070000a00c12044b00b41c70000a01c03049d707c1c70000a758030481107c1c7
  | 7, 3, 12 => 0xa01c16044730700470000700cc50441f0341c70000a00c111201a0b41c70000700c1107c0e0341c70000a00cf70481107c0070000751403058110141c70000a01c030581176c1c70000a00c773141107c1c700090028160441f0b41c70004c0280700c16045b370000a344770581107c1c70004c028070581f0a02970000a01c030441f7681c70000a01c1604448070ab70000a01c16045410a41c70000a01c03058117641c7
  | 7, 3, 13 => 0x30481107c0d6941c70000a57c030581107c1c70000a01c03778110d01c70009800c160441f0341c70000a01c160441f7741c70000a01c1d0583e07c1c70000a24c030581f0b41c70004c0280700c120447970004c4ec0a01c030581f70000a01c1107c890700470000a00c120441f7701c70000a01c033341f08c0c70000a01c030481107c1870000a01c160d0280700470000705003058111e41c70000a01c16190112c01c7
  | 7, 3, 14 => 0xa00c160447903c0070000a01c03058050a01c70000a01c160440516c1c70004c0280700c160453a70000a00cde0441f0b41c70000a01c037841607c1c70009601c030581107c1c70004c02807058111780470004c0280700c1107c1a7000fb01c740581107c1c70000a01c03058051401c70000a01c1607c5b0700c70000a00c166a0110241c70000a01c030581f7800c70000a01c030581177c1c70000700c161781c03c0c7
  | 7, 3, 15 => 0xa01c6b0481107c0470004c0280700c16044bc70000a01cd33481f0700c70000a0481107c2d0700470000713c160441f0341c70000a00c160441f0541c70000a238740581107c1c70004602803058111e41c70009901c03058110141c70000a01c030581107de470000a01c162041f0a41c70000700cb3058111201c70000a01c030581f78c1c7000072c803058111201c70000a788030481107c1c70000700c11120050681c7
  | 7, 4, 0 => 0xa0e403058110241c70000a00c12044190b41c70000a624160441f0700470000a01c030581f7a81c70009002807058111201c70000a01de90581107c1c70000a01c03058730a01c70000a01c037a01107c1c70000a00cd80441f0b41c70000700c16045e70341c700099028030481f0700c7000990e4160441f0700470000a00c160441f7981c7000070581107c0d0700470000a01c030581f7941c70000a01c03368111201c7
  | 7, 4, 1 => 0x1eb028070581107c1c70004c028030581107c2d70000a00c16044590b41c7000880280700c110381c70000a00c16044860b41c70000700c1614c1f0341c70000a00c1107c090681c70000a01c0307c282241c70000a238030481107c1c70000a01c03048113e01c70000a00c120445e0700070000a01c1607c1c030ab70000700c161e40d0700c70000a01c16044050a41c70000a01c1d0481107c1c70000a01c030481f070707
  | 7, 4, 2 => 0x4c0280700c161782870000a01c920581f0a01c70000a00ca00481107c1c70002b00c160441f0700f70000a01c9300c161201c700007058115280d0700470004c0280700c16044c470000a00dee0481107c1c7001b202803058110241c70000305811120050b41c70000a00c1f0682d0700c70000700c160452b0341c70000a01c03058115b81c70000a01c03045ed0681c7000901300a01c1607c2870000a01c167b01107c1c7
  | 7, 4, 3 => 0x7b0280700c161e41c70007b1300a01c030481f70000700c1607c500341c70000a01c03378111201c7000c801c030441f0680f70000700c167c41f0341c70000a01c1107c890a41c70000a01c030440e0b41c70000a01df00581107c1c70000a01c160d0280a41c70000700ccd0441f0342370000001c03048110141c60000a00cd90441f0b41c70000a00c162806207c1c70000a01c16044730a41c70000a7bc030581107c1c7
  | 7, 4, 4 => 0xa01ccd1901107c2370000a01c12045410700470000a01c16045090700470000a01c12044480700470000a7c8030481107c1c70000700d13058110141c70000a01c030440e0341c70000a788770581107c1c70000a0ac030581107c0f70000a01c03048b00700c70004c0280705811178297000990e4030581f0a01c700032028070441f0681c7000070581107c5b0341c70004c01c030581107c0570000a00c1207c280b41c7
  | 7, 4, 5 => 0x75238740581107c1c70000a01c030581115c1c70004c028030481107c0070000a01c161e4280700470000734cd20441f0341c70014b01c03058110141c70000a01c16045f50a41c70000a00c160455e0b41c70000a00c30058112c01c70000a6f803058110241c70000a00c120441f7d01c70000a01c03360111201c70000a01c16045950700470000a01c03058730bc1c70001400c160441f070007001c8029f300c160441f7
  | 7, 4, 6 => 0xa01df70581107c1c70000a01c031201a0700c70004c0280700c160454170007b1300a01c030594770000a01c161901f0a01c70000700c16528280341c70004c0280700c16044487000990e4160441f0a41c7000c800c160441f0b40f7000001300a00c1604409600090028070581f0700c7000070581107c290341c70009900c120441f0341c70000a01c030581107df670000a0481107c290b41c70000001c03058111101c6
  | 7, 4, 7 => 0x30441f0682d0341c70000a01c03364111201c70000748003058110141c70003900c160441f03c00700032028071ac160441f70000a050030581107c0070000a01c03048115281c700032028160441f0b41c7001420e4030581107c1c70000a01c160441f6e4047000c801c03058113100f70000700c160441f7e41c70000a01c030581107df87000070581107c0d070ab70000a01c16044cf070047000030581107c050241c7
  | 7, 4, 8 => 0xa01c03058117f41c70000a01c160445f0700470000a01c03048480a01c70000a01c120444816c1c70000a00c301bc1107c1c70000a404030581107c1c70000705811528290341c70000a01c110d01c0102370000a01c113381f0681c70000a01c160441f4940470000a01c03058117f01c70000a01c03048481401c70000a23c030441f0680070000a01c03058117ec1c7000901300a01c160456270000a01c037e81107c1c7
  | 7, 4, 9 => 0x4c02807058110d00470000a238030581107c7f70000a01c1207c1c0100c70004c01c03058110141c70000a01c030445e2241c7000000280700c110a81c60000a00c161202d0700c70000a00c77048112c01c70007501c740581107c1c70000a34477058116081c70000a01c166801f0700470000700dff0441f0341c70000a00c16044480241c70000a01c033781f0700c70000a01c030841f0681c70000a7f8030581107c1c7
  | 7, 4, 10 => 0xa01c92058111781c70000a01c03384a907c1c70000a01c03048190700c7000c801c03058111200f70000a01d040441f0700470000a01c16045090a41c70000a1e0030581107c1c70000a01c033601f0700c70004c0280700c162041f70000a01c032e4113e01c70000a01c12044480a41c70000700c6c0441f0700f70000a01c030441f8001c70000a1ac03058110241c70000700c12044b00341c7000901300a01c160445e7
  | 7, 4, 11 => 0x28030481107c1860000a01c030d0280702370000a01c03058114701c70003202807058111201c70009001c160441f0341c70000a01c03044730702370000a00c160841f0b41c70000a01c161e4280a41c70000a344770481107c1c70000a01c16044e90700470000a01c03058118041c70000a01c031d0110381c70000a0ac030581107c1c70000a01c8c0581107c0470000a058113381f0b41c70000a0c0160441f070047
  | 7, 4, 12 => 0x990e403058111781c70000a810030581107c1c70000a00c12044340700070000a01c16044cf0a41c700099028030481133c1c70000700c6f0441f80c1c70000a01c030585f0a01c70000a01c16044d60700470004c0280700c160460270000a00c120445e0b41c70000700c111201a0341c70000a00c160457b0b41c70004c0280700c160440570000700c16120050700c70003202807058115041c70000a01cca058111201c7
  | 7, 4, 13 => 0xa01c030581107c7f70000a00c160441f42c1c70004c0280700c160447370000a00c16044790717970000a00c161f41107c1c70000a01c160460807004700007050030441f0681c70000a00c16044820b41c70000a058114bc2d0700470000724c030581f0341c70000a01c0381c1107c1c70000a818030481107c1c70000a814030581107c1c70000a01c03058112c01870000a01c112c01a0700470000a01c033641f0700c7
  | 7, 4, 14 => 0x3058652801107c1c70000a00c16044050241c70000a01c16190111781c70000a37003058110241c70000a238038281107c1c70000a01c160445f0a41c70000a00c160447c0881c70000a01c032e41107c1c70000700cde0441f0341c70004c0280700c1107c8970004c0280700e090441f70000a00c1607c090700c70000a23c0700c110381c70004c0280700c160d02870000a01c03058117187f70000a01c110d029070237
  | 7, 4, 15 => 0xa01c6b058112c0047000000281d0481107c1c60000a058112c02d070047000070481107c0d0700470000a01c16044ce1201c70000a834030581107c1c70004c02807248160441f70000a23c03058111200070000a01c030447c0681c70000a01c03058111b81c70000a01c03058e90a01c700003058111202d0341c70000a00e0c0481107c1c70000a1dc120441f0700470000a00c16044090700070000a00c160460b0b41c7
  | 7, 5, 0 => 0xa0c0160441f0a41c70004c0280700c1151c1a70000a01c032c0280681c70000a01c1d058112c01c70000a01c03058b00707070000a01c030581183c1c70000700c12044190341c70001400c160441f0b41c70000a01c03058211201c70000700cd80441f0341c70000a01c03334110381c7000c801c030581f03c0c70000a00c77048110641c70000a01c03044340720e70004c02807058110d02970000a01c1207c290700c7
  | 7, 5, 1 => 0xa01c030483e07c1c70000a01c030581f84c1c70000700c161941107c1c70004c2643900c160441f70000a01c16044e90a41c70000a00c164bc280b41c70000a00c16044090a81c70004c01c030581107c0d700032028070581f0700c70000a01e1200c110381c70000a01c127b01107c1c70000700c16044860341c70004c028030481107c2d70000a01c030581107e1170021001c030581107c0f70000a23803058112c01c7
  | 7, 5, 2 => 0x70581107c0d8581c7000990e4033641107c1c70000a01c160441f0600470000a01c030581f0721570000a00c160447c0b41c70000a01cd4058111201c70000700cd90441f0341c70000a01c03058114bc1c70000a00c16280112c01c70000a01c031dc110381c700000028030440e0b41c60000a00c16046140b41c70000a01cd300c110381c70000a01c020581f0700470000a01c032a41f0681c70000700c1f0680d0700c7
  | 7, 5, 3 => 0x7b1300a01c03058b070004c01c03058115280d70000a01c16045300700470000700c160461c0341c70000a058114bc290b41c70000a01e1b0581107c1c70000a00c770481f0a01c70000a01c160461a0a41c70000a01c030581f8640c70000a01c03058118601c70004c02807058111e40470000a01c030440e3e01c70000a01c112c01a0a41c70000a00c160449e0b41c7000070ac030581107c0f70021001c160441f072177
  | 7, 5, 4 => 0x7b0280700c1f0681c70000a00c160461f0b41c70000a01c16045100700470000a01c030581174c1c70021e0280700c110381c70000a23c030588107c007000030581107c090341c70000700c160441f8741c70004c028030581151c2d70000a00c162c0280b41c70000a01c160441f03c0470000700c1207c280341c70000a01c03058110401c70000a00cfc0581f0b41c70000a01c4f0581107c0f70004c02807058640441f7
  | 7, 5, 5 => 0xa00c12044790700070000700c16044680341c70000a01c03044342241c70000700c160455e0341c70022001c030581107c1c70000705003058111201c70000a1dc120441f0a41c70000700c160447c0141c70000a23c030581f0000c70000a01c030486207c1c70000a4a8030481107c1c70000a00c162a41f0b41c7000030581f0b40d0700c70000700c16044050981c70007b0280700c164e81c70000001c03044050381c6
  | 7, 5, 6 => 0xa01c111200e0700470000a01c1f0a01a0700470000a01c030597b0700c70000a01c1607c1c0107070000a00c16046220b41c70000a01c03058110541c70000a01c030440e0700f70000a00cd7058111201c70004c0280700c160450970004c0280700c12044487000901300a01c160443470000a058112c0290b41c7000070481107c290341c700007050030581107c0070000700c8c058111781c70000a01c1604621070047
  | 7, 5, 7 => 0xa00c30058111781c7000c801c03058110141c70000a508030581107c0070000a01d190581107c1c700007890030581107c1c70007b028030581f0b41c70000a01c03059300a01c70000a01c030581188c1c70003201c160441f0341c70004c0280700c161e42870000a01d13044340700470000a238160441f0700470000a01c16044f80700470000a01c92058110d01c70000a01c030485e0700c70000a01c030581f0a0187
  | 7, 5, 8 => 0xa00c120441f6941c7000990e403058110d01c70000a01c03045610681c70000a01c033f0161201c70000001c16044050700460000a260030581107c1c70000a46c770481107c1c70000a00c12044340b41c70000a00cd80481107c1c70000a058a00441f0700470004c0280700c16044cf70000a01c020581f0a41c700099028030081207c1c70000a370030c01607c1c70000a01c03044090681c70000a01c030455c0681c7
  | 7, 5, 9 => 0xa00e260441f0b41c7000000280700c0607c1c60000700c161200d0700c70000a0581f0a02d0700470000a01c16045300a41c70000a894030581107c1c70004c0280700c110d02370007501c740481107c1c70007b1300a01c1607c0470000a23c920581107c0070008802803058110241c70004c02807058111e42970000700c16044050681c70000a01c160441f0a41870000a00c12044480241c700099028030481107c187
  | 7, 5, 10 => 0xa01c111205b0381c70000a01c0344c111cc1c70000a01c1d0581f0a01c70000a01c4f0581107c1c70000a01c03044340703670000a01c03058503e01c70000a01c162c01c0100c70000a01c03058a53e01c70000a01c031200e1401c70000a00c16046270b41c70004c0280700c160445f70000700c160445f05c1c700007050030588107c1c70000a01c16045c40700470000a01c6b0581f0a00470000a01c03058a91201c7
  | 7, 5, 11 => 0xa0ac030481107c1c70000a1dc160441f8a41c70000700c160441f6e58a70008f00c160441f0340070000a00c160441f8a01c70000a00ccd2801107c23700007050030581f0700c70000a00c16044090b41c70000a238030581f0a01c70000a01c03058f80a01c70000a00c160455c0b41c70000a01c160445b3e01c70000a01c160441f070047000000280700c1104c1c60000a01c16190110d01c70000a01c031200e0a01c7
  | 7, 5, 12 => 0xa00c77048111781c70000001c03058051401c60000a00c16045270b41c70000700c160841f0341c70000a34477058112c01c70000a01c7e0441f0700470000a01c03058117001c70000a00c16045610b41c70004c0280700c1207c0c70000a00ce10441f0b41c70004c02807688030581f70000a01c03045310681c70000a00c16044092901c70000a00c114c01a0b41c700007058113381f0341c70000a01c030581179c1c7
  | 7, 5, 13 => 0xa00c16045a71e41c70000a01c03058118ac1c70000700c120445e0341c70000a01c1607c29070707000990281d0481107c1c70000001c03058050a01c60000a01c740581107c7f70000001c160440516c1c60004c028030c0160441f7000000280700c0e0700c60000700c160457b0341c70000a00c16044090341c70007b0280700c161201c70000a0481107c1c011c970000700c160462a0341c70000a00c162801f0a01c7
  | 7, 5, 14 => 0xa344773141107c1c70000a00c1107c090a81c70000700c16044050241c70000a01c030589e0700c70000a01c1607c0408c0c70000a01c038b4110381c70000a01c160454a0700470000a01c030587c0700c70000a01d13044340a41c70004c0280700c16044e970000a238160441f0a41c70000a01c16044f80a41c70000a01c160462c0700470000a00c160445f0241c70000a01c111200e0a41c70000a01c1f0a01a0a41c7
  | 7, 5, 15 => 0xa01c035c8110381c70000a01c16504280700470000001c16044050a41c60000a01c16120280700470000a01c033ac111201c70000a01c03044792241c70004c0280700c112c01a70000a01c03400111201c70004c0280700c1651c0c70000a058a00441f0a41c70000700c162981107c1c70000a01c03058a507c1c70000a01c030481107c7f70000a00cd80452f0b41c70000a01c16120500700470000a00ca8058110241c7
  | 7, 6, 0 => 0xa01c160455b0700470000a01c160441f8bcab70000a00c16045b30b41c70000a01c92058111e41c70000a0581f0a0290b41c70000a01c031f81f0a01c70000a00c16044e90241c70000a01c03058111781870000700c168b8110141c70000a01c111781a0700470007b1300a01c1607c2970000a5d80700c110381c70000a3440700c110381c700007050920581107c1c70004c02803058114bc2d7000901300a01c16044797
  | 7, 6, 1 => 0xa00c12044790b41c70000a01c030594a0a01c700000028030483e07c1c60000a01e310581107c1c70000a01c160441f0a41c700099028030481107c1c70004c028031dc120441f70000a01c030581f3241c70000a00cd8044b00b41c70000a01c0305a3007c1c70000a01c03384111201c70000a01c162c0290700c700007058112c00d0700470000a26003058115941c70008801c6f0441f0700470000a2391b0581107c1c7
  | 7, 6, 2 => 0x700c166a0110141c70000a01e340441f0700470000a01c161205b1401c70000a01c020481f0700470000700c161946207c1c70000a01e330581107c1c70000a01c7e0441f0a41c70000a00c1607c2d8c81c7000990e403058111e41c70000700c650481107c1c70000a01c160441f070ab70004c02803058112c02d70000a01c035f4110381c70000a01c030445f0cc1c70004c01c030481107c0d70000a39403058111201c7
  | 7, 6, 3 => 0xa01c030440e070047000070586f0441f03c0470000700c160447c0341c70007501c740581107c7f70000a01c03048340700c700090028078d4160441f70000a01c03058114b01c70000a01c6b058111780470000a01c03044484181c70000a01c03048114bc1c70000a01c161205b0a01c70000a058111782d0700470000a00c1107c1a0b41c70000a01c16045650700470000001c030440e0341c6000000ac030581107c0f6
  | 7, 6, 4 => 0xa01c030581171c1c70000a01c16190111e41c70000a00c30058110d01c70000a23803058111781c70000a00c74058110241c70000a01c03178280681c70004c0280700c020581f70000a01c1d058111781c70000a01c030585e0707070000a01c03044c40681c70023601c030581107c1c70000700c16044860700f70000700c160449e0341c70000a01c03044480e81c7028031d0120441f0700080000a01c160454a0a41c7
  | 7, 6, 5 => 0xa00c16280111781c70000a00e380581107c1c7000070e403058110141c70000a01c16120280a41c70000a01c1607c298dc1c70000700c160445e03c0470004c01c030581151c0d70004c028070441f0680470000700c162c0280341c70008801c031bc1f0a01c70000a01c16120500a41c70000a00c16044bc0b41c70000700cfc0581f0341c70000a01c120441f03c0470000a01c03058481381c70000a3700700d130d01c7
  | 7, 6, 6 => 0xa01c033641107c1870000a344770581f0a01c7000750280700c110381c70000a01c111781a0a41c70000700c160440547c1c7000901ec4c028070581f70000a01c160441f8e40470000a01c03058090700c70000a01c030595c0700c70000700cb30581107c1c7000072c8030581107c1c70004c0280700c160453070000700c162a41f0341c70000700c1107c050681c70000a00d4d0441f0b41c700000050030581107c006
  | 7, 6, 7 => 0xa00c16044c40b41c70000a3601107c2d0700470000a23c03058110241c700007058112c0290341c70007b1300a01c030585e70008801c6f0441f0a41c70000a01e3c00c1607c1c70000a01c03059610700c70000700e3b1bc1107c1c7001b201c03058110141c70000a01c160455b0a41c70000a01c033841f0700c70000a01e3a0581107c1c70000002803058110541c60000a01c03360114d01c70000a01c034c01a0700c7
  | 7, 6, 8 => 0x990e403058113d41c70000a01c160f81f0700470000a00ca00441f0702370000a01c03045410681c70000700c160463f0341c70000a01c03044480681c70000a01c160441f010ab70004c028160441f0b40470000002803044090681c60000a01c160463e0700470000a01c030445b0381c700090028070581107c1c70021001c740581107c1c70000a23c03058113a40070000a00c16178280b41c70000a01cd20441f8f41c7
  | 7, 6, 9 => 0x4c0288e00c160441f70004c0280700c16044f870000a01c160441f0604d70004c0280700c111200e70004c0280700c1f0a01a700007910030581107c1c70004c02807074160441f70000a01c030581190c1c70004c0280700c1607c7070000700e420581107c1c70000a01c03058119041c7000030581107c050b41c70000a01c020481f0a41c70000a00c77048110d01c70000a01e4000c1607c1c70007b01c030581f0341c7
  | 7, 6, 10 => 0x1be01c03058110141c7001930280700c110381c70000700c16194119181c70018601c03058111781c70000700c16046450341c70000700c16044c40141c70000a01c030440e0a41c70000a01c16045820700470000700c12044340341c70000a01c16045810700470000a260030481107c1c70000a05811178290b41c70000a00ccd058110241c70004c0280700d130443470000a01c16045650a41c70000a01c9300c1607c1c7
  | 7, 6, 11 => 0xa01c0318c111201c70000a00c16044480b41c70000a00cd807c280b41c70004c028070441f0682970000a34c03058110241c7000001300700c160440560000a0ac031b01107c1c70000a01c03058119201c7000070581f0a00d0700470000a01c030581f0724770007501c74058112c01c70004c02803058a00441f70000a6200700c1607c1c70000a01c03058115681c70000a01c030581f2b40c70000a01c1d3641107c1c7
  | 7, 6, 12 => 0x700c114c01a0341c70000a01c033601107c1c70000a01c110d01a07004700032028070581107c0f70004c028030581f0a02d70000a00c16044093e01c70000a01c16044481981c70000a01c161881f0700470000700c16044090341c70000700c160455c0341c70000a00c11120090381c70000a01ca10441f0700470000a01c120441f0700470000a00c16045410b41c70000a01c4f0481107c1c70000a00c77058110241c7
  | 7, 6, 13 => 0x3900c160441f0701870000a01d1b00c110381c70000a01c030485307c1c70000a01e4a0581107c1c70000a01c03058119241c7000000280700c111cc2360000700c16045610341c70000a01c032041f0681c70004c0280700c162c00c70000700ce10441f0341c70000a058111e41c0000470000a01c03048790700c70000a01c03058111601870000a01c16044570700470000a0ac03058112c01c70000a01c03058110d0187
  | 7, 6, 14 => 0xc16044050241c60000a01c161781c0100c70000a01e4e0581107c1c70000a00c30058111e41c70000a9340700c110381c70000a01c030581107e4c700090028070581107c0470004c02807058115040470004c0280700c160441f70000700c16045280341c70000a01c0392c1107c1c70000a01c03058111641c70000a3601107c290b41c70000a01c03008f707c1c70000a01c03058113d81c70004c0280705811120047
  | 7, 6, 15 => 0xa01c035601107c1c70000a01c033346207c2370000a01c160441f8581c70000a01c16045fb0700470000a01c160f81f0a41c70000a01c160454707004700099028030483e07c1c70000a01c0367c110381c70000a00c16044730ec1c70024f01c030581107c1c70000a01c03044050681c70004c028160441f0a42d70004c0280700c7e0441f70000a01c03058111d81c70000700c16044480141c70000a01c030586d1201c7
  | 7, 7, 0 => 0x700c120445e0700f70000a01c6b058110d00470000a01c03058118701c70000a01c030581107e5070000a388120441f0700470000a058110d02d0700470000a00c16044090700f7000071ac03058110141c70000a34477058111781c70000a01c03058112c07f70000a01c030481f1401c70000a404160441f0700470000a0e4030581107c1870006001c03058110141c700099028030441f2f41c7001c81300a00c16044797
  | 7, 7, 1 => 0xa01c1d058110d01c70000a01c03058119501c70000a01c03058340707070000a01c160441f94c1c70000a01c03044730681c70000a01c0305a5207c1c70000a260033481107c1c70000a00c162041f0b41c70000a01c120441f16c1c70000a05811120090700470000a944030581107c1c70000a01c16045820a41c70000a00c1204448070007000f901c03058111201c70000a01c16045810a41c70004c0280700c160454a7
  | 7, 7, 2 => 0xa01c030481f3241c70000a01c03058111a01c70000a00c16044050b41c70000a01c160441f0704d7000901300a01c1107c1a70004c0280700c161202870004c02807058111205b70000a01c030581107e5570000700c16045b30341c7000070581f0a0290341c7000460288f00c160441f70000a00c161e4280700070000a01c03058117b41c70000a23803058110d01c70004c0280700c161205070000a01c030d0280681c7
  | 7, 7, 3 => 0xa01e570581107c0470000a0ac160441f0700470000a01c161881f0a41c7000c801c030581107c0f7000fb0e4030581107c1c70004c0280700c111781a70000a01ca10441f0a41c70000a01c920441f0681c70000a0ac4f0581107c1c70000a00c77048111e41c70000a01c120441f0a41c70000a00c16280110d01c70000a01c160440e0700470000a01c16045220700470000a01c03058c40700c70000a01c030581107e567
  | 7, 7, 4 => 0xa0e41d0581107c1c70000a00c16044730b41c70007b1300a01c030583470000700c16194112c01c70000a01c6b0582107c0470000a058111e4290700070004c01c03058112c00d70000a964770581107c1c70004c028070581f0100c70004c2200700c6f0441f70000a01c120441f070ab70000a01c160441f9601c70000a3880700c110381c70000700c12044790341c70004c0280700c160455b70000a01c110d01a0a41c7
  | 7, 7, 5 => 0xdc01c03058110141c70000a00c16120090a01c70000a058111200916c1c7000990e4030441f0681c70000a00c1107c890b41c70000a00c160445f07000700007058111780d0700470000700c1107c1a0341c70000700c1607c050700c70000a01cca0581107c1c70000a388030481f0a01c70000a0ac030585307c1c70000a00c160d0280b41c70000a00c16120091401c700032028070581107c1c70004c0280705811120297
  | 7, 7, 6 => 0xa01c16045470a41c70000a01c03058811201c70000a01c03058111601c70007501c740581f0a01c70004c0280700c020481f70000a01c160441f9741c70000700c16044050700070000a01d1b9701607c1c70000a01e5b0581107c047000901300a0581107c2d70004c028d11dc160441f70000a00cd80445e0b41c70000a01c030441f9682370000700c160801107c1c70000a00c16048110241c70000a01c16178290700c7
  | 7, 7, 7 => 0xa01c03058111e41870000a01c030585f0dc1c70000a01c111e41a0700470000a01c030580e1401c70000a01c03058119801c70000a01c16044b003c0470000a01c030581f97c1c70000700c16044bc0341c70000a00c1207c1c0000c70003202807058118b01c70000a01c160441f1fc0470004c02803058111782d70000a01c160444820c1c70000a248160441f0b41c70004c0280700c160456570000a01e5e0581107c1c7
  | 7, 7, 8 => 0x700c16044730941c70000a01c03059410700c70000a01c03058119881c70000a01c640441f0681c70000700c115281a0341c70000a05811120090a41c70000a01c030580e0a01c70000a01c160445b0381c70000a01c039841107c1c70000a01c03058115c41c70000700c160447c0700f70000a01c030581105c1c70000002803058090700c60000a01c03044090a81c70000a388120441f0a41c70000a058110d0290b41c7
  | 7, 7, 9 => 0xa23c031f81107c0070000a01c160440e0a41c70000a01c16045220a41c700090028070481107c1c70000700c16178280341c70000a00d132801107c1c70000700c16044c40341c70000a78803058111e41c70000a01c16190112f01c70000a01e660581107c1c70000700e650441f9901c70000a23c030581107c007000ea0e4030581107c1c7000030581107c2d0341c70000a01c030581198c1c70000a0ac030581f0a01c7
  | 7, 7, 10 => 0x901300a01c160444870000a058640441f0b41c700003058115282d0341c70004c028033601107c2d70004c028070581f0a40c700007058650441f0700470000a01c03044482241c70000a01c6b058111e40470004c01c160441f0340470000a5d803058110241c70000a058111e42d0700470000a0ac160441f0a41c70000a34403058110241c70021001c160441f03c0470000a00c165c8110241c70000a01c03058111f00f7
  | 7, 7, 11 => 0x4c7ac0a01c160441f70000a01c160d01c0100c70000705811178290341c70000a01c03058112081c7000071d0160441f9a01c70000a01c160452f0700470000a23803058111e41c70000a01c9300c1207c1c70000a01c030581199c1c70000a01c031e4280681c70000a01c03058112001c70000a01c1d058111e41c70000a01c03058790707070000a01c030581140c1c70000a01c030581f0a07f70000a01c1107cbd070047
  | 7, 7, 12 => 0xa01c6c0441f0700470009900c160441f4281c70000a00dee058111e41c700090028070581151c1c70000a00c165f4110241c70000a00c160441f9b01c70000a01c4f1b01107c1c70000a00c16348110241c70000a00c160441f9ac0070000a01c03058119a81c70004c0280700c160f81f70000a00c160441f9a41c70000a01cd40581107c1c700042028070581107c0470000a01c92058111201c70000a26003058112c01c7
  | 7, 7, 13 => 0x990e403058111201c70000700c16044480341c70000a01c033643e07c1c70000000c16044090341c60000a01c03058480100c70000a00c16045090b41c70000a01c111e41a0a41c70000700ccd1941107c2370000a00c12044480b41c70000a34477058110d01c70004c0280700c160458270000a01c030581182c1c70000a01c160441f0a47f70004c0280700c16045817000030481107c0d0700070000a00c16280111e41c7
  | 7, 7, 14 => 0xa01c0307c282f41c70000a00c169bc110241c70000a01c0305a6e0707070000a01c160441f9b41c700007050030581107c1c70000700cf2058110141c70000700c161941f0a01c70004c01c030581f0a00d70000a00c161e4280b41c70000a01c030445f0681c70000a00c16044090700470007b1300a01c030587970000a01c4f058112c01c70000a01c031b05307c1c70000700c16045410341c70000a01c03058050700c7
  | 7, 7, 15 => 0xa01c030581f0609170000a01c16190111201c70000705003058114301c700007050031f81107c1c70004c0280700c161881f70000a01c030592f0a01c70000a00cd70581107c1c70004c0280700ca10441f70000a01c03058730700c70000a00c16044cf0b41c70004c0280700c120441f70007501c74058111781c7002710280700c160441f70000a00c160441f9c01c70000a23803058a907c1c70000a6ec070581107c1c7
  | 7, 8, 0 => 0xa01c03058110981c70000a01c920588107c1c70000a058111e4290b41c70008801c03058110141c7000000280700c110381c60000a01c03058118501c70000a01d1b0581107c7f70000a01cc50441f0700470004c02803058111e40070007501c931d01607c1c70000a01c0307c890700c70000a01c1107c0e0700470000a01c030581107e7270000700c12044480141c70004c0280700c110d01a7000070e4030581107c187
  | 7, 8, 1 => 0xa9dc030581107c1c70000a01c1107cbd0a41c70000a0ac03058111781c70000a01c1607c2803c0470000a01e760581107c1c70000a01c931dc1607c1c70000a00c110d02d0702370000a00c300441f0681c70027501c160441f9d01c70000a01c03048110781c70000a01c031b01f0a01c700007058650441f0a41c70007502803058110241c7000901300a01c1607c0c70000a01c03058119cc1c70004c01c160441f0a40d7
  | 7, 8, 2 => 0xa00c120441f0241c70000700c162041f0341c70000700c16044050b41c70000a00c160440916c1c70000a00cd8044340b41c70000a01c160d0290700c70000a964160441f071c970000a01c160452f0a41c700032028070581107cab70000a01c03058112541c700007058110d00d0700470000a260160441f0700470004c0280700c161780c70000a01c920581f0700c70000a00c160445f0b41c70000a01c03044e90681c7
  | 7, 8, 3 => 0xa01c0307c0e0a01c70000a01c1107c5b0381c70000a01d2d00c110381c70000a01c03058111787f70000700c16044050341c7002790280700c160441f70000a01c0307c0e1401c70000a01c030441f9e01c70004c02803058111200970000a00c114bc1a0b41c7000990e4030581f0700c70000700c16044481101c70004c028e200c120441f70004c02803058110d02d70000a00c1207c2d0700c70000a01c6c0441f0a41c7
  | 7, 8, 4 => 0x32028070481107c1c70000a01c1614c1f0700470000a00c16280119ec1c70000a01c16044b0070ab70000a01c4f0585307c1c70000a01c161e41c0100c70000a01c03058a21201c70000700c169e81107c0f70019302803058110241c70000a00c16044e90b41c70000a01c033141f0a01c7000c801c030481107c0f70009902803048112c01c70000a4a8120441f0a41c70004c1d4071d0160441f70000a00c16044090a41c7
  | 7, 8, 5 => 0x4c0282b00c160441f70000a238033841107c1c70000a01c0305811121257001740280700c110d01c70000a00c120441f5641c70000a0ac03058112181c70000700c160d0280341c70000a260030581f0a01c70000a01c03058118fc1c70000a01c160452b0700470004c0280700c160440e70000a00c120441f73c1c70000a01c161901f0700c70000700c16044730341c70000700c165280d0700c70004c0280700c16045227
  | 7, 8, 6 => 0x4201c03058111781c70000aa04770581107c1c70000a01c030581117c0070004c0280700c1604680700090130070581107c0d70000a01cc50441f0a41c70000a01c0305a7f07c1c70000a34477058111e41c7000079f8160441f9f41c70000a01c1107c0e0a41c70004c0280700c160467c70000700c120801107c1c70000700c1107c890341c70007b0280700c1607c1c70280700c020c41207c1c80000a00c112c01a0b41c7
  | 7, 8, 7 => 0x7058110d0290341c70000a260160441f0a41c700007058111781c03c0470000a01c0305811a0c1c70000700c16194111781c70000a01c1607c500700470000a34c983481107c1c70004c01c03058111780d700007248160441f0341c70000a46c03058110241c70000a01c03044480a81c70000a01c030581107c9c70000002803044090a81c60000a39403058113e01c70000a01c0305811a081c70000a01ccd0441f010237
  | 7, 8, 8 => 0x30481107c2d0341c70000a00c30058111201c70000a00c12044e90700070000a01c030441f068187001b201c8d00c1607c1c70000a01c0305811a181c7000000280700c020641c6001866780700c160441f70000a01c0305811a141c70000a01c030581189c1c70003900c160441f7d01c70000a00c16044090381c70000a01c038981107c1c70000a01c0305811a101c70000a01c03048480700c70000a01c4f0581f0a01c7
  | 7, 8, 9 => 0xa01c030482107c1c70000a01c030c0110d01c70000a01c160445e03c0470000a01d4500c110381c70000a01c160441fa241c70000a01c160441fa201c70000a00c161bc110241c70000a01c12044ce07c1c70000700c16044051101c70000a01c03058110241c70000a23c030481107c0070000a00c7e0441f0700070000a00c160441fa1d7970004c0280700c111e41a7001c8028030481107c1c70000a00d9f058110241c7
  | 7, 8, 10 => 0x700c650441f0702370009002807058112c01c70000a2b803058111201c700099028120441f0700470000a01c03a281107c1c7
  | 8, 0, 0 => 0x28070581f0a029071c001300a01c03058110d01c80000a01c166a01107c1c0120000280700c740581107c1c80000a3880700c16044480720002640a01c03058111e41c80007501c030581107c0d0720000280700c160441f0712580000a01e8d00c160441f0720000280700c160441fa301c8001b20280700c16044b00720000280700c16a2c1107c1c80000a00c160452f07c2d0720000280700c160441f6e41c80000a01c3900c16044b0072000028070581107c1a0a41c8
  | 8, 0, 1 => 0xa23c0700c7e0441f072000028070e4160441f0700480000a00c160441f0b5ac0720003200a01c03058111781c80019301c030581107c0d0720000280700c16045a707c1c80000a00d500581107c2d0720000288f01c030581107c1c8000001300a01c03058112c1c0001c030581107c290341c8000000280700c1204479071c000280700cfc0581107c1c80000a00ccd058a00441f0720000280700c160441f9d01c80000a01c030586f07c1c0320000280700c8c0581107c1c8
  | 8, 0, 2 => 0xa01c166a01107c290720001ec0a01c030581107c1c80007501c031d0160441f0720000280700c160441f9ac1c8000880280700c120441f07200001d1b00c160441f0341c80028f0280700c160441f072000028e201c030581f0700c80000a01c03334160441f0720000280700d13058111e41c8001b2028070581107c1c01200002807634030481107c1c8000750280700c160450907200002807a38030581107c1c80000002807058111781c011c000000a01c030441f0681c7
  | 8, 0, 3 => 0xa6f8070581107c1c012000130c80280700c160441f80009901c3900c160441f0720000280700c160441f3e01c8000000280700c16044c4071c000280700d50058111201c8000c80280700c16044860720000280700c111201f0381c80000a01c030481107c2d072000028074b4030441f0681c80000a01c3900c1607c280720000280700c770581107c1c80000a01c6b00c16044b00720000000a00c160441f0b41c70000aa400700c160441f0720000280734c030581107c1c8
  | 8, 0, 4 => 0xa01c030581107e870720006c80a01c160441f0a41c80000a4b4030581107c2d0720001300a01c03058111e41c800000028070581117829071c00028030581107c2d0702380000a01c030581107c1c0620000000700c160441f0141c70000a01c390581107c290720000280700c120441f0341c80004c0280700c160441f06a0000280700c160441f0705c8000001300a01c160441f011c000280700c160441f80c1c80000700c161bc1107c0d0720000000a01c030585e0a01c7
  | 8, 0, 5 => 0x1300a01c030581f0a1c000280700c16044b0070008000000280700c1604541071c00029be01c030581f0a01c80000a01c160454107c1c0120000000a01c03058111201c7000000000a00c1604409071800028dc01c03058112c01c80000a01c160444807c1c0120000280700c160441f070bf8000e201c030581107c0d0720000000a00c120441f0700070000a01c030581107c1c03e00002803360160441f0b41c80000a01c030581107e910720000280700d520581107c1c8
  | 8, 0, 6 => 0xa01d2d00c16044480720003200a01c03058110d01c80000a01c030584807c500720003ec0a01c030581107c1c80000a01c03058111201c08e0005d00a01c030581107c1c8000001300a01c160441f0a5c000280700c16a4c1107c1c80000a01cd300c16045650720000280700c160454a07c1c80000a6f8070581107c290720000280700e350581107c1c80000a01c030581107e920720000280700d500581f0700c80000a01c6b0581107c1c0120000280700c160441f8f41c8
  | 8, 0, 7 => 0x280700c1604405071c0002a9401c030581107c1c80000a01c160444807c290720001300a6780700c160441f80000a370070581107c1c0120006c80a01c03058111781c80000a01c6b00c1607c280720000280700c160441f03c048000990280700c1107c1a0720001ec4c0280700c1607c1c80000a01c030581107e2f0720000280700c740481107c1c80000a01c3900c160445e0720000000a01c16044340700470000a01c030584807c2807200002807058111201f16c1c8
  | 8, 0, 8 => 0xa3440700c160441f0720000000a01c03058340a01c70000a01c03059720441f0720003a80a01c030581107c1c800099028030581107c2d0720000000a01c03058111cc1c70000aa580700c160441f072000029d000c160441f0b41c80000700d500581107c0d072000028071ac160441f0a41c80000a23c0700c120441f0720000280700c16a541107c1c80000a01c030c0160441f072000028070581107c1c0121780004c0280700c166a01107e000028070581107c1c000048
  | 8, 0, 9 => 0x1300a01c0305811179c000000a01c920581107c1c70000a01c03058114bc2d0720000280700ccd0481107c1c80000a01d4500c1604448072000028074b4030581f0700c80004c028070e4030581107e00002807a64030581107c1c8000002404c028070581107dc0002a9801c030581107c1c80000a01c030581107c1c7260000280700c1607c1c08c0c8001c81300a01c030581107e0000280700c160441fa5c1c8000000280700c1107c89071c000297601c030581107c1c8
  | 8, 0, 10 => 0xa01c0313c160441f072000000990e4030581107c1c70000a01c031dc120441f0720000000700c160441f0341c700000028030481107c2d071c000280734c030481107c1c80000a6f80700cde0441f0720001d40a238030581107c1c8000880280700c16044b0072000131b20280700c160441f80000a01c030581f0a01c0020000000a01c16044340a41c70000a01c0344c1107c1a072000028071d0770581107c1c8001860280700c160441f0720000280700ccd0586207c1c8
  | 8, 0, 11 => 0xa01c03058112c00d0720000000a01c161901107c1c7000880280700c6f0441f0720000000700c160454a0341c70000a00d130581107c2d072000a684c0280700c160441f80000a23c0700c16045220720000000a01c16044790700470004c028077cc030581107e0002640a01c03058111201c8000c80280700c1604479072000028070581107c290700080000a01c03058112c02d07200002807758030581107c1c80000a01c030581107c1c012000028dc01c160441f0a41c8
  | 8, 0, 12 => 0x88028070581107c1c0120000000a01c03048111201c70000a01c030581107c5b07200001c030581107c0d6941c80000a01d4800c160441f0720001300a01c030441f0681c80000a01c030481107c1c03e0000280700c160441f7701c8000074b4030581107c0d0720000280700c160441f9681c8000750280700c160441f07200001c030581107c0d0702380000700c161bc1107c1c03e0001300a01c03059730441f80000a01c6b00c160445e0720001300a6f80700c160441f8
  | 8, 0, 13 => 0x4c028030581107c2d072000028dc01c03058111781c8000990280700c1607c1c0320000280700c160441f0a41c80000a01c0344c1604448072000028070581107c2d070048000880280700c160452b0720000280734c033481107c1c8001b20280700c16044340720000280700c160441fa701c80004c0280700c160444807e0000000a01c03058790a01c70000a7880700c160441f07200002807a6c030581107c1c80000a01c030581107c1c8e6000028070e403058110d01c8
  | 8, 0, 14 => 0xa01c03058a00441f0720002200a01c030581f0a01c80000a01c037b8160441f0720000000a01c030581117c1c70000a01c030581107dd507200002803058111201f0241c80029e0280700c160441f0720000000a01c03044340702370000a01c160441f0341c01200002807a74030581107c1c80000002807058111e429071c0002807238030581107c1c80000a01c03058111781c00200052c0a01c03058111201c80004c028071ac030581107e0000280700c160441f070ab8
  | 8, 0, 15 => 0x4c028dc01c030581107e0000000a01c03058113a41c70000a01df200c160441f0720000280700d9f0581107c1c800000028030c0160441f071c0001c03334161941107c1c800088028070581107c290720000280700e3b0581107c1c80000a3440700c16045820720000280700c1607c280b41c80000a01c030581107c1c3760000004c0280700c16044347000000280700c1207c1c031c000280755c030581107c1c80000a01c031d016044b0072000a7c0a01c030581107c1c8
  | 8, 1, 0 => 0xa01c03a80160441f0720000280700ccd058112c01c80000a01d1b00d130581f072000028070581107c290341c80000a01c3900c16044790720000000a00c160452f0b41c7000000280700c112c01a071c00028d101c030481107c1c80009901c030581107c0d072000028070581107c290b41c8000900280700c160441f0720001300a01c030581107c0080000a23c0700c16044b00720000280700c1607c280341c80004c0280700c16044480720000280700c160441f7d01c8
  | 8, 1, 1 => 0xa01c030481107c1c012000a8c0a01c030581107c1c80000a01c031dc16044b00720000000a00c16044b00b41c70000a01cd300c16044b00720000000700c120441f0341c7002a20280700c160441f072000028dc01c03058115781c800000028031dc120441f071c00028e201c030581107c1c80000a01c03a84160441f072000028071d0160441f0700480000a01c030497d0441f0720006c80a01c03058111e41c80000a00c160441f0b569072000028071ac03058110d01c8
  | 8, 1, 2 => 0xa3700700c16044340720000000a01c030581107c18700000028070441f0681c011c000280700c160452f07c1c80000a344071dc160441f0720000000a01c030081607c1c7000c80280700c1107c1a0720000280705aa50441f0a41c80000700d130581107c0d0720000288f01c160441f0700480000a01c6b00c160841f0720001d40a01c740581107c1c80004c0280700c1607c1c0320002200a01c03058111781c80000a00c16a901107c2d0720000280700e570581107c1c8
  | 8, 1, 3 => 0xa01c03058111780d0720002640a00c160481107c1c80000a01c03058112c01c03e00002807334160441f0700480000a01e0600c160441f0720000280700c160441f0707f80000a01c3900c16044f50720000000a01c03058114c01c70000a34c9800c160441f0720000280700c1604434070008000990280700c16044cf0720000280700e5b0581107c1c80000a01c03058111782d0720001d40a01c030481107c1c8000001300a01c03058111e5c000280700c740581f0a01c8
  | 8, 1, 4 => 0x280700c111200e071c000000a01c0307c280681c70000002807074160441f071c000000a01c030581f0707070000a01c030481107c29072000130880280700c160441f80000a0e4030581107c1c002000028030581107c1a0b41c80000a01c03830160441f072000028071dc160441f07004800000028071ac160441f011c000288f01c030581f0a01c800000028160441f0b41c011c000280734c160441f0700480000a01c740581107c290720003200a00c160441f0b41c8
  | 8, 1, 5 => 0xa01c033341607c280720001300a01c030581107c2d80000a23c070581107c290720000c80a01c030581107c1c80000a01c030581107d8c072000028071ac03058111e41c80004c01c030581107c0d0720000280700c160441fa9c1c80000a01c030581107dac072000028070581107c299d01c80000aa980700c160441f0720000000a01c0344c110d01c70000a01c033601107c2d0720000000a238030581107c1c7000000280700c16044f8071c0064c0a01c030481107c1c8
  | 8, 1, 6 => 0xa01c160441f0700f0120003200a01c03058111201c800000028030581f0a02d071c000280734c030581f0a01c80000a01c03058650441f0720000280746c030481107c1c80004c0280700c160441f0360000007b1300a01c030581f7002ab0280700c160441f0720001080a01c030581107c1c800000028070441f06829071c000000001c03058110141c60000a01c03aa8160441f0720000000a00c162801107c1c70000a01ea900c160441f072000aa00a01c030581107c1c8
  | 8, 1, 7 => 0x700c160441f0341c62a000028071dc160441f0a41c80000a3700700c16044790720000280700c16044ce07c1c800000028160441f0a42d071c000000a01c031f81107c1c70000a01c031d0160445e0720000280734c160441f0a41c80000a4a80700c160441f07200002aac01c030581107c1c80000002807058115041c011c000280700c16044480681c80000002807058111201c011c000000a01c03058b00700c70000a01ccd0581107c290720000280700c770581f0a01c8
  | 8, 1, 8 => 0xa01c160481107c1c0120000000a01c03058481401c70000a00c160441f0b5cf0720000280700c1607c280700f80000a01c030441f0681c83a00002aad01c030581107c1c80000a01c030581107d290720002200a01c03058110d01c8000000280700c160454a071c000280344c300581107c1c80000a3440700c16044b00720000280724c031d01607c1c80000a01c03058111e41c0020000280700c160441f8a41c8000750280700c160441f1fe0000280700da80441f0681c8
  | 8, 1, 9 => 0xa01c030581107da50720000280700c020581107c1c8000c80280700c1607c1c03200002803059a80441f0b41c80000a01c030597d044b007200002807abc030581107c1c80000a01d1b1dc160441f072000028e201c030481107c1c80000a01c03058110d02d072000028d101c033141107c1c80000a01c03360160441f072000028070e4030441f0681c8000000280700c1612028071c000000a01c160444816c1c70000a23c0700c160445e07200002aae01c030581107c1c8
  | 8, 1, 10 => 0xa01c03058112c01c0120000000a01c16044480a41c70000a01c03058110d00d0720001300a01c031d0160441f80000a01c030581f0681c0320000000700c16044b00341c7001b20280700c1107c1a0720008400a01c030581107c1c800000028070581f07004031c000008801c031bc1107c1c70000a01c160441f0a41c03e00002807548160441f0a41c80000a01c030581107eb00720000000a01c030445e0681c70000a01c0305811120090720002640a01c030581107c188
  | 8, 1, 11 => 0x9902807074160441f0720001300a23c0700c160441f80000a01c030441f068890720006c80a00c160441f0b41c80000a01c160441f070047260000280700c77058111781c80000a344070581107c1c0120000000a00c160445e0b41c70000a01cd300c160445e0720000280700c160481f0a01c8000000280700c020481f071c00028070ac030581107c1c80000a0e4030581107c2d0720000000a344770581107c1c70000a01eb100c160441f0720000280700ccd058111781c8
  | 8, 1, 12 => 0xa01c030581107d0a0720001300a01c03334160441f8000c801c030581107c0d072000028070581107e2f0a41c80000a01c165f41107c1c012000acc0a01c030581107c1c80000a01c163481107c1c0120000280700c160441f071e080000a01c160481107c290720000004c0280700c1107c1a70000a01d4500c160441f0720000280700c166a0111201c80000a01c03ac8160441f072000029be01c030441f0681c80000a01c033341107c1c08e0001d40a01c03058112c01c8
  | 8, 1, 13 => 0x1300a00c160441f0b5c001300a01cd300c160441f80000a01c030444807c1a0720001ec4c0280700c160441f80000a01c03058112c029072000028070e403058111201c80000a3440700c1607c280720000280700c160445e0700f80000a6f8030581107c2d072000ad00a01c030581107c1c8000880280700c16044790720000000a00cd80441f0b41c70000700c160441f0680d0720000000a01c1607c290700c70000001c160441f0341c011c000280700c160454e07c1c8
  | 8, 1, 14 => 0xa01c03058111e40d07200001e7e00c160441f0341c800075028070581107c1c0120000280700c163481f0a01c80000a01c03ad8160441f072000028d101c160441f0a41c80000a01c03058f70441f072000028071ac030441f0681c80000a01c03058111e42d0720006c80a01c03058111201c80000a01c031d0160443407200002807234030581107c1c8000990280700c160441f0720001300a01c031dc160441f80000a01c030581107eb507200002807740030581107c1c8
  | 8, 1, 15 => 0xa1ac030581107c2d0720000000a01c03044340681c70004c0280700c160441f03e000029be01c03058111201c80000a01c165f41107c290720000000a01c032841107c1c70000a01c163481107c290720000000a01c030481107c1c70000a01c03ae0160441f0720000280700c1607c280700480000a23c0700c160443407200002803058111201f0b41c80000001c030581f0a00d071c0002ab701c030581107c1c80000a01d1b00c16044b007200a01c031d0160441f070009
  | 8, 2, 0 => 0x4c0280700e350581107e00052c0a01c030581107c1c80000a01c030441f0681c00200002807500030581107c1c80000aae40700c160441f0720001d40a01c030581f0a01c80000a3700700c1107c1a0720000000a01c030585e0700c700193028070581107c1c01200001c03058111201f0141c80000a01c033341604434072000028070581107c290700480000a01c3900c1607c1c0320000004c0280700c160444870000001c160441f0a40d071c000000a00c1604479070007
  | 8, 2, 1 => 0x1d4071d0160441f071c00028070581107c1c011ca80000700c166a01107c0d072000028d101c03058111781c80000a01c03008120441f072000028e201c03058112c01c80000a01c9800c160441f0720001d40a01c160441f0a41c8001741300a01c030581107e0000000a00c16044480241c70000a01c031dc160443407200002aba01c030581107c1c800000028e200c120441f071c00028074b4030481107c1c80000002803058110d02d071c000280734c03058110d01c8
  | 8, 2, 2 => 0xa0e4031dc160441f0720000000a0ac030581107c1c7000000280700c160440e071c00029be01c030581f0700c8001930280700c1607c280720000280700ebd0581107c1c80000a01c031d016044790720000280700c1607c280a41c80000a00c160441f0b41c002000028071ac03058111201c80000aaf00700c160441f07200002807aec030581107c1c80000a370030581107c2d0720001300a01c03058120441f80000a01d1b0581107c1c0120006c80a01d1b00c1607c1c8
  | 8, 2, 3 => 0xa01c03058111781c01200064c0a01c160441f0a41c80000a9640700c160441f0720000000700c160445e0341c70008f01c1400c160441f0720000280700c16044340700f8002bf0280700c160441f0720000280700d133341107c1c80004c0280700c160441f0720001d40a01d1b0581107c1c80000a01c030581107e6807200001c3900c160441f0341c80000a01c030581107ebe072000028070586f0441f0700480000a01c030597d0445e0720000004c0280700c1607c0c7
  | 8, 2, 4 => 0xa01c0333416044790720000280700c1604448070008002750280700c160441f072000028e201c160441f0700480000a01c0305811120050720000280700c16046c107c1c80000a3700700c16044480720000280700c161201f0700c8000990280700c160f81f0720000000a01c03044790681c70004c028d101c030581107e0000000a01c030581107c7f70000a01c0305ac00441f0720000288f01c03058111e41c8001b201c030581107c0d072000028070581107c29070ab8
  | 8, 2, 5 => 0x880280700c1107c1a0720000004c01c030581107c0d70000a01ec300c160441f0720000000a00c16044790b41c70000a01cd300c16044790720000280700c160441f0718a8000c801c030581107c1c03e0006f80700c160441f0341c80004c0280700c165f41107e0001300a01c03058d20441f8001861300a01c030581107e000028071ac030581f0700c8002c20280700c160441f0720001d40a01c03058111781c80000a01c030586f07c280720000280746c160441f0a41c8
  | 8, 2, 6 => 0x700c160441f036640720003200a01c030581107c0f80000a01c030441f0682d072000028e201c030581f0a01c8000000280700c160d01c031c000280700cf70481107c1c80000a00c160441f0b41c5e60000000a01c03058114bc1c7000000280700c1107cbd071c001300a01c030581107c0480000a01c161bc1107c29072000b100a01c030581107c1c80000001c03058650441f071c000280700e5c0581107c1c80000a01c031dc16044790720002640a01c030481107c1c8
  | 8, 2, 7 => 0xa23c030581107c1c00200001c6b00c160441f0341c80000a01c03058111e41c03e000028d101c03058110d01c80000a388070581107c290720000280700c1607c1c0000c80000a01c030441f0680d072000130750280700c160441f80000a01c0344c16045810720002200a00c160441f0b41c80000700c160444807c0d0720000000a01c160441f03c0470000a01c030581107c1c8660000000a01c031b01107c1c70000a01c03059de0441f0720000280700c160445e0a41c8
  | 8, 2, 8 => 0xa01c03058110d01c0120000000700c16044340341c7000000289800c160441f071c0001c03994160441f0341c80004c64c0a01c030581107e0001300a01c030581107c29800032028070581107c1c012000028030581107c2d0341c80000a01c030597d044340720000000a01c033141107c1c7000000280700c1107c0e071c0002807540160441f0700480000a01c0344c120441f0720000280700c16a901107c1c80000a01d1b00c160445e07200002ac501c030581107c1c8
  | 8, 2, 9 => 0x750280700c16044340720000000a01c03058790700c70004c0280746c030581107e0000280700c16044480b41c80000a01c035401607c280720000000a01c160441f0700470000a01c030581107d8707200001c030581107c0d070008000000280713c160441f071c000280700ec70581107c1c80000a01c165f4113381f0720003700700c160441f0341c80000a01c030581107c1cb1a0003200a01c030581107c1c800191028030581107c2d0720002200a01c03058111201c8
  | 8, 2, 10 => 0xa23c0700c1107c1a072000028074b4160441f0700480000a3440700c1604479072000028079f8030581107c1c8000070e4030581107c1c03e0002404c0280700c160441f80000a01c160441f0700408e00002807050030581107c1c8000000280700ccd0441f08dc001300a01c030586f0441f80000a01d500581107c290720000280700c16044480341c80004c0280700c120441f0720000280700db80581107c1c80000a3880700c160445e0720000280700c740441f0681c8
  | 8, 2, 11 => 0x4c028e201c030581107e0000280700c165f4111e41c80000a01c030581f0b41c0320000000a01cd33481107c1c70000a01ec800c160441f0720008400a01c160441f0700480000a01c030581107c090720000280700c16044340a41c80004c0280700c16045470720006980700c160441f0341c800000028070581107c5b071c002200a01c030581f0700c80000a00c740581107c2d0720000280700c920581107c1c80000aa040700c160441f0720000000700c160445e0700f7
  | 8, 2, 12 => 0xa01d2d00c1607c280720000280700ccd058112f01c80000a01d1b00c16044340720000280700c1607c0d0700c80000a01c03058111e41c0120000280700c1607c28070238002c40280700c120441f0720002640a01c03058112c01c80000a4a8070581107c290720000000a01c160441f070ab70000a23c030581107c2d0720000000700c16044790341c70000ab240700c160441f0720000000a01c160441f0a41c7000002640a00c120441f071c000280700ccd0441f0681c8
  | 8, 2, 13 => 0x280700c12044b0071c001d40a01c03058111e41c80008801c030581107c0d072000028074b4160441f0a41c80000a01c160441f0a41c08e00002803334160441f0b41c80000a6780700c160441f0720000280700c74058111201c80000a01c160441f0a5290720000280700c160441f5641c80000a01c030581107dcf0720000280700c770441f0681c80000a01c03058640441f07200002803058120441f07000800000028030441f0682d071c000280734c030441f0681c8
  | 8, 2, 14 => 0x99028070581107c1c0120000000a01c03044480681c70000700c160441f0367d07200002aca01c030581107c1c80000a01c0344c16044b0072000028070e4030581107c1c8000002400a01c160441f071c000288f01c030581107c0080000a01c030441f0681c03e0007200a01c030581107c1c80000a23c0700c160444807200001c030581107c2d0341c80000a01c03058113a41c0020000280700c160441f0720e80000a00c770581107c2d072000028d300c160441f0b41c8
  | 8, 2, 15 => 0xa01c030581107c1c2b60000280700d131bc1107c1c8000c80280700c120441f072000028030581107c2d0700f8000000280700cde0441f071c000280700c1107c1aa481c80000a5100700c160441f072000028030581107e870b41c80000a01c031d01607c1c0320000280700ccd058111201c8000000280724c030581f071c001300a01c03540160441f8000750280700c162a41f0720000280700c16044790a41c8002cb0280700c160441f072000028e201c03058110d01c8
  | 8, 3, 0 => 0x990280700c1607c280720000000a01c033601107c1c70000a01c030581107c890720000280700c16044483e01c80000a01c03058113101f0720000280746c03058111e41c80029a0280700c160441f07200002807b30030581107c1c80000a23c0700c162041f0720000000a01c120441f0700470000a01df300c160441f0720000280700c77058111201c80000a01c03058113101c03e0000000a00c16044480b41c70000a01c0305a7a0441f0720000280734c03058111201c8
  | 8, 3, 1 => 0xa01c03058111201c03e00002803058120441f0b41c80000a01c033341607c1c0320000000a01c033641107c1c700099028070581107c290720006c80a01c030581156c1c80000700c16a2c1107c0d0720000280700c160441f6f01c80000001c030581112005071c000000a01c0307c1a0700c70000a01d130581107c1c01200001c030581107db90341c80004c0280700c16044b00720000004c0280700c160441f70000a23c0700c1607c1c0320000000a01c03048110641c7
  | 8, 3, 2 => 0xa01c031dc1607c1c0320000288f01c920581107c1c80004c028074b4030581107e0000000a00c1607c2d0700c70000a01cd300c1607c1c0320000280700c160454107c1c80000a3440700c1107c1a0720001300a01c030581107c238000460280700c160441f0720000000a00c160441f0241c70000700c740581107c0d0720001d40a01c033841107c1c8000000280700c1207c28071c000280700c160441f03c0080000a01ecd00c160441f0720000294201c030581107c1c8
  | 8, 3, 3 => 0xa01d130581107c2907200002a5901c160441f0700480000001c030441f0680d071c00028d100c160441f0b41c80000a01c160441f0a5510720001300a01c160441f070048000000c80a01c160441f071c000280700d7d0441f0681c80008f01c030581107c0d072000b380a01c030581107c1c8000003200700c160441f03dc000000a01c120441f0a41c70000a3880700c1604479072000028071ac030581107c1c8000c80282b00c160441f0720000280700c160441f070368
  | 8, 3, 4 => 0xc160441f0b40d071c0001cd300c160441f0341c80000a01c030581107c1c0020000280700c160441f0141c80000a01c03059c50441f072000028030597d0441f0b41c8000000280700c161201c031c0002803058d20441f0b41c80000a01c03049a80441f0720002640a01c03058111781c80000a01c030581f0700f03200001c03334160441f0341c80000a01c16b001107c1c0120000280700e650581107c1c80000a01c030441f0681c0120000280700c16048111201c8
  | 8, 3, 5 => 0x280700c160457b071c000297601c03058111201c80000a3440700c16044480720000280700c1d0581107c1c80000a01c030597204448072000028070e4030481107c1c80000a01c6b00c160441f0120001300a01c030581f0a01c80000a00c160441f0b41c0120000000a01c16044ce07c1c70000a01c030581107c1c85e00002807334161901107c1c8000000288f00c160441f001c0001c031dc160441f0341c8000750280700c1107c1a0720000280724c030581107c1c8
  | 8, 3, 6 => 0x1930280700c1107c1a0720000280700d13058111781c80000ab3c0700c160441f0720000280700c16348111201c80000a01c030441f068290720000280700c160441f0716780004c2640a01c030581107e0003200a01c031b01107c1c800075028030581107c2d0720000280700c1107c1aa701c80000a01c030581207c1c0320000280700c160441f071cc80004c028070581107c290720006c80a01c030481107c1c80000a01c035ac160441f0720000000a01c03048111781c7
  | 8, 3, 7 => 0xa6f80700c120441f0720000280700c16045410700480000a01d7000c160441f0720009d40a01c160441f0a41c80000a01ed000c160441f0720000000a01c16044b00700470000a01c03058111201c0120000280705811b041f0a41c80000001c03058111200d071c003200a01c03058112c01c8000990280700cd90441f0720000280700d6a0581107c1c80000a6980700c160441f07200001c030581107c0d0700f80000a3700700d130581f0720000280700c165f4111201c8
  | 8, 3, 8 => 0x4c0280700d130581107e0002404c028070581107c1c8000000280700c160449e071c0002807634030581107c1c8000000280700c160447c071c000280700c160441f0717980000a00c77058120441f0720001d40a01c03058111201c8000000000a01c030440e071800028d101c030581f0700c80000700c160454a07c0d07200064c0a00c160441f0b41c80000a01d1b00c1107c1a0720000004c0280700c120441f70000a00c160441f0a42d07200000007050030581107c1c7
  | 8, 3, 9 => 0x990280700c16044340720003200a01c160441f0700480000001c030581f0341c031c003200a01c4f0581107c1c8000880280700c160441f07200002807b44030581107c1c80000a46c030581107c2d072000028e201c03058116cc1c8000001300a01c030581151dc000280700c120444807c1c8000000280700c162c028071c000280700c160444816c1c80004c0280700c160445e0720000280700c163481f0700c8000000280700cfc0581f071c0001c03058120441f0341c8
  | 8, 3, 10 => 0xa01c030581107e7d072000028d100c770581107c1c80000a01db80581107c1c012000028e201c030441f0681c80000ab4c0700c160441f072000028030586f0441f0b41c8001930280700c16044480720000280700c160441f0b41c8000c80280700c1614c1f072000028070581107c1a0700480000002807058112c029071c000280700c16044480a41c8002d20280700c160441f072000028071ac030481107c1c80000a01c030581f070040320006100a01c030581107c1c8
  | 8, 3, 11 => 0xa01c03058115280d07200001c030597d0441f0341c800000028070581f0a01c011c00028e200c160441f0b41c80000ab540700c160441f07200001c03058d20441f0341c8001910280700c160441f0720000280746c03058111201c8000c80280700c1607c280720000280700ed40581107c1c8000000280700c1204434071c001d40a01c030581f0700c8000990283900c160441f0720000280700c160441f0341c8000001ec0a01c030581f071c003440700c160441f0341c8
  | 8, 3, 12 => 0xa01c030581f0a41c0320000280700c161bc111201c80000700c160441f0341c0120000000a01c03045300681c7000c8028070581107c290720000280700c16044e907c1c8000000280700c1604409071c000000a01c03058115701c70000a01c0367c16044480720000280700c120441f070008002d60280700c160441f0720000280700d13058110d01c80000a3700700ca10441f0720000280700c16044480381c80000a01c030581f0a01a072000028dc01c030481107c1c8
  | 8, 3, 13 => 0x1930280700c1607c1c0320000000a01c03058115841c70000a01c0305aa50441f0720000000a01c033841107c1c7
  | 9, 0, 0 => 0x280700c160441f0700480000700c160441f0341c70280700c165f41107c1c80280700c163481107c1c8028d101c030581107c1c80000a01c030581f0700c70280700c160481107c1c80000a01c03058111201c70280700c160441f0700f80280700c770581107c1c80000a00c160441f0b41c70280734c030581107c1c80280700ccd0581107c1c80000a01c030441f0681c70288f01c030581107c1c80280700c740581107c1c8
  | 9, 0, 1 => 0x3200a01c030581107c1c80000a01c03058112c01c71300a01c030581107c1c80280700d130581107c1c80000a01c030481107c1c72640a01c030581107c1c8028074b4030581107c1c80280700c160441f0702380000a01c030581107c1c70280700d500581107c1c8028e201c030581107c1c80280700c161bc1107c1c80280746c030581107c1c864c0a01c030581107c1c80280700c160441f0a41c81d40a01c030581107c1c8
  | 9, 0, 2 => 0xa01c03058111e41c70280700c160441f070008028dc01c030581107c1c80000a01c03058110d01c7028071ac030581107c1c80280700c160444807c1c80004c0280700c160441f7029be01c030581107c1c86c80a01c030581107c1c80000a01c03058111781c7028070e4030581107c1c80280700c166a01107c1c80000a01c160441f0a41c70000a01c030581f0a01c70280700c160441f0681c80000a01c160441f070047
  | 9, 0, 3 => 0x280700c160441f0341c80280700c160441f0b41c82200a01c030581107c1c8
  | 10, 0, 0 => 0xa01c030581107c1c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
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
  | 0, 0 => 0xfc00ffffc0000ffffc0003ff000003fffc3cff03c00003f3ffff0000000000d8376ad8000000fc003fff0000000000000000fc003fff0ffc03ff03fc000003fffc3cffe3fb8cefffffff00000000000000000000fc00ffffc000000000000000
  | 0, 1 => 0xffff0000000000000000000003f003fc3fc0c0000360d3630000fffffffff000000003ff000003c3fc3cf00000000000000003fffc3cf00000000000ffff000000000ffffffffc00fc00ffffc00000d83400036b000003fffc3cf00000000363
  | 0, 2 => 0xffff0000000000d83400000003f003fc3fc0cf03c3f0f3f303ff00003fffff27cbfffc94ffff000000000ffffc000000038003fc330080000360d363000003fc00000f03c00003f3000003c3fc3cfce33b8cef8eff8cffffc00000d8376ad800
  | 0, 3 => 0xe38ce3333332a0d8376adb6bfffffffffffff000000003630000fc0000000ffc03ff03fcfffffffffffff000000000000000ffffffffff27cbfffffffc0ffc03c03f30fc3c0f0c0c000003300000000000000363ffffffffc000000000000000
  | 0, 4 => 0x3ffc0000fe3fb8ceffffc000000000000d834000000ffff0000000000000360d0000000fc003fff00000360036003f003fc3fc0c00000000000fc00ffffc00000d834000000000003c3fc3cfce0038c038cffff000000000f03c0000000
  | 0, 5 => 0x3c3fc3cf0000300c302000003c3c0000ce33b08cb8e03ff00003ffff00003fffc0003f003fc3fc0c0000360d000fc00ffffc0000ffffc000000000003fc0000000000000363ffff03ffc000f003fc00fc03fffffc3c03c3031cc4731071
  | 0, 6 => 0x3c3fc3cf0c03000030a03f003fffffcf000000000000000fc003fff00d8036a000003800330330080000360d36303f003fc3fc0c00000000363ffff03ffc000ffffffffffff0000000000000fe3fb8cec00000003ffc0000fe3f80003ff
  | 0, 7 => 0x3fffc3cf0000300c363000003c3c0000ce33b8cef8e03f003fc330080000360d363000003fffc3cfce33b8cefeffc00ffffc000000000000363fc0ffc03c03f3ffffc9f2c9cfc00000000000ffffc000000000003c3fc3cf0c03308c800
  | 0, 8 => 0x3c3c0000ce33b8cef0a03ff00003fffffffffffffff000003ffc0000000000003630000ffffffffff27c89527ff0000fc0000000ffc03ff03680000ffffffffffffffffffff03ff00003fffff27cbffffff000003fc0000000000000000
  | 0, 9 => 0xfc003fff0ffc03ff0000fffffc3c03c30018046210610000fc0000000000000000000000000000000fffffffffff0000fc003fff00d8000003680000fc0000000ffc036a03fc000003ffc0000f03c00003f3fffffffffffff0d8376adb6b
  | 0, 10 => 0xe000ff33000000d83400036bffff0000000000d837fffc00000003c3fc3cfce0338ccb8e0000fc003fff0fffcbff27fc000003c3fc3cfce33b8cec00000003c3c000fce33800ef8e03f003fc00000f03c360d3f3000003c3fc3cf0c03308cb0a
  | 0, 11 => 0xfffffffffffff0d83400036be38c0000000000d8376ad8000000fffffffff00003ffffff0000ffc3fffff000000000000000fc003fff00d8036a0368000003c3fc3cfce33b8cef0a03ff03303ffff00003ffff63fffffffff332a0d8376adb6b
  | 0, 12 => 0xffffffffc00000d8376adb6bffff03ffc000f0003400d803ffff000000000f03c3f0f0000000fc003fff0f0003f003f003f003fc3fc0cf03c360d3f3000003c3fc3cfc030380e382fc00fc00000000d834000368ffffffffc0000fffff6adbff
  | 0, 13 => 0x3f0000000000f03c3f0f000ffff03fc3fc0c0d8376adb63000003c3fc3cfce33b08cb8e03f003fc3fc0cf03c3f0f000fffffffffffffffc03ff03fc000003c3fc3cfcfb3beeef8e0000fffffffff0000000036be000ffffc00000d8340003ff
  | 0, 14 => 0xfc0000000ffc000003fcfc00ffffffff00d8376a036bfffffc003fff0ffffffffffc0000000000000ffc03ff0000fffffffffffff0000360d3630000fc003fff0cf803ee03ec0000fffc00000ffc000003fffffffc3c03c3000000000000
  | 0, 15 => 0xfffffc003fff00000000000003f003fc3fc0cf03c00003f3fc00ffffc0000cfb3c0003effffffffffffff0d8376ad800000003c3fc3cffffffffffff000003ffc000fffc03ff0003e000e333000000d83400036bfc00ffffc0000ffc340003ff
  | 1, 0 => 0xfc003fff0ffc036a03fce38ce3333332a0d8376ad80003f003fffffcf0000360d363fc00fc03c0000ffffc00009cffff03ffc000ff27fc95fc97e3ff00003ffff0d837fffc00000003c3fc3cfce33800038efff0ffffffc0c0d83760d36b
  | 1, 1 => 0xfffffffffffffffffc0003fffc00fc0000000ffffc0003fc0000000000000fff3bffec00ffff000000000ffc03ff0000fc00fc0000000ffc340003fc03f003303fc080000360d363fc00fc03c00000fc3c00000cffff03fc3fc0cffffffffff3
  | 1, 2 => 0x3333030a00000000363ffff000000000fffff6ad800ff80fffff30080000360d363000003f3fc3cf00000000363000003c3fc3cffff3bffef8e0000fc003fff0ffc000003fc000003c3c0000000000000000000fc003fff0fffffffffff
  | 1, 3 => 0xfc00ffffc000000003fffc00e3fce3ff3ff2e0d8376adb6b03ff03fc3ffff00003ffff63fffffc0000000000000000000000fc003fff00d8376adb6bfffffc003ffff01c07fffc00ffffffffc0000fffffffffff0000fffc00000fffc00003ff
  | 1, 4 => 0x3f003fc3fc0c0000360d3f3ffff000000000cfb3feefc00000003c3fc3cffe7fb9def9e0000fc00000000d800000368ffffffffc0000fffffffff6b000003c3fc3cfcc33388eb8a000003fc3c00cf03c380e3f3fc00ffffc0000f03c00003f3
  | 1, 5 => 0x3ff03fc3ffff000036adb63fc00ffffc0000ffffc00036bffff03fc3fc0c00000000000000000003fffffffffffffffffff03ffc000f00000000000ffff03ffc000f0d8376adb6b000000003c3c0ce33b8cef8cfff0ffffffc0cfdbf7f0f3fb
  | 1, 6 => 0xffff03ffc000fffc03ff03fc03f0fc03c03f3f03c3f0f00c0000000000000f27c89527fffc00ff33000000d83400036bffff000000000fdbf7faf800ffff000000000ffc37ffd8000000fc0000000ffc000003fc1c731ccccccd5f27c8952494
  | 1, 7 => 0xe38cff333fffa0000000000003ff00003ffff000036ad800fffffc03fffff0fc3ffffc0ce38ce3333332a0000360d363e38ce000333200d8376ad80003ff03fc3fffff27cbfffff703f003fc3fc0cf27cbf5f7f7e000ffff000000d83400036b
  | 1, 8 => 0x3fffc3cff03c380e3f3fc00ffffc00000d8340003ff000003fc3fc00f03c3f003f3ffffe3333332a0d8376adb6b0000fffffffffffffffffc00fc0f0003ffc03f003ff00ff003f0033c33c080000360d363ffffffffffc0c00000000000
  | 1, 9 => 0xe38ce333000000d8376adb6b0000fc003fff0ce0038c038cffffffffffffff03c3f0f3f3ffff03fffffff003fc00fc03000003c3fc3cf0d8376adb6b0000fc003fff0ffc03ff0368fffffc0003c3001c04731000fffffffffffffffffffffc00
  | 1, 10 => 0xfc00ffffc0000fdbf40003fbe38cfc003fff00d8376ad80003ffffffc000000003ffffff0000fc003fff0fd803fa03f803f0fffc3fffcfffc3fff3ff000000003fc00f0003f003f0fc00ffffffff0fffffff03ff03f000003fc00f0003f0d3f0
  | 1, 11 => 0x3c3fc00cce33b8cef8e038003fc33008f03c360d3f3ff8cfffff332a00000000000fc00fffffc3cffffff8cefffe000e333000000d83400000003f003fc3fc0cc0303e0f3e303f003fc00000f03c3f0f3f303ff03fc3fffff03c3fffff3
  | 1, 12 => 0xf03fc003f3f03c00f0ff3fc0000003ffffffffc000000fc00ffffc0000ffffc9527ff0000fc003fc00ffc03ff03fcfc00ffffc0000f03c0000000fff0ffffffc0cffffff0f3ff03f000003fc00f03c3f0f3f0fffffc0003c300fc3ffffc0c
  | 1, 13 => 0x3fc3fc00f0003f003f3000003ffc00000c03000036b000003ffc0000ce3380003ef000003fc00000f03c000000003f003fc3fc0cf0003f0d3f3ffffffffc0000ffffffffc00ff8cfffff332a0d8376adb6b000000003c3c0ce0338ccb8c
  | 1, 14 => 0xffffffffffffff03c00003f3ffffe333000000d83400036be0000000000000d834000000e000e3ffc00000d83400036b0000fffffffffffffc9f2fffffff03fc3fc0cfdbf7fafbf303f00000000000000360d000fc00fc03c00000d834000008
  | 1, 15 => 0xffffc9f2c9c000003fffffcff03c3f003f30000fffc000000d80000036b000003c3fffcffe33bfceffefffffc0000000ffffffffffc000003ffc0000f03c00003f3ffff000000000ffffffffc940000000000000f27c8952494
  | 2, 0 => 0x3c3c0000ce33800038efc0ffc03c03f30d8340a08080000fc003fff0003fc00fc0303f000003fc00f03c3f0f0000000000000000f27cbfffc9403f0fffc3fffc0d8036ad36bfc00fc0000000ffffc00000003f003fc3fc0cf03c3f0f363
  | 2, 1 => 0xfc0003ffffff0003ffff0003fffffc03fffffffffffffc9c03f003fc3fc0c00003f0f363e38c0000000000d83400000003ff00003ffff00003ffffff03fffffffffff00003ffffffe38ce000333200d8376adb68000003fffc3cf0c03308cb6b
  | 2, 2 => 0xffff000000000000000003ff0000000000000f03c00000000000fc003fff0f27c895249403ff00003ffffffffffffc9c03f003fffffcffe3fbfcffff03f003fc00000f03c3f0f36303f003fc3fc0c0fc3c0f0c0ce38c0000000000d8376ad800
  | 2, 3 => 0xd8036a000003fffc000000fffc0000fffc000003c3c0000ce33b8cec00fffffc003fff00d8376adb680000ffc3ffffffff3bffeffefc00ffffffff0ffc37ff03ff0000fc0000000ffc03ff0000000003fc3c00cc030380e3e3
  | 2, 4 => 0xe3ff0000000000d837fffc00000003c3fc3cff27c8952494ffffe3333332a0000000000003ff00003ffffffffc0003ff0000000000000ce33b8cef8ce38ce3333332a0d83400036bfffffc003fff0003fc00fffcfffffc003fff0ffc37ffdbfc
  | 2, 5 => 0xe3ffe3333ffff0d837ffff6bfc00ff33c00000fc3c00036fe38cff333fffaffc37ffdbffe000ff333fff00d83400036be38c0330330080d8376adb63ffffffffc000fffffc00fffffc0003ffc0000003fc0000030380fffffffff0000360d3ff
  | 2, 6 => 0xe3fcffff3fffe0d8376adb6be38cff33f33fb0d8376adb6f000003c3fffffce33bffef8e038c03303332a000036adb63ffff000000000ffffffffc00fffcfffffff2e0d8376adb6be38cff33333fa0fc376fdb6fff8fff33f33fb0fc3f6fdf6f
  | 2, 7 => 0x701ccc0ccd4f27c0952094000003c3fc3cfce33b8cefff0000fffc00000f03c00003f3ff8c0000000000d8376ad800000003c3fc3cffffffffff8e000003033030a0d8376adb6be38cff333fffa0d8376adbfffffffc3c0000031cc4731071
  | 2, 8 => 0xd8376adb6b03f003fc3fffcf03c3fff3f3fffffffffffffffc37ffdbfffc00000000000fffffff000003f303fc3fcddf03c3f5f7f3ffffffffc0000ffffc0003ffe38cff333fffa0d8376adb6bfffffc003fff0ffc03ff03fc
  | 2, 9 => 0x38003fc3fc0c0000360d3f3ffff000000000ce33b8cec0003ff03fc3fffff03c3f0f3f3fffffffffffff00000000000ffffffffffffffffffffff6be38cfffffffff0d8376adbffff8cffffffffa0d8376adb6b03f003fc3fc0cfffc3fff3f3
  | 2, 10 => 0xfffffffffffffffffc000000fc00000000000fffffffec00ffff03ffc000f003fffffc03fc0ffc03c03f30fc3c0f0c00e38ce3333fffa0d837ffdb6bffff03ffffc0ff03fff0fff303f003fc0000c003c000f003e3fce3ff3ff2efdbf7fafbfb
  | 2, 11 => 0xfc0fffffc0000ffffc0f0fffe000e3333030a0d83708cb6bfc00ffffc000fffffc0003ff1c001cccc0000f27c8000094e38c03033030a0d8376adb0affffe3fff332f0d8376adb6bffff03fffffff003fffffc0303f003fc3fc0cf03c3f0f3f3
  | 2, 12 => 0xfff0ffffffc0c000000000000000fc003fff0ffc038c03fc0380e330333280d8036ad36bffff000000000fffffff000003ff03fffffff00003fffc030000e000333200d8376adb6b1c73000000000f27c89524000000fc003fff000003ff0000
  | 2, 13 => 0x380e330333280000360d363ff8cff33f332a0fc3f6adb6f000000003c3c0ce33b8cec00fffffc3c0003001cc4031001000000003ffc0fe003fc03fcfff0ffffffc0cf03c3f0f3f303f000003fc0c00003f0f000000000003c3c000000000000
  | 2, 14 => 0x3ff00003fff000003fffc00ffffffffffffffffff6adbff1c001ccccc0c5f27c884249403f003fc3fc0cfffffffffff0000000000000f03c3f0f3f3fffffffffffffcfb3feeffef0380ff303fff80000360d3630000ffc3c0000fff380003fe
  | 2, 15 => 0xfc0ffc03c03f30fc3c00000cfc00ffffc0000fffc00003fffffffffffffffce33b8cef8e03f003fc0000cf03c000f3f3007000cc0cc04f03c09020900000ffffc0000f03c00003ff03ff00003ffff000000000001c00000000000f27c8000000
  | 3, 0 => 0x3fc00fc03ffff000000000ffffffffffffffffc3c03c30300c0701071ffffffffffc0cfffffffffff1c7300cc0cc04f27c8952490e000e333333200d8376a036b038003333330a0c03368db6b0000e330000000d80000036b
  | 3, 1 => 0xffffe3f3ff3ef0d8376adb6be3fffffffffff0d837ffffff0000fffc3fff0fffc3ff03fffc0ffc000003001c04030000ffffe3ff3ff2e0d8376adb6b0000fffffffff00000000000fc00ffffc0000ffffc0003ff000003c3fc3cffffff8cefff
  | 3, 2 => 0x7300000ccd5f27c8952494000003c3fc3cfce33bffff8e1c7300ccc0005f27c8952494000003c3fc3cffe3fbfcffffffffe3333332afffffffff6b0000fc003fff0fffc3fff3ffffff00003ffffffffffffc001c731c000ccd0f27c8952494
  | 3, 3 => 0xffffffffffffffdbf7fafbfb0000000000000ffffffffc00fc00ff3300000ffffc0003ff0000fffffffff000000003ff0000fc003ffffffc03ff03fcfc0ffc03c00000fc3c0f0c0c000003c3fffcfce33b8cef8efc00fc03c03c30fc3c0c0c0c
  | 3, 4 => 0xfc00ffffc0000ce33800038efc00fffffffffffffc0003ff0000ffffc0000000000003ff03f000003ffcf00003fcfc0000000333000000c03000036b000003c3fc3cffff3bffeffeffff03ffc000f0fffc0ffc0f000003c3fc3cfce33b8cef8e
  | 3, 5 => 0xfc00ffffc0000fe3f80003ff00001ccccccd5f27c8952494e38cfff3fffff0d8376adb6b03ff00000000000003fffc00000003fffc3cfce33b8cef8fffffff333fffa00000000000fc00fffc00000ffffc0003ffe38ce3f3ff3efcfb3feeffef
  | 3, 6 => 0xe38ce3330000a0d83400db6b0380e3333332a0000360d36b0000fc003fff0f0003f00000000003ffc000ffffffffffffe380e333330080d83760d36bffff03c3fc3cffffffffff8efc00ffffc0000ffffc0003f3fc00e333000000d83400036b
  | 3, 7 => 0xe38fe333333fb0d8376fdf6bff8cfffff332afffff6adbff0000ffffc0000ffff80003fffffffffffffff003fc00ffff0000fc003fff0fffffff03ff000000003ffc0ffc03ff03fcfffffffffffff000000003ff03f0fffc3fffcf03c3f0f3f3
  | 3, 8 => 0xff8fe3333332a0fc3f6fdf6bffffff333fffa0d8376adb6bffffffffffffff0003f003f0e38ce3333332a0d8376adb6b03f003fffffcf0c03368db6be38cff3f33f3a0d8376adb7bfc00ffffc0000ffffc00038eff8fff33f33fb0d8376adb6b
  | 3, 9 => 0x3fff000003ff0000ffff0330330080000360d363e000e000000000d834000368ffff03c3fc3cf00000000000e38c00003332a0d8376ad800000000003fc00000000000000000fc000000000000000000fc00ffffc0000fffffffffff
  | 3, 10 => 0x3c3fc3cfc0300000382e000ff3300000ffc340003ff0000000000000000000003ff000003c3fc3cf0000000038efffffffffffff0d8376adbfffc00ffffc0000ffffc0003fc000003c3fc3cfce3ff8cff8f03fffc003ffffffc03fffffc
  | 3, 11 => 0x1c731cccc0000f27c895249403f003fffffcfce33b8cef8effff03ffc000f003fc00ffff000f0000003f3000000f0c00e3ffe3333332f0d8376aff6bfc00fc03c03f00fc3c0f000cffffffffffffff27c8952400e38ce3333332a0d837ffff6b
  | 3, 12 => 0xe000fffffffff0d8340003ff03f000003fffc00003fff000fffffc3c03c30000c4001071fffffffffffff00000000003fffffc3c03c3031cc4000071fc00ffffc0000fffffff03ff000003c3fc3cfffc03ff0000fc00ffffffff000000000000
  | 3, 13 => 0xfc0fffffc0030ffffc0303fffc00ffffc0000ffc000003fcff8f0000000000fc3f6fdc000000fc003fff0f00000003f00000fc003fff0ffffffffffcfffffc3c03c3031c007300700000fc003fff0fe003fc03fc03f003ffffc0ff03c3f0f3f3
  | 3, 14 => 0xfc003fff0ffc00000000fc00fffffffff00000000000e38c03330000a0d8376ad803000000003ffff000000000000000000000000ffffc0003ff03f0fffc3fc0cfffc3f0f3ff000003fffffcfce33b8cefff0000fc003fff0ffcc7ff13fd
  | 3, 15 => 0x3fc3fc0cf03c00003f3fc00ffffc0000ffffc0f0ffffc00fffffc3cf0d83708cb6bff8fe333f332b0d83f6adf6be38cff333332a0d8376adb6b03ff03fc3fc0ff03c3f0fff30000fffffffff0fc3c0f0ffffffffffff332a00000000000
  | 4, 0 => 0x3f003fc3fffff03c3f0f3f3fc0003c3c0000ffffc00038efc00ffffc0000ffffc0003fffc0003ffc0000ffffc0003ff0000fc03c03f30000000000c03800330330080d8376adb6bffff03c3fc3cf0d8376adb0afc0ffc00003f00fc3c0f0c0c
  | 4, 1 => 0xf27c8952400fc0ffc03c03f300000000000e000ffff00000ffff40003ff0000fc003fc00ffc03f003fcfffffffffffff0d837ffff6b0000000000000f03c00003f0000003fc00000f03c3f0f3f3038003303fc080000360d363
  | 4, 2 => 0xfc003fff0000000003fc000003c3fc3cf00000000000e3ffe3333ffff0d8376adb6bfffffc0003c3031cc473107003f0fffc3fffcffc03ffd3fffffffffc3fffc00000000000fffffc003fff0ffffffffc00
  | 4, 3 => 0x3f003303fc0c00003f0f363ffff03fc3fc0cfffffffff630000fffffffff000000003f3e38cfffff332a0d8376adbff0000fc003fff0ffc03ff038ce38c03333300a0003760db6303f0fffc3fffc00000000000ffffffffffffff03c0902090
  | 4, 4 => 0xe3ffe3333332a0d837ffff6b03ff03fc3fc0cf03c3fffff3fc0fffffc0003ffffc000fff03f0000000000ffffbfffc00ffffffffffffff27c8000094e3fce3333ff2e0d837fafb6be38ce3333ff2a0d8376adb6bffff000000000ffffff0f000
  | 4, 5 => 0xfffffffffffff003fc00fc03ffff03c3fc3cfcfb3feeff8e03f003fffffcfce33becffefe38c03330000a0d8376adb6b1c731ccccccd5f03c0902090e38ce3ff3ff2e0d8376adbfb03ff00000000f0000000fc0003ff00003ffff00003f0f000
  | 4, 6 => 0x3c3fc3cf0033800ec02ffff000000000fffff8cec000000000000000ffc03ff03fc000003fc3fc00f03c00003f30000fc003fff0ffc03fffffc000003c3fc3cf000038cec000000fc003fff0ffc03f003fc000003c3fc3cfcff3f8fef8e
  | 4, 7 => 0xe38cfffffffff0d8376adb6be000e333333200d83400036bfc0f0003c00030003c000c00000003c3fffcffff3bffeffeffff03fc3fc0cf03c3f0f3f30000fc003fff0ffc03ff03fffc00fffffc3cf00000000000e000e3ffc0000ffbfc0003ff
  | 4, 8 => 0x3c3fffcf00000000000e38c0000000000000360d000e000e3333332a0d83400036bffff000000000fffc3fff000e38ce3333ffff0d8376adb6bffff000000000fe3fbfcfc00ff8ce3333332a0d8376adb6b000003c3fc3cffff3b8cef8e
  | 4, 9 => 0xffff000000000ffffffffc0c0000fc0033320ffc03ff03fcfff0ffffffc0cfffff60d3ffffffffc3fffff0000000000003f003fc3fc0cf03c3f0f3ff0000fc003fff0ffc3fff0ffc1c731ccccccd5f27c89524000000000000000f27c8000094
  | 4, 10 => 0xfffffffffffffffc03ff000003f0fffffffff00000000000ffffffffffff0000000000001c7300c0cc0c5f27c8952484ffff03ffc000f003fc000003000003c3fffffce33b8cef8efc00ffc3c0000ffffc0003feffff03fffffcf00000000000
  | 4, 11 => 0xfffffc3c03c3031cc47310000000fc003fff0ffc03ff03fcffff03ffc0000003fc00fc03000000003c3c0ffc03ff038cfffffffffffffffc000003fc00000000000000fc3c0f0c0cfc00ffffffff0ffffc0003ffffff03ffc000f0033800ec02
  | 4, 12 => 0xff8fff333333a0dc376bdb6b0000fc003c3c0ffc03ff03fc03f0ffffffffff03c3f0f3ff000003fc3fc0c000000003f3e38ce3333332a0d8376adbff1c701cccccc04f27c890209403f003fc3fc0cf03c3fffff3007000cccccc5f23c8942494
  | 4, 13 => 0xfc00fffffc3cfcfb3f8cefefffffff3f33f3a0d8376adb6bffff03ffc000f003fc00fc0003ff00003ffff0fc3ffffc0c000000000000000003fffc00e38ce3333332a0fc3f6fdf6fffff0003fffff0003ffffc00000003ffc000f00000000003
  | 4, 14 => 0xfc0000000fffc00003fc0000fc003fff0ffc03ff03f0ffff03ffc000fffffffffc03ffff000000000003fc00fc00e3fce3fffffef0d8376adb6bfffffffffc3cf000000000000000000000000ffffffffffc03ff00003ffff00003fffc00
  | 4, 15 => 0x3c3fffcff0003f003f00000fffffffffffc03ff03ff0000fc003fff0000000003fce000e333000000d8376adb6be000e3330000000000000363ffffffffffffff03c3f0f0000000000000000ffffffffffffc0cfc03c03220fc3c0a080c
  | 5, 0 => 0xfffffffffffff00003fffc00ff8cffffff3ef0d8376adb6be3ffe33333f3a0d8377bdb6b1c731ccccccd5f27c80000941c001ccccccd0f27c8950094e38ce3fff332f0d8376adb6bfc00fc003fff0fffffff03fce38c0000000000d8376adb6b
  | 5, 1 => 0xffffe3f3ff3effffffffffef03f0fffffffffffffbffffffe38cff333332affc376adbff03ff000003c30000007310000000fffffffffce33b8cefff03ff03fc3fc3cf03c3f3f3f3ffff03ffc000f003c000f003ffff03ffc000f31ffc73fc73
  | 5, 2 => 0xfc3c03c3000000000071fc0003c3fc3cffffff8cef8efc00fffffc3cfce33b8cef8efc00ffffffc00ffffff003ffffff03c3fc3cfce33b8cef8efc0f0000000000fc3c0f0c0000001ccccccd500000000094fc00ffffffffffffffffefff
  | 5, 3 => 0xffffffc3fffffffffffffffefffffffc3fffcfffffffffff03f0fffc3fffcffc03ff03fc0000fc00003f00fc000f000ce38cfff3ffffffff3fffffffe38ce3333332afffffffffff0000ffc3fc3cffff3b8ceffeff8cffffffffafffffffdbff
  | 5, 4 => 0x31cc4731071ff8ce3333332afffff6adb6bffff03fffc3cfce3ff8cff8f03ff03c3fffffce33bffff8efffffffffffffffffffffff3fffffffffffffffffffffffc0000000000000ffc00000000e3fce3fffffefffbfffeffff
  | 5, 5 => 0xe38ce3333332affc37ffdb6bfff0fffffffcfffffffcffffff8c000000000fffff6ad800fff0ffffc0000ffffff0f3fffffffffffc3cffffffffffff03f003c3fc3cffe3fbfcff8efc00ffffffff0ffc03ff03fcfffffffff332afffffffffff
  | 5, 6 => 0xfc00000000000fffff8cec00ffffffffffffffe3fbfcffff1c7300ccc0005003c8002400ffffff333fffafffffffffffffffe3ff3ff2effffffffffb0000e00033320ffc03ff036803f0000000000fffc3fff000ffff003c00000000c4001001
  | 5, 7 => 0xffff00003fc00ffffffffff0007300000ccd50000095240003f0000000000fe3fbfcfc00fff0000000000ffffff0f000fc00e33300000ffffc00036bfffcfffffff2effffffafbffffffffffffffffffff8cefff0000fc0033320ffc036a03fc
  | 5, 8 => 0x3fc00ffc03ff03f0fc0000000000000000000000fff0ffffffffcffffffff3ffffff03fc00000ffffffffff3ffffffffffffffff3bffeffeffffffffffff0fffffffffffffffe3fff332f0dbff6aff6b0000ffc3fffffce33b8cef8e
  | 5, 9 => 0xfff003fc3fc0cffffff0f3f3ffff03fffffcfffffffffffffc0003fc00000ffffc0003f3ffffffffffffffffc3fff3ffffffffffffffffffffffffffff8cffffff3effffffeefffffffffffffffffffffff0f3ff03f0fc003fff0fffc3fff3fc
  | 5, 10 => 0xffffffffffffffffffffff8efff0ffffffc0cffffc0003ff0000fc003c3c0ffc038c03fcffffffffffffffffffff03ffffff03fc3fc0cffffffffc00e38c000000000ffc37ffd800e3fcffff3fffeffff7fffbff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40ffffd5540ffffd2053ff6ed56ffffd7cffebffacffffffff92aaaaabfffffffffd23912afd557fff0ab402df02dc912afd557fff0ffc03ff03fc6ed56ffffd7cffebffacffffffff92aaaaabfffffffffd23fe40ffffd5540ab6a80002dc
  | 0, 1 => 0xffff92aaaaabfab6aadfac004bf04bfc3fc0cf4bd7f0f3f300006d5555540000000002dc249527c3fc3cf8a22a8cae8c6ed56ffffd7cfaa2aa8caedcffff92aaaaabfffffffffd23fe40ffffd5540ffffd2053ff6ed56ffffd7cffebffacffff
  | 0, 2 => 0xffff92aaaaabfffffffffd234bf04bfc3fc0cf4bd7f0f3f301bf00002aabf00002dfac00ffff92aaaaabfffffffffd234bc04bfc37408f4bd760d3f34a404bfc15400f4bd52053f3249527c3fc3cfce33b8cef8effccfffff776afffff6adbff
  | 0, 3 => 0xe38ce3333332a5d9776adb6bffffffffffffffffffffffff912afd557fff0ffc03ff03fcfffffffffffffab6aadfaedc00006d5555540000000002dcb40fb403c03f30b4280f0c0c420043301100054955205363fffffffffffffab6aadfaedc
  | 0, 4 => 0x6ed56ffffd7cffebffacfffffe4092aa80000ffffd205123ffff92aaaaabfffffffffd23912afd557fff0ffc03ff03fc4bf04bfc3fc0ca0282d0a2d0fe40ffffd5540ffffd2053ff249527c3fc3cfce22b8caf8cffff92aaaaabfffffffffd23
  | 0, 5 => 0x249527c3fc3cfce33b8cef8e249527c3fc3cfce33b8cef8e01bf00002aabf00002dfac004bf04bfc3fc0cf4bd7f0f3f3fe40ffffd5540ffffd2053ff4a404bfc15400f4bd52053f36ed502aa8000f003fc00fc03db6ad83c03c3031cc4731071
  | 0, 6 => 0x249527c3fc3cfce33b8cef8e6ff56ffffffcfaa2aadcaedc912afd557fff0ffc03ff03fc43804330330085495760d3634bf04bfc3fc0cf4bd7f0f3f36ed502aa8000f54bfd20fd236ed502aaa828ffebffacfd236e406fffd5540febfd2053ff
  | 0, 7 => 0x6ed56ffffd7cffebffacffff249527c3fc3cfce33b8cef8e4bf04bfc3fc0cf4bd7f0f3f36ed56ffffd7cffebffacfffffe40ffffd5540ffffd2053ffb40fb403c03f30b4280f0c0cfe4092aa80000ffffd205123249527c3fc3cfce33b8cef8e
  | 0, 8 => 0x249527c3fc3cfce33b8cef8e01bf00002aabf54957fffd236e406fffd5540febfd2053ff00006d5555540000000002dc912afd557fff0ffc03ff03fc00006d5555540549552053ff01bf00002aabf00002dfac004a404bfc15400f4bd52053f3
  | 0, 9 => 0x912afd557fff0ffc03ff03fcdb6ad83c03c3031cc4731071912afd557fff0ab402df02dc000000000000054955205123912afd557fff0ffc03ff03fc912afd557fff0ffc03ff03fc6ed56ffffd7cffebffacffffffffffffffffffffffffffff
  | 0, 10 => 0xf200ff7755540ffd752053ffffff92aaaaabfffffffffd23249527c3fc3cfce33b8cef8e912afd557fff0ffc03ff03fc249527c3fc3cfce33b8cef8e249527c3d414fce33900ef8e4bf04bfc3fc0cf4bd7f0f3f3249527c3fc3cfce33b8cef8e
  | 0, 11 => 0xffffffffffffffffffffffffe38c82222222a5d9776ad92300006d5555540000000002dcb5bfffd7fffffab62adfaedc912afd557fff0ffc03ff03fc249527c3fc3cfce33b8cef8e43bf43303babf54957ffff63ffffffffffffffffffffffff
  | 0, 12 => 0xffffffffffffffffffffffff6ed502aa8000f003fc00fc03ffff92aaaaabfffffffffd23912afd557fff0ffc03ff03fc4bf04bfc3fc0cf4bd7f0f3f3249527c3fc3cfce33b8cef8efe40ffffd5540ffffd2053ffffffffffffffffffffffffff
  | 0, 13 => 0x4bf002a82a80cf4bd7f0f123ffffdbfebfebfffffffffff3249527c3fc3cfce33b8cef8e4bf04bfc3fc0cf4bd7f0f3f3fffffffffffffffeabffaffcb5bfb7c3febfffff3bffefae00006d5555540000000002dce200ef77555405d9752053ff
  | 0, 14 => 0x9000fd5555540ffc012003fcff6affffffff0fffffff53ffffffffffffffffffffffffff912a90002aab0ffc03ff0120ffffffffffffffffffffffff912afd557fff0ffc03ff03fcda40fffd55540fffd52053ffdb6ad83c03c3021480530050
  | 0, 15 => 0xfffffffffffffab6aadfaedc4bf04bfc3fc0cf4bd7f0f3f3fe40ffffd5540ffffd2053ffffffffffffffffffffffffff249527c3fc3cfdeb7facffaf912a90002aab0ffc03ff0120e200e333111005d97520536bfe40ffffd5540ffffd2053ff
  | 1, 0 => 0x912afd557fff0ffc03ff03fce38ce3333332a5d9776adb6b6ff56ffffffcffebfffcffffb400b403c01400b42800000c6ed502aa8000f003fc00fc03e3bf82222aabf5d977fffd23249527c3fc3cfce33b8cef8efff0ffffffd4cffffff0f3ff
  | 1, 1 => 0xfffffffffffffffffffffffffe40ffffd5540ffffd2053ffb5bf9282aaabffff3bffed22ffff92aaaaabfffeabffad20fe40ffffd5540ffffd2053ff4bf04bfc3fc0cf4bd7f0f3f3b400b403c01400b42800000cffffdbfebfebfffffffffff3
  | 1, 2 => 0x628463333130a5c97728db6bffff92aaaaabfffffffffd23ffc0fffff7548fffff60d3ff669567f3fd3cfdeb7facffefb5bfb7c3febfffff3bffefae912afd557fff0ffc03ff03fc249527c3fc3cf8a22a8cae8c912afd557fff0ffd57ff53ff
  | 1, 3 => 0xfe40ffffd5540ab6a80002dcebfcebff3ff2efdbf7fafbfb4bff4bfc3febff4bd7fffff3fffffffffffffab6aadfaedc912afd557fff0ffd57ff53ff91bf90002aabf01402dfac00ffffffffffffffffffffffffda40fffd55540fffd52053ff
  | 1, 4 => 0x4bf04bfc3fc0cf4bd7f0f3f3ffff92aaaaabfffffffffd23249527c3fc3cfce33b8cef8e9000fd5555540ffc012003fcffffffffffffffffffffffff249527c3fc3cfce33b8cef8e4ad04bfc3d40cf4bd7a0f3f3fe40ffffd5540ffffd2053ff
  | 1, 5 => 0x4bff4bfc3febff4bd7fffff3fe40ffffd5540ffffd2053ffffffdbfebfebfab6aadfaed00000000000000549552051236ed502aa8000f002a800ac006ed502aa8000f54bfd20fd23249527c3fc3cfce33b8cef8efff0ffffffd4cffffff0f3ff
  | 1, 6 => 0x6ed502aa8000f54aa920ad204bf026a96a94cf4bd7f0f12f000000000000000000000000fe40ffffd5540ffffd2053ffffff92aaaaabfffffffffd23ffff92aaaaabfffffffffd23912afd557fff0ffc03ff03fc1c731ccccccd5a2688952494
  | 1, 7 => 0xf3aeff777fffaab422df8adc01bf00002aabf00002dfac00b5bfb403eabff0b42adfac0ce38ce3333332a5d9776adb6be38ce3333332a5d9776adb6b4bff4bfc3febff4bd7fffff34bf04bfc3fc0cf4bd7f0f3f3fa40ffff55540ffff52053ff
  | 1, 8 => 0x6ed56ffffd7cffebffacfffffe40ffffd5540ffffd2053ff4b604bfc3fc00f4bd7f053f3fffff3bbbbbbffffffffff6b00006d5555540549552053ff25254956bfc03f482bf00ff04be04b3c33c08749d770d373fffffffffffffab6aadfaedc
  | 1, 9 => 0xe38ce3333332a5d9776adb6b912afd557fff0ef403df03dcffffffffffffffffffffffff6ed502aa8000f003fc00fc03249527c3fc3cfdeb7facffaf912afd557fff0ffc03ff03fc912a90000283001400530000ffffffffffffffffffffffff
  | 1, 10 => 0xfe40ffffd5540ffffd2053fff3aeff777fffaffd77ffdbff01bf6d557ffff00002dfaedc912afd557fff0ffc03ff03fcdbfafffd7fffcfffd7fff3ff012049543fc00f4803f003f0ff6affffffff0fffffff53ff4bf04bfc3fc0cf4bd7f0f3f3
  | 1, 11 => 0x249527c3fc3cfce33b8cef8e4bc04bfc37408f4bd760d3f3ffccfffff776aab6aa4a8adcfed5fffffd7cffffffacffffe200e333111005d97520536b4bf04bfc3fc0cf4bd7f0f3f34bf04bfc3fc0cf4bd7f0f3f34bff4bfc3febff4bd7fffff3
  | 1, 12 => 0x4a4f4bfc156b3f4bd52f5ff3fe4092aa80000ffffd205123fe40ffffd5540ffffd2053ff912afd557fff0ffc03ff03fcfe40ffffd5540ffffd2053fffff0ffffffd4cffffff0f3ff4bf04bfc3fc0cf4bd7f0f3f3912a90000283001400530000
  | 1, 13 => 0x4b604bfc3fc00f4bd7f053f36e406fffd5540febfd2053ff6e406fffd5540febfd2053ff4a404bfc15400f4bd52053f34bf04bfc3fc0cf4bd7f0f3f3ffffffffffffffffffffffffffccfffff776afffff6adbff249527c3fc3cfce33b8cef8e
  | 1, 14 => 0xfffffffffffffffffffffffffffff3bbbbbbffffffffff6be2008222000005d975205123ee40efffd5540ffbfd2053ff00006d5555540000000002dcffffdbfebfebfffffffffff34bf002a82a80cf4bd7f0f123b400b403c01400b42800000c
  | 1, 15 => 0x6ff56ffffffcffebfffcffffda40fffd55540fffd52053ff25b56fd7fffcffeb3bfceffeffffffffffffffffffffffff6e406fffd5540febfd2053ffffff92aaaaabfffffffffd23000000000000000000000000
  | 2, 0 => 0x249527c3fc3cfce33b8cef8eb40fb403c03f30b4280f0c0c912afd557fff0ab556df52df4bf04bfc3fc0cf4bd7f0f3f3000000000000000000000000dbfafffd7fffcfffd7fff3fffe40ffffd5540ffffd2053ff4bf04bfc3fc0cf4bd7f0f3f3
  | 2, 1 => 0x6f6a02aaaaab0003fedf5003b5bfb403eabff0b42adfac0c4bf04bfc3fc0cf4bd7f0f3f3e38c82222222a5d9776ad92301bf00002aabf00002dfac0001bf6d557ffff00002dfaedce38ce3333332a5d9776adb6b6ed56ffffd7cffebffacffff
  | 2, 2 => 0xffff92aaaaabfab6aadfac006ed502aaa828ffebffacfd23912afd557fff0ab402df02dc01bf00002aabf00002dfac006ff56ffffffcffebfffcffff4bf04bfc3fc0cf4bd7f0f3f34bf04bfc3fc0ca0282d0a2d0f3ae92222aabaffd77ffd923
  | 2, 3 => 0x912a90002aab0ffc03ff01209095fd555554fffc0120affc249527c3fc3cfce33b8cef8effffffffffffffffffffffffb5bfffd7ffffffff3bffeffeff6affffffff0fffffff53ff912afd557fff0ffc03ff03fc4ad04bfc3d40cf4bd7a0f3f3
  | 2, 4 => 0xe3bf82222aabf5d977fffd23249527c3fc3cf8a22a8cae8cfffff3bbbbbbfab6aadfae4801bf00002aabf54957fffd23249527c3fc3cfce33b8cef8ee38ce3333332a5d9776adb6b6ed56fffd554f003fc00fedfffffffffffffffffffffffff
  | 2, 5 => 0xe3bfe3333bbbf5d977ffff6bf600f733d11405fd7d20536ff3aeff777fffaffd77ffdbfff32aff777fff0ffd77ff53ffe38cc3323322a5d9776adb63fed5ffffd554fffffd20ffff6e4002aa80000003fc00500343806f75775485495760d3ff
  | 2, 6 => 0xfbfeffff7fffeffff7fffbffe38ce7337336a5d9776adb6f25bf27c3febffce33bdfef8e438c43303322a549576adb63ffff92aaaaabfffffffffd23fffcfffffff6effffffafbfff38ef733733fa5fd776fdb6ff78ff733f33fb5fd7f6fdf6f
  | 2, 7 => 0x18721ccc4ccd4a2680952094249527c3fc3cfce33b8cef8eda40fffd55540fffd52053ffffcc92aaa222afffff6ad923249527c3fc3cfdeb7facffaf208423033030a5c97728db2be38cef777776a5d9776adbffdb6ad83c03c3031cc4731071
  | 2, 8 => 0x549552051234bfa4bfc3febcf4bd7fff3f3ffffffffffffffffffffffffff6a92aaaaab0fffffff51234bf34bfc3fc9df4bd7f5f7f3fffffffffffffffffffffffff3aeff777fffaffd77ffdbfffffffffffffffffeabffaffc
  | 2, 9 => 0x43804b74374085495760d3f3ffff92aaaaabfef7bbdfed024bff4bfc3febff4bd7fffff3fffffffffffffab6aadfaedcffffffffffffffffffffffffe38cef777776a5d9776adbffffeeffffffffafffffffdbffdbfadbfc3febcfffd7fff3f3
  | 2, 10 => 0xffffffffffffffffffffffffffff92aaaaabfffffffffd236ed502aa8000f003fc00fc03b40fb403c03f30b4280f0c0ce3aee3333bbba5d977ffdb6b6ff54bfebfc0ff4bfff0fff34ad002a80000c003d400f003ebfcebff3ff2efdbf7fafbfb
  | 2, 11 => 0xfe4fffffd57f3ffffd2f5fffe284e3333130a5d97728db6bfe40ffffd5540ffffd2053ff1c401cccc4440a2688000094e38ca3233232a5d9776adb2befdde3bbb332f5dbff6aff6b6fff02aaaaabf003fedffc03dbfadbfc3febcfffd7fff3f3
  | 2, 12 => 0xfff0ffffffd4cab6aad0a2dc912afd557fff0ffc03ff03fcc388e331333285d9576ad36bffff92aaaaabfffffffffd2301bf00002aabf00002dfac008108e111333205d9576a536b1c73108888895a2688952400912afd557fff0ab402df02dc
  | 2, 13 => 0xc388e331333285d9576ad36bf78cf733f336a5fd7f6adb6f249527c3fc3cfce33b8cef8eda4a902800030014c403100101206d557ffc0fe803fc03fcfff0ffffffd4cffffff0f3ff01b000002a80c00002d0a000249527c3fc3cf8a22a8cae8c
  | 2, 14 => 0x1bf00002aabf00002dfac00ffffffffffffffffffffffff1c511ccccc4c5a26888424944bf04bfc3fc0cf4bd7f0f3f3000000000000054955205123ffffffffffffffffffffffffd3aaff757fff8ffd57ffd3ffb400ffd7d5540fff392043fe
  | 2, 15 => 0xb40fb403c03f30b4280f0c0cfe40ffffd5540ffffd2053fffffffffffffffef7bbdfefde4ad04bfc1540cf4bd520f3f3087008cc0cc04a02809020904a406ffd55540f4bd52053ff01bf00002aabf00002dfac001c40108880000a2688000000
  | 3, 0 => 0x154005003ffff92aaaaabfffffffffd23db6ad83c03c3031cc4731071ffffffffffffffffffffffff1c7318cc8cc95a2688952490e308e333333205d9776a536b638463333330a5c97768db6bc200e331111005d95520536b
  | 3, 1 => 0xfffff7fbffbfffffffffffefe3bfef777ffff5d977ffffffdb6afffd7fff0fffd7ff53ff900a90000003001400030000fffffbffbffbfffffffffffb00006d5555540000000002dcff6affffffff0fffffff53ff249527c3fc3cfdeb7facffaf
  | 3, 2 => 0x3300000889500000952400249527c3fc3cfce33b8cef8e0c5100888000500288002400249527c3fc3cfdeb7facffaffffff3bbbbbbffffffffff6b912afd557fff0ffd57ff53ffffff92aaaaabfffffffffd231c731ccccccd5a2688952494
  | 3, 3 => 0xffffffffffffffffffffffff000000000000054955205123fe40ffffd5540ffffd2053ff00006d5555540000000002dc912afd557fff0ffc03ff03fcb40fb403c03f30b4280f0c0c25b56fd7fffcfee33bdcefdeb405b403c03c30b4280c0c0c
  | 3, 4 => 0xfe40ffffd5540ef7b90043defe40ffffd5540ffffd2053ff00006d5555540000000002dc01b500002aa8f00002dcac0062006333111005c97520536b249527c3fc3cfdeb3bacefae6ed502aa8000f003fc00fc03b5bfb7c3febffef73bdfef8e
  | 3, 5 => 0xfe40ffffd5540ffffd2053ff00000c444444000000000094f7bffff7ffffffff7fffffff01bf00002aabf00002dfac00249527c3fc3cfce33b8cef8efffffffffffffab6aadfaedcfe40ffffd5540ffffd2053ffe79de7f3ff3efdfb7feeffef
  | 3, 6 => 0xe284e3331110a5d97520db6b43806331331085495760d36b912afd557fff0ffc03ff03fc000000000000054955205123e380e333331085d97760d36bffffb7ebfebfffffffffffaffe40ffffd5540ffffd2053fffe40f3bb91100ffffd20536b
  | 3, 7 => 0xe38fe333333bb5d9776fdf6bffccfffff776afffff6adbfffe40ffffd5540ffffd2053ff6ed56fffd554f003fc00fedf912afd557fff0ffd57ff53ff912afd557fff0ffc03ff03fcfffffffffffffab6aadfaedcdbfafffd7fffcfffd7fff3ff
  | 3, 8 => 0xf78ff333b33bb5fd7f6fdf6bfffffffffffffffffffffffffffffffffffffffeabffaffcf3aef3333bbbaffd77ffdb6b6ff56ffffffcffebfffcffffe38ceb373372a5d9776adb7bfe40ffffd5540ffffd2053fff78ff733f33fb5fd7f6fdf6f
  | 3, 9 => 0x12a00002aab000002df0000ffffd3babbabffffffffff63e200e333111005d97520536bffffb7ebfebffab6aadfae8ce38c82222222a5d9776ad923012049543fc00a0002d002d09000fd5555540ab4000002dcfe40ffffd5540ffffd2053ff
  | 3, 10 => 0x249527c3fc3cfce33b8cef8ef200ff7755540ffd752053ff000000000000000000000000249527c3fc3cf8a22a8cae8cfffffffffffffffffffffffffe40ffffd5540ffffd2053ff249527c3fc3cfce37f8cff8f91bffd557ffffffc03ffaffc
  | 3, 11 => 0x1c731ccccccd5a26889524946ff56ffffffcfee3bbdcefde6ed502aa8000f003fc00fc03000f0000002b3000000f0c00e39de3333332f5d9776aff6bb40ab403c03f00b4280f000cfffffffffffffab6aadfaedce38ce3333332a5d9776adb6b
  | 3, 12 => 0xe200ef77555405d9752053ff01ba00002aabc00002dfa0004a40483c01400000c4001051fffffffffffffab6aadfaedcdb6ad83c03c3031cc4731071ff6affffffff0fffffff53ffb5bfb7c3febffffe2bffafacff6affffffff0ab6aadf02dc
  | 3, 13 => 0xfe4affffd5570ffffd2353fffe40ffffd5540ffea92003fcf78f9222a22bb5fd7f6fdd23912afd557fff0ffc03ff03fc912afd557fff0ffd57ff53ffdb6ad83c03c3031c80730070912afd557fff0ffc03ff03fc4bf04bfc3fc0cf4bd7f0f3f3
  | 3, 14 => 0x912afd557fff0ffc03ff03fcfffffffffffffab6aadfaedce38c82222222a5d9776ad923000000000000000000000000000000000000054955205123dbf0fffd7fd4cfffd7f0f3ff24956fd7fd7cfce33b8cefde912afd557fff0ffc47ff13fd
  | 3, 15 => 0x4a404bfc15400f4bd52053f3fe40ffffd5540ffffd2053fffed5fffffd7cffffffacffffe78de333b332b5d97f6adf6bf38cff777776affd776adbff4bf54bfc3fc0ff4bd7f0fff300006d5555540000000002dcfffffffffffffab6aadfaedc
  | 4, 0 => 0x4bf04bfc3fc0cf4bd7f0f3f3fe40b7ebd4140ffffd2053affe40ffffd5540ffffd2053fffe40ffffd5540ffffd2053ff00002401401400000000000c43804330330085495760d363ffffb7ebfebfffffffffffafb40fb403c03f30b4280f0c0c
  | 4, 1 => 0xb40fb403c03f30b4280f0c0cfa40ffff55540ffff52053ff9120fd557fd40ffc03f003fcffffffffffffffffffffffff4a404bfc15400f4bd52053f34a404bfc15400f4bd52053f343a04b743fc08f4957f0d3f3
  | 4, 2 => 0x912a90002aab0ab402df0000912afd557fff0ab402df02dcb5bfb7c3febffab62adfae8ce3bfe3333bbbf5d977ffff6bdb6ad83c03c3031cc4731071dbfafffd7fffcfffd7fff3fffffffffffffffab6aadfaedcffffffffffffffffffffffff
  | 4, 3 => 0x43b043303b80c54957f0f363ffffdbfebfebfffffffffff300006d5555540000000002dce38cef777776a5d9776adbff912afd557fff0ffc03ff03fc638443323300a5497760db63dbfafffd7fffcab682dfa2dcfffffffffffffab6aadfaedc
  | 4, 4 => 0xe3bfe3333bbbf5d977ffff6b4bff4bfc3febff4bd7fffff3fe45ffffd5543ffffd205fffffff92aaaaabfffffffffd23fffffffffffffab6aadfaedce3bce3333bb2e5d977fafb6be3aceb773ff2afd977fadbfbffff92aaaaabfffffffffd23
  | 4, 5 => 0xfffffffffffffab7fedffedfffffb7ebfebfffffffffffaf6ff56ffffffcffebfffcffff628402220000a5497520d9231c731ccccccd5a2688952494e38ceb773772a5d9776adbfb009500000000f0000000ac0001bf00002aabf00002dfac00
  | 4, 6 => 0x249527c3fc3cf8a33a8cee8effff92aaaaabfffffffffd230000000000000548012001204b604bfc3fc00f4bd7f053f3912afd557fff0ffc03ff03fc249527c3fc3cf8a22a8cae8c912afd557fff0ffc03ff03fc249527c3fc3cfce33b8cef8e
  | 4, 7 => 0xe38cef777776a5d9776adbffe308e333333205d9776a536b240500028000300028000c00b5bfffd7ffffffff3bffeffeffffdbfebfebfffffffffff3912afd557fff0ffc03ff03fcfed5fffffd7cfab6aa8caedcee40efffd5540ffbfd2053ff
  | 4, 8 => 0x25b56fd7fffcfaa22adcaedce38c82222222a5d9776ad923e200e333111005d97520536bffff92aaaaabfffffffffd23e38ce3333332a5d9776adb6bffff92aaaaabfffffffffd23ffccf3bbb332afffff6adb6bb495b7c3fc3cffff3bacefae
  | 4, 9 => 0xffff92aaaaabfffffffffd23912afd557fff0ffc03ff03fcfff0ffffffd4cffffff0f3fffffffffffffffab6aadfaedc4bf04bfc3fc0cf4bd7f0f3f3912afd557fff0ffc03ff03fc1c731ccccccd5a2688952494000000000000000000000000
  | 4, 10 => 0xfffffffffffffffeabffaffcfffffffffffffab6aadfaedcfffffffffffffab6aadfaedc1c7314c8cc8d5a26889524846ed502aa8000f003fc00fc03249527c3fc3cfce33b8cef8efe40ffffd5540ffffd2053fffffffffffffffab6aadfaedc
  | 4, 11 => 0xdb6ad83c03c3031cc4731071912afd557fff0ffc03ff03fc6ed502aa8000f003fc00fc03912ab5417ebf0ffc03ff03acfffffffffffffffeabffaffc000000000000000000000000ff6affffffff0fffffff53ff6ed502aa8000f003b800ec02
  | 4, 12 => 0xf38ef3333333a5dd776bdb6b912afd557fff0ffc03ff03fc4bf06ffd7fd4cf4bd7f0f3ff0000495415400000000002d0e38ce3333332a5d9776adb6b1c701cccccc44a26889020944bf04bfc3fc0cf4bd7f0f3f30c710ccccccc5a2288942494
  | 4, 13 => 0xfed5fffffd7cffffffacfffffbeefb3f33f3a7ddf77bdb7b6ed502aa8000f003fc00fc0301bf00002aabf00002dfac00000000000000000000000000e38ce3333332a5d9776adb6b25bf0002aaabf0002adfac00000000000000000000000000
  | 4, 14 => 0xda40fffd55540fffd52053ff912afd557fff0ffc03ff03fcffff92aaaaabfffffffffd236ed502aa8000f003fc00fc03effdeffffffefffbfffefffffffffffffffffab6aadfaedc00000000000005495520512301bf00002aabf00002dfac00
  | 4, 15 => 0x25b56fd7fffcffea2bfcaffc912afd557fff0ffc03ff03fc00006d5555540000000002dce200e333111005d97520536be200e333111005d97520536bffffffffffffffffffffffff000000000000054955205123b40cb403c03620b4280a080c
  | 5, 0 => 0xfffffffffffffab6aadfaedcffddffffff7effffffeeffffe3aee33333b3a5d9777bdb6b1c731ccccccd5a26889524941c621ccccccd0a2688950094e38ce3333332a5d9776adb6bff6affffffff0fffffff53ffe38c82222222a5d9776ad923
  | 5, 1 => 0xfffff7fbffbfffffffffffeffffffffffffffffffffffffff38cff777776affd776adbff012a0000028300000053000024956fd7fd7cfce33b8cefde4bfa4bfc3fc3cf4bd7f3f3f36ed502aa8000f003fc00fc036ed502aa8000f10bfc20fc23
  | 5, 2 => 0x48140140000000000050fed5b7ebfc3cffffffacffaffed5fffffd7cfef7bb8cefdeff60ffffffd40ffffff053ffffffb7ebfebffef7bbdfef8eb40f9002802b30b4280f0c0000000c444444000000000094ffffffffffffffffffffffff
  | 5, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffdbfafffd7fffcffe83ffa3fc900ab401403f00b4000f000cf7bffff7ffffffff7fffffffe38ce3333332a5d9776adb6bb495ffd7fd7cffff3baceffeffeeffffffffafffffffdbff
  | 5, 4 => 0x10844201021ffccf3bbb332afffff6adb6b6ed527ebfc3cfce3ff8cff8f25bf27c3febffce33bdfef8effffffffffffffffffffffffffffffffffffffffffffffff9000900000000ffc01200120effdeffffffefffbfffeffff
  | 5, 5 => 0xf3aef3333bbbaffd77ffdb6bfff5fffffffcfffffffcffffffcc92aaa222afffff6ad923fff0ffffffd4cffffff0f3ffffffffffffffffffffffffff6ff527ebfebcffebfffcffafff6affffffff0ffeabff03fcffffffffffffffffffffffff
  | 5, 6 => 0xfed592aaa828ffffffacfd23ffffffffffffffffffffffff0c5100888000500288002400fffffffffffffffffffffffffffffbffbffbfffffffffffb912af1113bbb0ffc03ff0368dbfa92a82aabcfffd7fff1234a40002800000000c4001001
  | 5, 7 => 0xffffdbfebfebfffffffffff30033000008895000009524006ff502aaaaa8ffebfffcfd23fff092aaaa80cffffff0f123fe40f3bb91100ffffd20536bfffcfffffff6effffffafbffffffffffffffffffffffffff9108fd5577760ffc036a03fc
  | 5, 8 => 0x912ad9543feb0ffc03ff03f0fe4092aa80000ab6a8000000fffaffffffffcffffffff3ffffffdbfebfebfffffffffff3ffffffffffffffffbbffeffeffffffffffffffffffffffffefdde3bbb332f5dbff6aff6bb5bfffd7fffffef73bdfefde
  | 5, 9 => 0xfff0dbfebfc0cffffff0f3f3fffffffffffffffffffffffffe40dbfe95400ffffd2053f3ffffffffffffffffffffffffffffffffffffffffffffffffffddffffff7effffffeeffffffffffffffffffffffffffffdbfafffd7fffcfffd7fff3ff
  | 5, 10 => 0xfffffffffffffffffffffffffff0ffffffd4cffffff0f3ff9000fd557d7c0ffc03ac03fcffffffffffffffffffffffffffffdbfebfebfffffffffff3f3ae92222aabaffd77ffd923fbfeffff7fffeffff7fffbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 727 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 727 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 727 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 727 then wireAt i else 0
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
  | 5 => 15
  | 6 => 115
  | 7 => 895
  | 8 => 518
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb8cfaaaeadc6d9eda66717ec95108c3c1464e6fb40f3c4295ddb75984c84e9e7fa363e76f86821d6981970b682862885712f9cd3b1aa9c20d6554f1
  | 6, 0 => 0x8996c8c888c41c4b84e99643832c4e3a7fab7d917b6e5e2d7a78f93579ee74007727946874940cce711539bd700977c86fa7c9c26c4c20246b52daa169be48e16537a2ea604f76465fdcd9bd5fc953235e1b5b3e5ac4c7645955702358b976ee522286b14e85a60a4db9095c4cfe34a349c1e48f4438ba6444118bfe43d4607143c462a93c0e5eb43c08f4103b3bf167399e4cee39450f713821de0e371e6076329eda4331b2df2e2ef6ede32c6bb73c2b80bda32a816c9929a82673298127c628951f9123d0c4a523756576217e88a61f4d9f861c9465591b4098fe15d7f268154817b40bfb557207642a2605c5db8a04e9857203fd8a5d0372e311026ca804
  | 6, 1 => 0xffb0003fff0aa90bfdcb68d2fc834bf0fc5e6085fa50690cf994c049f8f88370f70c97cbef6f8ad6eeb3944aed6113afea6e33bee8b09c46e4f86da1e46948ace152c47ade6424cadc800667d35c4658d1faab6ecc56b154c7c2f9a3c48a98bdc4392063bff71852bc69401ebb3f0778babd3c41b74318d0b318fa3ab1375680ae470306adeb76beabf76020abf6a317a5b3675ba0d7b5a49fdf8bb79bd9d0d69908359498cbc5b79680491595fefefe95d6edcb9547ed5b944bd42e922788ad8d01b4408c3132688b5a067d
  | 7, 0 => 0x122291eb1193db231184775f1105c6a510e7060f0ffd77280fd0eae90fc1bf1f0fa26a3a0f9f9f670f3ad1d20f3385cf0ec84efc0e9bbe830e4917a70d69f8b30d4096dc0d3721ed0cd582ae0cd142340cbe7aec0c5937bf0c51f0e90c1a8ae60bfbc44d0b9cd77b0ae507220ac65b250a9c659f0a6e173a0a4866b60a1983df0975d7d209380fd4083b5b85080d9ecc07f001d107bbcbb2077c0398076ca8b5074f5184073101d6072f7f9a06d3d5a7056c0a580562d82e05154b0104f27c6e04efe59204bc78390488472a0469870f04597f0c04149159039d8bc802dd72760285c8da025be6850139acb000fe0bba00ddacaa00a7538a00a310ed00162e73
  | 7, 1 => 0x27658a0526bde4b6268b58172650a4c826360693261f058325b09a1425a9658c252993fe23f4142323d66c0123622185231a64bb22ee679722e70d3a22c533c922c1d5fb227764612233433e21e0260020e5525020daacc320cdd0012095c482200d1e751fd4b6831f259a1e1e61d3371e4bb9171dff30a61df713c21db1811b1cf51ab41cbc460c1cadccc41bf9dfd31ba3207c1b61e0a31b37b0251aa030a6193520121931313f17d0b1b8175808f017115e6916ff47ca16fa6d0e16db87d516d9da46165ad6cc160187df15c4d8271557faf4153e33c314c20e4a13e7346713b004451399e5af1316358c12f79db51268610c12373fbc12344f2212244500
  | 7, 2 => 0x36e9b4de369f1995362166ce3610934135d2ac5935179ab5347febe233fed9d133f4f10c33e5cd2933dee00a33acb2ed3397d085335a973e3347b6d532ca9fd232c021e83293c93d32607e9c31ddb2e431da967a31d426d330e893b330cc821c300dcf042ffdb8462ffba8bc2fce003c2fc206492fab20bf2f9746aa2f6d39432f5664592f2ce4cc2e5e87332e51cea52e2afef12e1821642e17c79a2dc2b55f2db3ecab2d9f33e42d9ef2452d964cd22d94e5da2d3c4e342cf1b2a32c9af34c2c76e7bc2bf8f9442be875e42ba205482b986fc92b6264c42b03ffa72ae324b12a9d14172a7509e229ea60202952fd6828c261c228a985ec28181b2a28124cda
  | 7, 3 => 0x49f283d14982a83a496c782f4958754d493fe19848eba98648d1af4748a074f0487a726247f5327947227eea470492d146ec3db9468b8dc14640145346163cbf4611317c45ed696145ec0c4145ae5f8e4567e38b452fd3f8449cab7f443990f34424224d440aae1c43c02be14345d1d142b550e64173eeaf413e9ec7412b806d4128b8584088dc534062af31405830e340560b373fea01423f8a34523f565a033eb9fe2e3ea5f0a53e9706b43e06d4c33da1925e3d7d44913d79f0be3c7351063c58ab683c3132a73c1464d73b6cdcb23adec9f33acbcd503a4e17793a13611739b58883392b66a43926d0fb39170b0e390a1faa3798d1393757743e37235dc3
  | 7, 4 => 0x5cbea7345c9213c65c8581a55c7b3edc5c09abb45bd7019d5bd404c65bcef71f5bc1c96e5b72c7095b5bdba75ae670115ab49b4a5ab41cee5a50481d59b2f5d35991bd9f58ff5b21580f9c8b5801c42a57896fd0578360915780e503577cac4657725e5657070c4f56d2ddef5688b657566cd1dc564a25305627727b5613d8ca55cf12405578dbed5569db4055601229551bf51d542b245f53f4d42853d69f4a53877f1852ffcd5b52f635d451b27c0b50c727dd4fe661fa4fe461ae4f9dc3754f794c924f3dc68f4f3155844f29e0d14ef101be4d5727714cbfb1264cafc42b4c350c634c1cf3cc4c1affd44b3c5c0f4b01ae4b4af6c6034a9105ab4a1cc89e
  | 7, 5 => 0x70e818fb708d871c70695d32705096566fd68da76f7281f56f32ed236f2e0c916def1a866dd00a476dc9ac696d7311ac6d3548756cd6c8606caaddd26c951aa06c73f33e6bdbbe3f6bc734426b71051d6af397156aef6af06a77f3216a7398016a28a5d769df908669840b4f68f996fa6889e07367bc2ba9679e92206770f1946754fd5866d4866a66afd5556608295f65cee4de65a07173653c908564e7d4c564a7e10a64462049643c4cfc63e0daa363c01e076351ed80630d969562ccf2c46200f11861c4ca0961b8fef3614d2556610723526101f15c60f4b70060c7496560633bfc5fc444005f80e1005ef28c9d5eb4d85a5e5e75555d81b6995d2738d7
  | 7, 6 => 0x8530b54b852666f08479f77584623d67846045eb843e0b28842f58ea842ce8478422344c83cb0ce183b3d109832e30be83085bea82bdd06b82af60f18269d182823aeeab8159c9f08114bdd580761e007f7740317f34ac6f7f16c98d7ed72b9e7e36f1407e1a41d17e09bf007de9c7417d6c15fc7d65015a7c35fc257b8fa5d27b5816147b4e07a07b3c6fc47b1716597a804b167a7bde1f7a53602b79739b3679478440784cd0287843119678276393779c153b775359f77655c9c1763e52c0760eb67b75e24ff77567283f755bd4ce74ae44da7481868373fad5ba730b2b2e7265fc27722f1a60719afeef719899b97188c43a717cb6c07168e6707159e163
  | 7, 7 => 0x9757991a973c843f963e455495a3c70c94f64d129430861d940676a0939192ca93646bf092a543ce928f374991bbdcff913e8f9f9126458f9117501e9113a2ba9105489190c31ddf9099e29590892e689085ce4d903084ac8ff1716e8faa386b8f7661298f212ce38f1e1dd48f0d1f5a8f0439188eec82708ec5d16a8e1bccad8e1b7a948df3f5888deb1aab8de12f728da15e9c8d9f7cfb8d6196138d31ab898bea85a18b02c9b08abe55c88a6c67b38a5ac23f89aeb17089a81592896d434e896c9c9e890870db8907695388f3d1a2882df26788100a5d87e64047879cb8be8706894b86cf900d868e90528676cf7185d0b2b085ab29b38561294c85325e86
  | 7, 8 => 0xa7d3d57ba7ce4ed5a7c6b0a6a7a52599a7a2f1cea7617d5ba75368dda72a5d85a70ff54ba67de588a5f6ccc6a5d5df7ba5b70c88a5b5c75aa596f8baa56db6dba5131d6fa4a9a228a46ae2b5a454e127a30438a1a2d128c4a20951b7a1af4b50a144e972a13bc272a11191f4a00a0aa4a00816c69fdbda659fa9bde39f55cc2d9ee8402f9ed902429e9ddfd89e937c8b9e57715f9dede79d9d693aad9cf576d99ceb51fa9c952b279c7ff3d09c797e4c9c7455d99c663a479c542b6c9c39a28a9c115c8e9b69b2ca9b3bcf879abd2e659a9a9c9d9a4ebfdf9a3a2cdd9a35512799eba47299e8769b98f368bc98df513a98d7655998d5e95c98d1428797acbdb1
  | 7, 9 => 0xba4f1eabba389469ba307dcfb99d2edcb98de3f4b966b376b93a8390b9012b50b8e379ffb89cf869b89c9b0fb8428aa3b82f4b4cb7ae08a2b7abe818b7a1f54db6b87180b6aefbcdb690892eb678c9cab6595b28b5f12616b5c738d6b5a40fa5b5a174f8b3de9659b398956eb38e477eb38c1e98b358ba44b3098fafb2e60a1cb2de4f3db2a1d77eb272050ab1d6f7a8b17be717b12b8a76b0bdb0bbb03607c1afc067caaf95b2a8af18598aaec2a81daeb15ffcae8a98b4ae42d19aada54cd5ac52b293ac49ce91ac39bebeac2a7b54abf99103abbbaa1babb50135ab6ca4f9ab658904aafa63baaa1f6845a9c19100a9430d46a93de178a8d35f4ba84c7657
  | 7, 10 => 0xcdd1fc9ccdb430fbcd88a925cd726d92cd679067cd0b20feccf611f9ccf54431cbfcd68ccbc0b069cb503a95caaacbaaca2b00b9c9e68fbfc9bf9d0cc994b0ecc952a32ec91f10f5c8c6c54dc8a0bafdc871f6cbc8677298c801dedfc7b6eae3c7739a62c6ebced0c639282cc61e73d1c5f95e5cc506b13dc490a242c47e605ac463f80ac45af3f8c4484cb1c439c78cc40f2df1c29cc184c26c7280c2236c9fc1e6d52bc19019f2c1816788c16ce0f6c11c134cc07bc497c03691f8bfee87bcbf9f569dbf9eb5febf9a88d3bf6ba5fcbf6134c6bf4c849dbebb03bdbdbd99c6bd57b953bd5007a4bced9093bb9d753fbb8b5491bb1bc944bb173b15bade83e6
  | 7, 11 => 0xe13cfe9de123dac1e11b01c6e10370dce0d56411e02ea024e01c9ac7dfdf8bdfdf293675df0df2f6dedfcd84de83f0e0de6f68a2dda7b50cdd1950dedd076f96dd0386cadc8ee90edc8733d7dc3ecb7bdc2f9540dc1e7956dbef145fdb8828b0db126aabdaf1cd85dade628fdad63e3adac79d07da208f12d9245769d8c97424d86c86d8d7c9d0fdd7547389d72c570dd6ddb4c2d6dac6d3d633f60ad4fca1f7d4b36f30d4a41cafd4a27a0dd4a25d6ad4740a49d3efafc2d3dcceafd2ca58bcd271b2e9d2218c4dd1f2a976d1e632a0d1b2ce4cd18c0cd1d122c901d10a9143d0ddf4f4d0590796d02833bacfa4cb5dcf1008b0ce229952ce21b05ace143b7d
  | 7, 12 => 0xf31cbe89f312f003f2c921e4f29d48ebf28e22a6f22a66b7f1e4bf45f16413b5f0f93e04f0efa983f0eb88a8f0befecff0af8180f06e3af4ef7d2877eefdf988eee682d4ee5db8d9ee5c41c7ee4b3756eda1b045ed7f06a7ed3c9defec22759aebe9a055ebbf6fd7eb7388ebeb72ee97eb5b6847eb502601eb31f22aeab87239ea8f7b63ea86bbdde96612c8e9615dc4e9310227e840a3c7e835be74e6b2ecbee63a8c42e5eb0704e5e3c7f5e5d9d306e5cf861ae5c35f4fe5947c78e519b546e4fdb768e4cb9d88e4b06ecde42b15fce3d9d697e3d1af63e316bd54e2e37376e2e25028e2c2be6be293db94e24d3f82e243d4c0e2269ec9e1ed1569e164da7c
  | 7, 13 => 0xffef333fffd52eb8ffd147e4ffa51c9effa0ef7eff6babe3ff49b02fff27f417ff002d24fefc7330fed01455feb05e48fe9edf05fe9888c1fe955d54fde618fefdcf3e09fd9364acfd5a7d4ffcef2995fc9b8cc1fc29c4fafbb805a1fbb3eaeffba17b77fb94bc70fb8547f4fb7b65c8fb762a92fb70e3a1fb48ea22fb3647f0fb1d43cffaa06856fa98be21fa82cad5f9ff19d6f9fde3c6f9a492cff95093e6f9450ecff9387697f905cab7f8b10098f76ec441f76ac41ff6a6a6fdf6560fcef5c5df46f5c232b7f5a8419df5603df3f55246cef5466ae0f4c76597f4a87c20f494a606f473714bf3e928d1f384f937f383f695f35513bef323f456
  | 8, 0 => 0x1a3c9bce1a0a904717e236e61795e897165c071915d593211527ed7e1526407d13ed5e2f13753dcd13741cbf12dcf8021203cd3d11f56dd811984aaf113370610fc3b1df0f5790440f3fa5900f3ad1d20f3808bd0f2555520f1efb710f0eb80d0e0815b50dcb36fc0d82bce40ce9471e0c773f860c61d3620c0d30c80bfe0a830a944c7d0a7084620a39349c09d68ccf09cffd8209b19a3508f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b07b290a5074f5184069910f8068a02260611f02b05dedabf053879fc04f8aa7204d9263804c063540449746d03b7b65302364b0c02211b0c012c9525011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x3d4653de3cecc7523c5a87423b7a38d33b26574a3a93fdb63a5d6d8d39b5888338e13390378e462f375cae6736b8da2f36a4a3bc367490733665029135758c3a353ad8eb351a71ab34fa3e9534b61b21346eef69343d60ba342fa7293338a5e132f7a62632ebe77731f62cad31cf51d531cd2cc22efa42272eaf12402e4d59812dc2dfc42dbc729b2d85324f2d616a342c1b908a2a709c1529c14690298a64c92946da27281f543527b71d7425b09a14254a64ef24ebbc022406283b23d66c0123ba19b023771c992337f35b22a83ace227957f720fe59dd209f67771f3737ef1e6c691a1dedaf2f1cca14431cb620801c4f9d401b5837d81b23c1681aea0a4d
  | 8, 2 => 0x5efc72495df503545d9313835d7a95f95c4f4d0e5c0969285b94ae005b642e405a718fc259e10fc759d44cdb586cdc5d5843cc14582c6ced57071c3856f6dacc55ca6f1f54e7127f547a381d53f2a6e153a138d5529774c25288adbf5169f3c25146eedb50d3f8894f47666b4ea4dd984d1f0d0a4d0926484b8bd0864979bcf2487a726248729a8747b97a1f475dbbe84732c7a14719203d4674aa7a46710d2045f21165455186bb44fac76444bce07c43ef3faf43cfec724328eb0143007ac442a96605426ce24241a7931141a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f2081f13ef803273e95daab3dd5d1c13d79f0be3d64d1663d5b3878
  | 8, 3 => 0x7b42f7367b34b1e67b0689127aa961167a7d51517a73dcc5789c2ad677cb535676f5200b76c6f065769239d875835276757c98e975799391744b2fc673f5bfea73d8428572973ea3722f1a6071ed8a39716e180b70c409cc709f29e0706ee5426ff842d26fefbffa6fe334a96fdeeb236ecbe70b6db13d6a6d9071996c3b3fd86bdfc9916aa615616a64da186a49ed7c6992b6f7696c7d4d687be4eb686b79bd67fd978d670c27f96673a3f365b7cff0658d4dec653f8376650d018564fe0ced64ea79b1640b0b2163e0daa3632cf89862fdb38362e4a82461acaf40616e6cfb615fcb71611f4c9560e2837260800df6606bdc575faa0f485f0aed525f007002
  | 8, 4 => 0x9c2db8489c0081ff9a2e810c99ef25fd99e605dd9980045f99601a5b98cdf0cd988a940b96d0746a95a5e4029510fdda94964da393ed392e92e0a5cc92b76c1d92271bc39222e77090bdf7528f07ff298e6174548dbb17a38d6196138d4cfa1f8c564a1f896c9c9e87eccaff87d44ae6879cb8be878bfb77873ff224873e452386ca8c4985e9baae85d2e5c485096e75848e7339847d64f5847427a6845f52cd84515c62838f1173835820f5834f786382d244e082bdd06b8166b8128162dfe380f867438065600a7fe33ba27fd0a08c7f3218677eb1fcf27e1a41d17df89e587ddf8e827d7af2fe7cd1c3137c5cd0ed7c5139427c35fc257ba151157b9511f5
  | 8, 5 => 0xbe46a967be447e4cbe137c31bda2c2a9bca839f7bc493651bc1bf5eebbe65413bb3c7291b8d96746b883a0bab873dd03b68da774b6074455b5f3d32ab4bc9425b398956eb30751c1b2f317fab288bb04b1c03c6db0def860b07cfb78afb0ccd5af18598aaec60e88ae42d19aada2c284ad5b52d7ad2b887facd12ef0ac905a35ac03c689ab658904ab24231eaa57ed2baa179779a9dcb0daa87d0737a854886da8249728a7d6ccb2a7b6a8d1a7b45779a787170ba6c36e48a641cd3da595d4a4a4219285a31aba40a1f93924a11191f4a08c4c90a02f27be9f9d36f59f796eda9f665d639f1e214a9ed6f20d9ea809f79e937c8b9e6b37349e2ebeaa9d99e600
  | 8, 6 => 0xda3e4308d9ce1a0cd8a178c2d85ec19bd7a55292d7202886d70629ebd6d9413cd5a17579d5785759d56e1b5dd544fd3ed4faffb6d3770f2dd3360f72d2ef6187d2cc32a8d292fa8ed14d2c02d12c9509d0a04b2cd037d80ccfa4eee7cf3c511ccf2bfc21cd2c68a3cd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb4cccc0caff024acaea6e3dcacc134fc9eba3e0c8d4d1d4c88e04d1c871ab81c7b2b977c6ff1725c6961c3bc665ab70c5d12534c5b466f5c56e85b2c4fea445c439c78cc401c7bcc3c94e1ec3b48228c319c056c28895cfc2838668c1c961a3c1a17268c174ce48c11ea7c2bffa6377bf932072bf203be4bf043721beaa9bed
  | 8, 7 => 0xfb443382fb12882dfad91c3efa8ae9a3fa15893bf98822def7965a78f76ac41ff6b1a46cf6775773f6288c93f50052a3f4d53b27f4985f28f3f7ad9df3b5d1abf3481209f2d2750bf2becd6af29d48ebf284aa95f2721ab8f23707acf1714c2bf110d2ecf0fd7c3cf0cb414af0ca0198efced22eef86a911edd61869ed4cb68ced407379ecdca221ebbf6fd7eb94363ceb629153eb3a2a73ea52f08fe9c11186e7919837e7484ecae6c5ad87e682d354e5b9d19ce5947c78e4f1973be42de242e2b31bb3e2699555e1daa23be18cd7c5e11b01c6e079795be052c65fdf752a01ddcd7784ddcd5c28dd4e61d9dcae7700dbe4cf51db22e5a3dac79d07da4257a3
  | 8, 8 => 0xff4ee851ff1600c5fdcbb131fdae81a5fbb07c3ffb7f6cb6
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x508080000000004000012820200000121000000000001b7058054c01888c02a60000154c42000019062100000d810480400001882005c36015300003006210000000350404000a9284000046015200002284a100800c4100800006c02a4000000114101000b00a9000000000000800c098840200434c4200002286a100a5118054c00008c18840094360153008e02a4a18025058054c01b80a9286005c05494300
  | 1 => 0x188091000001531080000002002000000080103001886010000000008400000b18840000311002000018a62100000c435080000620144000000094100001884a100000c400880000000822020000014101000002008000000018400000002a200000000e100000000b080000c4038800000001c2020000012101000000108080000058404000000c202000000a100000002a08080000310404000000000000000c0100
  | 2 => 0x68c4200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x203860614184020c0800400080
  | 6, 0 => 0x142c59114287881a3480f1a34510142880f1e3868c142848a162c509
  | 6, 1 => 0x2028894140450a2028510223878d1430990143450b242800a2040510
  | 6, 2 => 0x1a2c509302818a0e1c597164048a1424b0a1e2070a225858f1438a8a
  | 6, 3 => 0x3450b1228b0a362899a143450d166470a
  | 7, 0 => 0x14a139e4c5528a3c7920a142919e447909e146d0a14280f9e3c28e9c
  | 7, 1 => 0x143050a14acf0a2480f0c146d50a14a450a3c7451f2a790a13698522
  | 7, 2 => 0x56b8d8a46b4f0a4a28f9b149860a42b0522382931d3c2919e3cb0f0a
  | 7, 3 => 0x3c9c50a148908a362909e14b8eb262b05263cc0f0a2a28eaf362919c
  | 7, 4 => 0x269cf9e1428d9e66285261484523148942d14985213e74f225eb110a
  | 7, 5 => 0x3c48d8a147949b1478e8a1628f125ac10a518b4e21142881b1479a31
  | 7, 6 => 0x389930a6e6ce9f14885215054f23142971d20d989e3cd4f0a14a4f0a
  | 7, 7 => 0x1494d92149932342753a56828a952ae0a921428f154c5508a146c51e
  | 7, 8 => 0x362c9214c30f254228da114d0ea242a4da1726d4ac14550b03e28a9e
  | 7, 9 => 0x14c450e5c845295628f8a448890a527851b14285273a6cf0b60a0525
  | 7, 10 => 0x145548a3c2853a145461e5c28f1e36b050d36292a6607851b2a7851e
  | 7, 11 => 0x3699d0a68c051550d053b607928a142852874b50a124b4d9b3c78521
  | 7, 12 => 0x6890f1d506d80a482940a423092614d050a1428517527850a147908a
  | 7, 13 => 0x1654e8a3c34dbd3c4920d16853951490f1c4a8509e14797bc1489091
  | 7, 14 => 0x422850c5228f1b142851e1478f1b3c285293cf529e1490f8a4ce9429
  | 7, 15 => 0x14885154294f3d145450a147942b3679a0a3c28f9e242912b4278dbd
  | 7, 16 => 0x3c3179e1490f237cac50a143130a482851b5028f0c5279a0a2ac101e
  | 7, 17 => 0x42291283a2861d14745104c2949e14bd20a242853460e8f211494523
  | 7, 18 => 0x507dfab74286a51480f2718290a150bc5341428d953c297b44229ea1
  | 7, 19 => 0x148559e3c6d80a3aa140a14e852414285292aa50a1402509d3c2860d
  | 7, 20 => 0x7a7d41e14d051536b4f0a429cf1b3c785225e2850b1429126142900c
  | 7, 21 => 0x367850a5648f0b4478f127a29130146c80b3698810148451c1429a23
  | 7, 22 => 0x1478d9e442970a2af54225e5960a2454aa2147441b148170a1429724
  | 7, 23 => 0x14a508962715b414b450a14acdad3e6c51e427960a3cbc53d3c993af
  | 7, 24 => 0x5aa490a3a28f1d182850a1454aad14945255678d8a142911e14291ac
  | 7, 25 => 0x3629321387c52f4c7971d3e2878a147852742285304078d8d3c297a1
  | 7, 26 => 0x3c9ce234c28f1b14b850a5240f2c1a34e8a447c8303e70f0a3a28521
  | 7, 27 => 0x2942d3c84f1b14b0f9b14285403c88f273c55034148451b147851e
  | 8, 0 => 0x42f5d1b3c6cf21428508a3cd0f293e7851e4284521148508a3878f25
  | 8, 1 => 0x6054aa11479a21627959e14845213c2909e3c28f29148450a4c7909c
  | 8, 2 => 0x42790bd3ca149e14790a150792a1422908a14bd21e3c28f0a4c2851e
  | 8, 3 => 0x4284f0a249451e7484f3a3c7959e3c78f0a14851213c790223c8451e
  | 8, 4 => 0x42a108a42b90a13c2851e5ed108a3c6da2142294a11484f0a3c7980a
  | 8, 5 => 0x3c74f153cf4ea53cf451e587908a3c80fb03c5570a528520a482929e
  | 8, 6 => 0x147861e147cf0a147cf0a4e7959e6084f273cacf2d36a4f1e3c28f28
  | 8, 7 => 0x3cb0f0a422959e388909e14b90a13cbcf0a74790af508451e146cf0a
  | 8, 8 => 0x3c84a8a1478f2d3c8112d148502158790a84c84f1e3c85334748451e
  | 8, 9 => 0x42290a2387850a147909e7a850a4147938a3c84f1e3c785243c85a21
  | 8, 10 => 0x3e7978a42b15a64e7852c142850a5c7971e3a290bd14845213c28f2b
  | 8, 11 => 0x4a28f1d3c290251484f0a14bc51e42b4f213cb511b3c7909e3c7850a
  | 8, 12 => 0x4e7851e1478e154280f1c14790a13ca451d3c84f26528908a427851e
  | 8, 13 => 0x4a78f216028f1e4228e303c84f1e4279121147980a3e7909e3c2909e
  | 8, 14 => 0x4278f2d2a74f0a5ce8f213e5531e50b139e422941e42790ae3c90f1d
  | 8, 15 => 0x3c750a1428519e3eb4f213c28f1e429d0a13c79a0a3c285211454f2c
  | 8, 16 => 0x108a42910a6
  | 9, 0 => 0x214284f213c78f1e4284f1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 112 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_944 : ∀ i, 944 ≤ i → i < 946 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 944 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 946 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944))))))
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
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2213 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 2208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2213 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)) (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360))))) (range_split (range_split (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 (range_split z7_1488 z7_1504)))) (range_split (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 (range_split z7_1632 z7_1648)))))) (range_split (range_split (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776))) (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 (range_split z7_1904 z7_1920))))) (range_split (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984)) (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064)))) (range_split (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 z7_2128)) (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208))))))))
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
private theorem z8_976 : ∀ i, 976 ≤ i → i < 980 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 976 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 980 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480))))) (range_split (range_split (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592))) (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720)))) (range_split (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))) (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912)) (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 51 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 51 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340266785988488630725296669439482134528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112542__k11_aux

theorem PEqualNP.Outside.V_meta_112542__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266785988488630725296669439482134528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266785988488630725296669439482134528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112542__k11_aux.upper, PEqualNP.Outside.V_meta_112542__k11_aux.lower⟩
