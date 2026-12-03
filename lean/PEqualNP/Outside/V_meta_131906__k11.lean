import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131906__k11_aux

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

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x55005500aa00aa0055005500aa00aa0055005500aa00aa0055005500aa00aa00
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfac02a00fac02a00fac02a00fac02a00fac02a00fac02a00fac02a00fac02a00
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x150015002a002a00150015002a002a00150015002a002a00150015002a002a00
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x55005500fa00aa0055005500fa00aa0055005500fa00aa0055005500fa00aa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffc03f00f0c00000ffc03f00f0c00000ffc03f00f0c00000ffc03f00f0c00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x55401500fac02a0055401500fac02a0055401500fac02a0055401500fac02a00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(1, 9), (8, 9), (8, 40), (41, 9), (32, 40), (41, 40)]
def r1sG : List Nat := [1, 8, 8, 41, 32, 41]
def r2sG : List Nat := [9, 9, 40, 9, 40, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [45256758855945]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5b00c46d
  | 3, 0 => 0x9a38feac80d00bcb4435cab70f3f1529
  | 4, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101c0c000000000300000003c0000000c020200000202c00000000020000000200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0xaf1d68ea86ca3
  | 4, 0, 0 => 0x15a3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x16e11ba9a28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34d00fcbd0b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 5 := S_41.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (5, 13), (6, 22), (7, 23), (8, 9), (10, 11), (15, 11), (12, 13), (12, 28), (15, 13), (14, 30), (15, 31), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (20, 28), (21, 23), (21, 29), (24, 25), (24, 28), (26, 27), (26, 30)]
def r1sG : List Nat := [1, 3, 5, 6, 7, 8, 10, 15, 12, 12, 15, 14, 15, 17, 18, 19, 19, 20, 20, 21, 21, 24, 24, 26, 26]
def r2sG : List Nat := [9, 11, 13, 22, 23, 9, 11, 11, 13, 28, 13, 30, 31, 25, 22, 23, 27, 22, 28, 23, 29, 25, 28, 27, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [16557351176457]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeefe455e
  | 5, 0 => 0xea902df2d7376358b41bdfa392b4184b922f5a4b599be9b2338dc3b71f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f0f0f0cccccccc55555555ff00ff00f0f00000c0c0c0c0aaaaaaaa
  | 0, 1 => 0xff00ff0000ffff33333333aa00aa000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x7650c57361053650b57360a5736595735085362505736505736545
  | 6, 0, 0 => 0x736505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000787e7303b9b5e64b68f00ff0078000000393019b497
  | 0, 1 => 0x1fe01f000fff9f88c94002901e1e063
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffd0c57b7c7317b1b5464a08fa9ff3d7b686215b030b9b5f7
  | 0, 1 => 0xac0180002f39d09c95626bcea120e3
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 13, 15), (0xf0f00000f0f0, 11, 15)] (by decide +kernel) (by decide +kernel) low_41

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 24, 28), (0x3333000033330000, 12, 28)] (by decide +kernel) (by decide +kernel) low_41

def isoMv_62 : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (5, 13), (6, 22), (7, 23), (8, 9), (8, 40), (41, 9), (10, 11), (10, 42), (15, 11), (43, 11), (12, 13), (12, 28), (12, 44), (15, 13), (45, 13), (14, 30), (15, 31), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (20, 28), (21, 23), (21, 29), (55, 23), (24, 25), (24, 28), (24, 56), (57, 25), (26, 27), (26, 30), (26, 58), (59, 27), (61, 29), (63, 31), (32, 40), (34, 42), (36, 44), (38, 54), (41, 40), (43, 42), (46, 42), (45, 44), (46, 44), (46, 62), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60), (55, 54), (57, 56), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [1, 3, 5, 6, 7, 8, 8, 41, 10, 10, 15, 43, 12, 12, 12, 15, 45, 14, 15, 17, 18, 19, 19, 20, 20, 21, 21, 55, 24, 24, 24, 57, 26, 26, 26, 59, 61, 63, 32, 34, 36, 38, 41, 43, 46, 45, 46, 46, 48, 50, 50, 52, 52, 55, 57, 59, 61, 63]
def r2sG : List Nat := [9, 11, 13, 22, 23, 9, 40, 9, 11, 42, 11, 11, 13, 28, 44, 13, 13, 30, 31, 25, 22, 23, 27, 22, 28, 23, 29, 23, 25, 28, 56, 25, 27, 30, 58, 27, 29, 31, 40, 42, 44, 54, 40, 42, 42, 44, 44, 62, 56, 54, 58, 54, 60, 54, 56, 58, 60, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540873046281]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 7
  | 5 => 262
  | 6 => 1886
  | 7 => 2194
  | 8 => 518
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xda23f45a6e9aee646050dcd25728f22b56be69b85291af93462cbece
  | 5, 0 => 0x2a1838b729cadffb295f665924ffdc1324c6d5b1248946cc2483c8072307b352222442962219405e21c4909a20db1c462084cad91f93bc841ddc1f991c3aba221bdd5dfa1b8f412f1a48084919fa02dd19cadf8d19a0850c191462f518452c791837a753181a66fa17a0eed7157e8fac14ff0af4139dfaeb136e547f130c58aa12eab93b11356cd5112304ef10b79e88100ac09a0fdd98590ed8b3a20e257eff0e1e60c70db8668c0d19546c0b5bc3a90a4a23b00a067dba098e24d8090f3144090a335707980506078d9ecd06d8a07a058333ab05303f83047deadf044f016002a18f58025e07f201743c1100b6dcf00092b55b005ebfa900306e9e00074f49
  | 5, 1 => 0x541a945b536d2b22531f1e5e527c6db05093ddba5045d2de4fcd36644f8c2c704e25f1cb4d0a31ce4cb84fab4b35797d4a7551144a6a53ec4a3d80ca49c953b748f935cd483d6ebc47f0a26044f68966449e0c03442f2de843df1a6243c4a575437491ef43517ee7433fff0542fa1f724175cd14409da1df409b82bd40076acf4007662c3f97eb503f068b733d49f3e03cccd6e939c9391c3905a59938e11d7e3781bc8d3653fa71363bf96f360b219d35e84da535e2633933de83b833de69fe3332fa8b32f6dd6732c7911632c072de32b9ee453253886e3251712b316c26b83060ca77303262a23006aa042fc453912ef5bd292e4e0a212b3ba56e2aad51d5
  | 5, 2 => 0x97bcd53096f68b7f95c42d7795bc905193fd498b92e0a8029275f31a90dfb22c90a7a645909df04a8fdfd4008dcfb4d98d7e8b5e8d2d80a78c1450588b6e89908a2143748923e43588ca160c874f218186eef35e86e4990e86a48fae85b4c7d983d2a049827df2a1827bfb6481b7ec10816ac4147ff64e4a7d1b08a47985c21c7908f2ad76bc14437574129e7442111f72d05ad8722a7ffc6fdda1926f5b37746e346c896dd72e456d2b10e46c9aae456bd02d786bb94ecb6ba907ea6981db0d68644a28685d2bf06796326f61c33fba618ef52c614c408a60fbe92160a6b59e5ea7cd065d9777545d869bf75d5f822b5bced98a5a5a3f645773008d55ed35e9
  | 5, 3 => 0xf900fd28f818fa1af732fd64f4a03e1cefc672a5efb1d8ceef5f59b1ef56448cedf98417ec9c0c63e74ed46ee57f9d5ce3cb6eeee19687cade1f5a45de116b72dc546c1dd9f8debcd80d16d3d3951f41d36206bad33d1f1ed07a42eecf6ee433cf00ca5dcd97f85ecb832ac8c69c511dc557d74fc3a997d7bcb09046bc9f48ecbbcfc16cbac53f52ba81995cba5988baba526a82b97f82a3b97eb479b9719ba3b92ac936b9142c06b52ecc91b31d952ab09ceb84ad7c7b71ac77a396abf8166ca9d8f3aaa9ab3802a8efa5e0a87aa2d2a70dc752a2cb5357a2405433a16214d59d332b309ca2a0289c8c97549c6daee39bbc98a599fe2ca4996151309892f602
  | 5, 4 => 0xfe86eb65fd7b8f24fd772e47fc0e1abcfbf251cafad7166f
  | 6, 0 => 0x5e3b18a05d362fd05c60fce05be6d7b05abae5905a343f4058efa4405811e35057f843b0569b6cd054b683605240b2b0520815c051d3f5a0511df97050bc4b6050421f304f391bd04e976a704dff77c04ddfc3904d2e26904cd2bd404c94bc7049616810491d8d904862c43046d8420046c49c70452b3e703f7506303e20edc03be58ea03ad8f2503a73cdd03809e97036b40310339f103032eadd302ec2e1d02e41be102ace19e029307650284cb69027999d6026658c80251a63a0234b7e302167cfd0216052d01ebc1a401e4d58601da566301764b6d01535e96013ed8590135d4c90114a541010b20bc01057eac00a436a8008274a1004d0848001ea236
  | 6, 1 => 0xb7f77a60b5d533b0b19805c0b0d3fb50ae832ab0ae25b560ad01fd40ac72bfb0aa75dd00a8a575f0a6987ad0a504dce0a4ff5110a1f0e120a00b15109bb88cd09a0ecc40998b8a50988e31c0981581a094b513f0940f5df093b0d160905f98a08f0e25908d4889708c0b91008b70c27089c6183089a88fc08957cec0862f0a20855ea420852bdfb084545cd0820bb8c0813f00c07f136fb07f0225e07dcb09707b87c1307b3494c07b0383a07af25e107a3c38f079afa0c07947bff07132aa3070a986b06d11b4a06cfc26006c0b9ea06bfa2ea06b470c406af40e20698dbae06845f9e068107c406486f740644feb80640447105feedfe05ee48ad05e5cad6
  | 6, 2 => 0x11044ef211005d5b1092b65c108d4f5a10659e8910627617105f25bd0fdab06c0fd984990fc78b5f0f5e940c0f3b0ea80f33e8070f2a5a410f1f7c1b0f1ce75c0f16fbe00f0dbd8e0efb19ba0eec0e140ee5caa30edcd2170ecacc570ebbd93f0ea9d3940e947e180e91fb700e8b39ad0e8b39710e8442f00e6a7dd80e53d9420e46b83d0e45899b0e447a080e4070f00e2e63e80e1fbba80e0d53560dfd8cb80dfd5b6f0df1d2da0de158030ddacc940da90eb10d8ca62f0d4bbc5a0d35558b0d14a3f00cedee710ccf336d0cc68ed90cc356d40c9115820c5cf52a0c56a6360c3754350c36acd90c1d21610c13e2df0bfa044e0be954ce0bd8935f0bc86a02
  | 6, 3 => 0x170f5a9c170e58db16fd45ba16eb41f416bcad8516b8ea8816afd78c16949a7b168cc5951689989d165c84271653377e164eb5121634c5b0161caf0315ced21415c7b3dc15aa670a159c35da155971a21530692514f7da0614b18ab514a67d15149a2d72147801791475c05b14374e1a1416d664140c914813f19e4413c951c413bdca4a1372fa3b1368dc0e13585682131fa17213098bfe130564db12f2add212e444e812da711112cdc35e12c0b32a12b4884212a849431292449512897df9127d24e5126348211207fa85120617d01200d47811cd116e11c012c411b6044a11a727ef1193ade3118f8289117570961172cc631147f824113f6f031129450c
  | 6, 4 => 0x1ddba19e1dd7da3c1dc0870f1d8bfd131d87c6b61d8748ce1cac96b41c9ebf061c88d16b1c8559c51c767c7e1c6a151b1c4ae5821bee61d81bc0d1851b808b841b7df9ea1b78a0231b64928a1b5d4a2e1b20ca041af9a8fd1ae02aee1ac177701abfa79d1a7dd5321a472ca61a32675219eda01719e3550419c9a45d19c92bec19a1836e199639101982d94f197bbb17197994b5195a2c63192f02f2190397c818fbf9bc18c9990d18a80613189f0844189245621881a97d1881a41a187ccc661841e12b183de5211823078518052e2b17f1cda517e109ea17d3b92517c8bd8617c27d1317b38d9217981a83178ce6b8178afbb01785d8e6177503c4174de19a
  | 6, 5 => 0x244586e8243fadee2437e4c4242c207d240f061523f2c9df23e9890d23e149fd23a02df02379b06623697db3235a362e23115d5a2310b591230bb6f4230a22a822f31cef22ef125322e89ef622c149d422780d922277a4e0225289a2224f2f6a224d2a90223d51c92200ef0921e705ae21ba20ec219e71c4218cc0c9218aa2aa218714552183b69821730239216bc1b521539d9021233e0a20cd20a920a8b5c72071e3aa2052703a203aa5572020b16420176d131feca1fb1fe33b251fd808241fd6d2d91fb0eb3c1f81efaa1f7bdf641f7ad1721f75ab3e1f57ace81f406fe91e97e9641e90d13c1e8beb751e5c3c771e50959d1e4fc6e91dfe179b1de1eead
  | 6, 6 => 0x2a502f9d2a4455802a2c78b52a01fef029d4632f29d312a629ab3b8929a88e9e29941b0a297bdf5029758452295b0bcf293573ff2931eb7629272c7e28f2136b28eb957e28b9b6fd28a34af82896baef284a66c8284a01e52845a56e2843cda4283018df28078ae027e3e63827d5427827ad999d27ac3de2279cdb15279c8c56279af04c276569d1273fadf127201cba26cf74d926bd8b342684cc80265be47f2643001d26377b992613468f25fd237b25eddb2e25e7593b25ce7eeb25b02a78259ace882598acac2569fa36256509002519fb2e24fb25fa24e75b6224c6d5b124c66d7224bc99d524a4ce37249fb31e2487f84a2477a27c24708444245ffdaa
  | 6, 7 => 0x3192219f3174667231568cab3154343a30dd0c4630cebe9030ce789c30b8e4b1308de9b53064b44430569df430463ac23037a056302d7e9f3004ab2d30005b2f2fdfd67c2fdea12b2fb68c8a2fb047a92f83bc0e2ecc0a5a2e8937dd2e7c08d12e6d048c2e5fd63a2e3c76272e165aec2dd7f2fe2dc71d6b2da1be7a2d8464b92d49c1372d3b4f272d34413f2d1da4e12d0da68c2cfb646b2cccb15f2ca62ecf2c976c662c840d8f2c73d4a82c678b8d2c41c5342c3620332c3272e62c25b99b2c0f233d2c0cc7302c05c7d32bda9c032bd6c4752bbfd7982bb53cba2b93a1a12b89cfd92af5f15a2af39d242aefde142ae399592adaf2902aa0c8b42a9bcaec
  | 6, 8 => 0x37b9e3d537ab815437a5df4637a0107237857701375fb4b0375eeb7f373a92ab37305710371ca959370fd0f1370aa5d836e6e94036c1d9fc36bd3b0736a08957362ee95435ff718a35c681f435a3b867358e9f6a357323653569a8f33543aa79352e08f9352d582e3515705134f1dd6b34e1a59f347530b6343a333d3426fcd53422630c3403bd1c33f9dad133f2a3d333ea1fb733d3b30d33ca5a9633733214335880203356ff603356d9fd333b75c4332030ae3301ffef32e3d99c32e1769432d1819c32c7beae32a2513032773118327102aa325f0814324e352e3243810f323d321b3239220332282f923227e1a031e5f8b831e0d3be31a447c0319a6b67
  | 6, 9 => 0x3ee9a8a93ee2adfe3e8d20573e78d1473e68145a3e4db4e93e4bae553e44901d3e38c24c3e2471063e2173f53e198fab3e01d2173debad193d9a19773d6c64cb3d6c27f73d4c0e9b3cfbfb153cf1e6c23c9cca3f3c7024823c50ded13c4ea10a3c2e18ea3c1b51953ba4b7db3b9122773b81ddb93b5d5e933afe67e53ae2db583ad7ca503ad267143ac934123a8c42c23a2cad103a154e3e39fbe5b939e0227339c4f0ab39be8b6839afdda9398c2968397af26a3953832a3942bd9b3916868b3910e61f39062d5738f555e838f4145e38f2aa1538eac79238db943138ccbc9e38b9946a38b5338d38b01f40389c6abc37ce69f337ca3d2337bf032337be345c
  | 6, 10 => 0x4561867f454edfa0450c8c7344f2ae5344f0dd2e44963f0644793c4a44730d3c445a79c1443c0db3442b14554428124044091cd043b82a724367f16f4349426a433288004330b99b432d3dad43222bcc4320c758430cc6d742e9ddf642df880f42df35cc42dcb9c742d219aa42a3fec4427b231742540e5f42304024422a0afd421df47342102a7141de35eb41d57a1041be10ca4194ae6a41646d934148009640de93e540b79ec340a8035540a6338240751c93403e7d3c40375f044030eff040255a1b4000f1d93fdb64383fd546953fbbf0253f880f533f72ac503f66abdb3f5d88ff3f4917fe3f4436e83f3672613f35f40d3f350ded3f2e3fd53efee2f8
  | 6, 11 => 0x4b79683e4b64fa7e4b5df53d4b435d6a4b0e0e264b01bf804b0087134ae3e87f4ad2e2dc4acd3f854ac4b5bb4a93f3674a8cd7b44a7b34264a5710294a4250f04a3cc42e4a2032334a16821049f591fa49f10ee349d1ee22496384454960380a495c660d4956d78749503fd24932746c492ccb244906c401490454d248f66bd248d94e2f488c171f487d7995487a141b485fc47e485e9977483d32f3483a2b41482d9d9b4813855647fcf38f47f7609947e6ce7e476d7d70476a427d47607b21472bb870471cddee471743fc4710679b46e5d8dd46e59602469725f4467c8165467ba4164666dc82463dcc6b46379ab74621313c45a4bf0245872cc54583fb93
  | 6, 12 => 0x5261800b5253ab1e521c34f351ee10d451a43689516d359c5134b68f511c2a4c511974ae5115ad4b511076d250bf6a8650759be1506f5700506e0d955035f2eb502684de50243ef04ffb5b224fb9ebda4f86e31a4f3b05f74f0bc26f4ed907004ed5b7814ed4bbee4ec97b774ead36f04e89d6dd4e7ffdb84e7d46d44e7967f14e751b364e67c3e24e560d574e5419404e527c474e307b884e0268c14dfa5e7e4dacf15b4d9425824d5d39734d5cddd54d507f7a4d3bf93d4d30ef004d1ae56d4cd1cf914cce32944cb225ec4c8d21024c7cd5a34c7179304c60e9784c4a52e24c41a6d74c160e9c4c12ea214c0e9f594bfdd2364be3af604bc4988a4bae08c3
  | 6, 13 => 0x5977deab59727bf1596f3a395950d67c59480505593d65e258af43a758a6f01b588361bd5877cc2f5875c52458657fd4585f3021584471c258224c38580e54ad57f8d81857b205ab577c26dd5778ad845766960f575d5f3b57530fc35744fe5456f7321c56f6006a56f3a16356cf0087567519e056544c075651204e5645bdba55fa43c355d2fdbb55c6626155beb0df55a4b67b559e0da85599b423556e4fce55403c1d55260b695504909a54b9374754af762254ab23f154aa8bb0549e9636549c6e2c547f9725545b106b5459c700544acf9153fae092539594d8537e2ca653749bdc5371a5d053418ff25336ec665306ce3852f77bda528a924a528a3897
  | 6, 14 => 0x62233f40621aae0e620f2102620c673561e8163261e0931961bc341e6191487361881e426168699e6151f5cc60c00130602cd95a6028eb6f5ff0030a5fea82e75fe189d25fddfabc5fd696955fba92f55f8cc7f05f86830f5f7ccf035f5e68f75f4084845f16149a5f0ef6625f0507f35ee095d65edec28d5ed3ceec5e96ab255e5613e45e323d0d5de4cfb25da58f085d94bc2c5d6ce3095d4321745d2005fc5d118a8d5c88eef05c6173315c60946f5c2c8ca65c28693b5be98ca65be55ea35bb921cd5b61d4c45b59af4a5b56bf765b3ec92e5b0e8ec95ac99c475a9eadf05a270d145a23ca8d5a1fdeab5a1563a659d8ef5459c379d059a0ea02598595af
  | 6, 15 => 0x68a6c01f688a8aa9687bed51686512ff683b2fb5681e1292681946b367f8125467e8961567c4c1d067a7ebe367903e56677ff1436753a66d673fcfd46735c6b7671006a566cf03ad66b8013266829e12667a29c76649a3db663150f3662236cb660f2e6a660e7cfb660e732765d15c4965bf1ae465b5df7f65a62a1965875930651bf4d3651a29e5651076b06509587864ee592e649e8dcf6484e327647b1e3564415aa36409128863dbc84663d49bfd63c25000639bc91e637ad5b363723c7a634958516335901e632c3def632aec02631d465c631d0cbd62edc06c62e877a962e6a23462c70fff6298ff026295e48e62835624627a4e5b6279b7c462367d60
  | 6, 16 => 0x70ae43e9703d987a700e6f156fd72d3f6fcaca4c6fa373246f9f37f76f96ece26f842e5e6f756eea6eff9f2f6ee795a06e71ffab6e70ffd16e48eb806e4650636de298916dcd5a636dac36016da625b26d6d79b36d430a7f6d3e5f306d3a36bf6d0511086cfc8a076ccc21e76cba8fa66c6364ca6c54f3cf6c51df0f6c390d6c6c3097206c206d8e6c1611e16bd836016bc74b166bb37e8c6baff4a66b92b4bb6b90a26c6b3a82126b3a091b6b363c9c6b236f526b02de486b0258d76afbc0106af8dbcc6a89750b6a67c4186a27cf286a1804276a00bbf569f364c969ba6c4769755c61694e7d5469167c386913d08c690cb2546905e35069012c6d68bf391f
  | 6, 17 => 0x78b8094e78ab3e6c787144f178567f647837a6ef7805b84777f76d4777f1b3b877dafc5a77d451fa77cd9bff778e461e775a26d6772c4aae77277f3177048a8976fe204676bc1443765ddb49763ba30b762a1ff275c5a40975be85d175be497f759fd5b8756d6eff753dddf174f362f374efec3174ebe35174c43b5974b8a4bb74b6a3477483f4c87463ceb9745de8047424977c73f67b3373c03b2c73b7c83a73ac1d0c7382a64d737a3b457377ae3d7326169f72f8872572bb039672b70ee872b2f52d72909ac2726af010725db91672240ba97223e22e71cb80d671c2e7b0718f610d71818d00716ae9d07148f13d712e75f0712314d970e3b8ee70c970a8
  | 6, 18 => 0x8103854880c3f29e8098d207809320e7806c0234803a21007fdd35467fdc11497fd894857fc899677fc73f2c7fa7a77a7fa1fa1f7f7c2ed77f5268a97f36eb3d7f32b1a87e907c707e553f427e4480867e136a417e114c507de5ede97dadddbf7d848ade7d43eb207d3061247d17f6007ce8aad87ce6de657ce60fbd7cb76e307c96d3767c62b1347c0428bc7bf9c8e47bd988037bab90ee7ba472b67b96cce47b833c147b6841767b62183b7b57ef157b382aa77b1ffd657ad5f0967ab891c47aa95e907a9c00da7a9b806a7a89dc4d7a84c71b7a4fa5b37a275c7679e8bcbd79c919c079a3f193796c4fd57950fe58793d9af2793631d27908f2ad78c7e131
  | 6, 19 => 0x8958c85f89371b3389257d468918a32488e6a5588883deff887512ce8833cb7987ee663987e6a6cc87cdff5387a2c003879a47b08769221687578cb887559e61874bd08e8748eabf8722d042870561e88704686186b454db86ae794c86a9df83869704918690ce77867827048664b17a8613653f85c93f8e85c3222b85ad9ee885a680b0859b468d859931bf8572d040856d358c8564e903855be4d8852ce9b984faebed84cafd8684c331938467c5d5843b94a5842f87e083fcc73c83def22283acb3b68391617b8353dadf83454db48314d47182f8167282d6416382c2cc0e82a5150c82592321820ef52081cbf54481cbea8881c01c1281623dc881498adf
  | 6, 20 => 0x91444c5491405e29913e367c9122187791157b7590f0d64590dd8df890dba4f690d5fe9890cce4f490894e8e907050959068c084900f74bb8ff4e8468fd18f148f661c798f468ff08f411d858f3348528f2ffa998ef67c6a8edfc1a38ecdfc5c8eaf8e868ea2ce0c8e8d4c048e75cca18e6279368e40ed758e3b1e098e0462e98df967968dde5a208dbda6aa8daccb4d8d9495508d9167bc8d85b1818d799e6b8d60697d8d527d118d4481ca8d22d49e8cfe588f8cdd263f8c06eae48be3a7a38b924ab28b7bf35e8b70d0088b1ce7288aefe97e8ae0e5088ad52ae78a9ad3278a806eba8a407ae78a3966ed89e9536789d6a26a89c6fe5989c0387989a8dbe5
  | 6, 21 => 0x9bc0ffc19ba7f60c9b90a8b79b82c83b9b20fe3f9afad3b29aec925e9ab18c479a9105db9a82b72e99f8767799d77edb99d297d499b34d3899afe6e299a88893997ddf53996d9f319911135798fe522998f73d2598a9bcbf987deffc9860e3eb98602fb6985a8fe997dc317d97cb178a97634747975175b5971b8f6f96b173bf9693a476966ff509962c929495bdb92495bbad7295aa2c30958f531395664a47951d2047951b8a8d94ed77f294d2a75894cb6b979492369193df5e1f93d20178938188c49378f8af930c7e2692bdeb5892b44ca292a63bc9929c951492704ad7925819f2924e32a19241c6b0920f8bca91e05a59918dfbef91726fe09154020a
  | 6, 22 => 0xa63104f3a62adebea5e0f16da5a9458ea4f6a067a4e849a5a4bf80aea4b3c504a49dbf7da4922c4da4372756a430084fa401a1e6a374f644a365ebbaa347e641a3474f5aa3110985a2ff3740a2f705dea2f68a2ea2cc9ba2a277a927a265ca66a23f2553a235084ea20d68dca1c123b6a192b3d2a104c34ba10046d4a0a672e2a08e5993a07e25bea05c2bdfa049548da023d0e79fdc09979fd67d139fb74a5f9f77c6209ed75ce79eb323669e8c19fc9e8befbc9e776c519e6b2bd79e5a9bdf9de9e60f9ddef9869dce12399da327419d5313bb9d1964779ce590ba9cca53309cc946719cc0dd9b9ca47d3d9ca2a0289c7d0e719c3aa98a9bcf37409bcb90f4
  | 6, 23 => 0xb347345eb31754c7b30b4c0eb2a29099b2a22abab25e130cb25120b8b20dff86b1f6f8e1b1eeed33b1e08eb4b174b07bb1162cd1b0dd80d2b08a5a4fb0833c17b072e143b05a653eafee46caafe658d9afb154e8af1c043daedc99ecaec38d3fae8c8666addaf842adda30f1adc1a692adbd9523adb94f10ad4137faad25f62bad135862acc903c0acbd7326ac9302fdac8f6325ac6283d4ac61385fac4f2198abb65beaaba47270ab9de5a5ab93e6d6ab87ff3eab72b029ab5058daaac3ad8caaba4c21aa993cbaaa95e9fca9f1b376a9ebf5aca9b6cc03a9abf172a96f9791a92f2203a9267b3aa8df8797a8714ad1a719f2f5a6f3ce51a6e24399a6babad3
  | 6, 24 => 0xbe0daaa7bdfaea4bbdcd3f19bdb728b6bd807eabbd47500fbcb001b2bc97ffa4bc07061abbd06dffbbc0b751bbb6f294bb94721cbb75def8bb6bd1d7baeea8e0bad4ebd2ba856b7dba7d2fe8ba7496a2ba1ffa58b9e726bfb95b96a4b9497f0db9305593b8f453eab8c0616fb8b66443b8598b1eb7d696e0b7bb4df2b7b4f8c7b7b2c2e4b764b3d7b71522b4b6cabf04b6c38b16b6ae7049b6a50b89b69a2edeb63fe6efb5e0a4acb5db742bb5daf72fb5c45a7db5b5179ab5b08e5bb59412c8b58e712eb5882a63b527a96ab50d1e94b4df8a34b4d4a804b4366a39b3f8cf9fb3da0035b3b0e413b3ae0562b3a28cdab374d94fb358be35b3527954b35078f8
  | 6, 25 => 0xcb999244cb52eaeccb259602cb150d8ecaf7ab47cadf9de1cad5827ccad0fe79ca880a88ca66950eca498901ca2e42eeca2724b6ca245bfaca1db9c0c9ff1029c9ae47e3c9a94d91c987bec5c9878086c92321b5c8ef38a4c84f1c3cc81b53d8c72507ffc71cbad5c70f4830c6ff1a79c6f00df2c6ca2459c6af06f3c67eeb72c67c197cc64d073cc5bd9426c5571508c537684ac536e015c5135290c511bb92c510dc7bc4eb2033c4d53eaec4b14e40c3c9a49cc3a32384c3a202d8c32297aac2fc77ecc2ebe65ec2aafafdc248565fc238f67ac0ff66c8c0fd8f54c09b5afec06b5862c0673a37c00b4fabbfcc3a84bf10a58fbec0a53dbeaa2c86be17eb3e
  | 6, 26 => 0xd9a24820d95a65a3d915d536d911d691d8db0ba6d8bfba59d8a0d228d8909af3d8713076d8243b70d7f54807d7ed8b4bd7a2492dd6fa9debd60e3e56d5e564d8d588127ad5418914d537fef4d534f949d5261d26d4eb9dbed4a4e188d40578d2d382d0fad2ec7d08d2e1d30bd2d87011d2a34f71d285d919d2668389d252cde5d19dd96bd188442bd14c4589d0ffe453d0f090b9d0d61af4d0d1aaabd09f33c8d0819725d067bd9dd008d7eccf9e481dcf8cea19cf6ee433cf06f227cef07093ce9cc387ce524e79cdfeca38cd595a86cd229d74ccea6189ccdbb389ccb4fe69ccb2c6aacc960452cc7c0432cc7313c7cc407a28cc1d1e81cbfd1acbcbe83fd6
  | 6, 27 => 0xe7b5a8dce7b55756e773923ae6cb325ee60738e5e5b7255fe576c756e526b3d0e51f35d7e478b7a7e4725c50e46dbf75e4457638e3c63be8e3c0de8be3ab70f5e36b7ae8e3677d7de345bfc9e30d13cae302be76e2549b32e22c293be1a679d9e1566653e0c43fe0e09b108fe082060ae059bccde0402588e0104e36e007bcc8dfe93a0adfb13e81df8f16c9dec0f1d6de402709de04896cddea6679ddea62d2dd94b0c5dd5b9d7fdd1d9b75dce32166dcd4d867dcccae62dcc6c511dcaf65b4dc875feadc7c9adcdc5c8049dbf0e628db87fd4adb6e9defdb688c01db616dc9db5eb4fbdb166110db0a6678dab6551fda541633da18d001d9c563dad9a8f75a
  | 6, 28 => 0xf875b092f8577e54f83f7165f777478af6e6d27df6c28073f6aaea32f63abaf4f6326a1af5e3508ef58ca352f58c6774f5785ef2f512861cf41c84a1f3c45e0cf3b3fbeff3abfec2f3a6a633f1c8629af184269cf153af4df0d7fa61f0b27284f0a83b8df0829cb4f0640df2f0611593f05a5377efebbc15efd8a4a1ef89d1d0ef55b952eec6c9f7eea9a498ee5b9a70ee3aa22eee1b0f4aedeefbceed67f5e2ecd76990ecc57842ec9c0c63ec6e9a0cec308cc2ec0b8008eb9ff46feb9f95e3eb723cdaeaa78badea7fb810ea7d6a04ea7899d8ea59cadaea4ee8c3e9863b36e95e8483e95b4958e9145679e8f88d87e81e3fd1e80a8a27e7dd522ce7c3a5c0
  | 6, 29 => 0xffe24739ffc99e93ff951389ff9290baff88ed7eff7f19c3ff2944e1fee79d1dfedea991febe4252fe9b63e4fe757a20fe5d730efe241d2ffdc0990ffd45c91bfca353f5fba95a1efb987f96fb0ad1f1fac28efcfa89c0b5fa3863c4f9e2558ef9a7e6c6f97e50ddf9357115f92cf3ecf8afcc83f8a2ab2e
  | 7, 0 => 0x4430eef0426c4460419bb5603ffc62103f5d27503ead5be03e8762003dbf45b03ce00a403c2e942037cca6e035ea72a035a89b90359733b0340b1c9033c69ef033b016d03183f9102f2932602eb1d7e02e5144402e41be10297dd02028dc6bf02871d4f028571c1027ffd78026d9fc20269a96602669c5e0244db9c0237e2890234002602319134022f20ca022ae0100224d15b021b54c501f1e1f701e0a9df01ce166d01bcf0b8019cecef018f86ce017e3d3601722b62016f8f77015b33b5014802600146891f0135f8eb01180f260108e5b400e587b800cf8d8100a49aa400a1ea830074e55b0063290e004ee1c100462b68003fa85d003b0adb002e01eb
  | 7, 1 => 0x75e155d074a60950741209a071542fc070128ad06d7978a06cf67a906c0b9ea06aa0350069c74cd06967026068ce9a40685ca9d067f5423067a71050678bffe066d4dd2066bb6e30660682006509fbd064c614706346dac06239bf40610549a060b942e060a0b9f06072db805fe513205f337e405e4119405c60fce05ae41d005a1270b0598ea4f0588a65a0587e53a0587dfd705564022054a43ca0549cfda054420de053f1801052beb4f052a91c405226ad405213acc0520fbb2051b6ffa0518ed7404e9653a04cb5ce304cb10de04c8b8d004c15ad904b6c63c049322750491a09204887fe704851d63047bf35d04714285045b01ae04541d57044953d0
  | 7, 2 => 0xd14a3f00cfa64f70cecf4670cd76b2b0cb1a89a0ca643e80c9eebcb0c961fdd0c835cb50c80f2190c7be6fb0c6597450c6122900c528d270c3e489a0c2693fa0c1e98c90c19f9d40bdc68c60bcbd25f0bcbafd00b4fd19b0b36a3b20b33509d0b2e76460b0fa18d0b08d6810af651d60acbec790ab4da9b0aac73550a9fa6750a9f7f4c0a9afa4d0a9a02810a9238d00a8e4aa60a8d848b0a885a260a6846650a4cbcc00a2d097a09eb453409e0e89309da021809ae89cb097050d80932434809240cba092013a409013afc08f576a908ebb1c008b6ca4908aca11c08975fcc087edbe0087569250857763f083b7bbc082ec85a0814a3cc07ffc03807a8493c
  | 7, 3 => 0x119aa9cb1195f8821172c20c114f7cb511005d5b10f6720d10f199e710a2a7b6108b24381083eec010812174107fec23107eac1b10767bf0106fb970106cab84105ac2b110429c92102e98950fffb2fd0ffb37260fd984990fd255030fd0113e0fb9e2650fb5461f0fac6d660f8f23080f490ca60f331f140f1f0a080f0663670ef8f9200ee7212c0ec5d2410ec245a40ebc7db80ebbd93f0eb99ae00eb7a5e40e92fc860e90de670e793df60e70cb270e68e1d60e5bc9c00e5541180e4ed8b90e4c17c70e470fc20e40cae10dea00220dd35c660dbafe070db1ca2e0daa3f170d99a68f0d9831140d8ca62f0d86dba40d8348e00d44a1220d35ae390d151fa0
  | 7, 4 => 0x15f1d13b15d9e5b015ab093c15a986b515a2b6ba15a1bdb5159cf6ac159afb2215921b7915879cd515807e9d1577fe281550a285154e28d11536549c15310c8f15008eff14fc094c14b2799f14a92b1e14a12c091493b91f148e6121147e6fab1476f8df146ba58e145b70d31455a1ff14551cca1451fd60145176be144adf2813cf3d2a13c669d713c3c6f113c34c8f13c1f59a13b048af1391aa3e137f24af1373f22f133de208132dc7be1319824c1306360812deab2012ca5ad0129ee86912821eb61277596a127084f3127035f31260916412525891123c890e1228b4f211eecd7211ed971f11eb33aa11d5b98d11cd116e11c2d59211c2b700119d8399
  | 7, 5 => 0x1b18a8cb1b1246761ade2ebb1acc83231a8e1b351a8a71081a7518191a61f3671a590d441a3fd7aa19ac6a8c198f01e5198ab186197e2c4f193c5bf019220a2119140630190c0390190add4a18ec486a18e0d7c018cf3e8818c6135518b7ea3118a7e6f318975c071875ffcf186f9b4e1850077318472a3e18429d74183ff8101823078517f9ad8717f84ab317f790f217f4750417e9d51617dd57af17b37e4f17a983b5178860231787f8a1176f810d174f1da617440fed1732b47216f5456916e0cdd616d92f2b16cf221216aca335169a56c716992b531695b400166294c11647a67f16365d81162e40e1162775b01616bd7716146e5d1611699716028cb7
  | 7, 6 => 0x1f6d1d591f504bf51f45c32c1f447c191f2e6b4f1f29e86a1f26afa41efee3d11ec78c841e9b5fa41e91bec61e9175111e7aa22f1e77ec041e698e9d1e60d1841e4b19101e3aaa521e1e9db41ddbf8b31dd4b4591dd45e7b1dcffa031dc7797a1dc421431dbd1c4f1dad5ce21da6ef341d97f9f31d6e92ba1d6af0011d654e201d4629591d3ddc131d356e891d1657a91d12343e1cf168b11ce612391ce4dce81cbf714f1c94c9621c8a27df1c89f7cb1c84e5271c8315721c5d212d1c2df5101c2de5c21c283ddd1c27a9991be92f8d1be566f21be3d1621bd246171bd066f21b8f739a1b78a0231b73b20c1b6d93771b42b1e41b399b051b3415b61b1c96a9
  | 7, 7 => 0x245c077d245638a9243692cd24321609241256d12410e19523ea8d6223c376c423c27cc023b5361423b1a27d23ab8e9023a70eef239b6a6a237d95572379b066236798cf2360458c229650be22795f222277a4e02247f5e222294b9c2223451721cfa8f721cc8a2921c21e0021730239216d3cff21477d442135625221289ec9212859a6210be0732100168e20edb85420e1f84e20de3c4c20d5982320d09653208a3d48208082cd2078aa3a206dbbff205d3b1d2058f3742042df772038dafe20375ddf202531a22014af7b2013f7481fff2c111ffed3f71ff98ded1ff5739e1fd7bd591fd73f051fd4e8f81fd032151fcf8acd1fcd45991fac8af01f7be8a8
  | 7, 8 => 0x28fecb7628cba029289087a2288dc168288819762887037b2886b73b28703706281a8c0b28156ed627d8a2d127d5427827c2deae27c1683127a690842791d412278be75b27888f4b276569d1275580212741bf9a272e8e45271f568d2712da912710669226f7705f26e65e3026cc139d26b6196626b35b7b26b2473b26ae38cb26adb1c226964aaa2687e3d12660ea4a262072a3260f9b8a2607f10e25d60e9825bd323e25bb6f4a25b65afd2593f8ba257859f825765c15257515d4255e7bcb254d7e49253f56fb2538b5722534777d252d766f25221c5c2500b2fd24eef48924e32f2824c1482524ac1b0324a64c2f24a0fc3624994e9e24645cf724642f55
  | 7, 9 => 0x2e3e02242e25b1202e24486c2e2207a12df494572dcf063b2da363f82d96f4f42d87a40e2d7fd4752d5b8f112d5181f82d44b1a62d2e6bfa2d17ea212cfb673c2ce411212cddccd62cda0f172cc22be22c8b9f5e2c797ad32c78e80d2c3cae1e2c347b922c28d4872c0f2e8f2c0645762bf097842be4680c2bc22ab32bbeaeec2b935c142b86a9b72b619db52b583fd72b53f0a62b43488e2b3ad81c2b351f5d2b2ff1982b2aacc32b1e192d2ae43b5e2ad77cb02ad183582ab7cd082aa03e222a938c8a2a815de32a80367c2a10060b2a0611072a04cf3d29fd1d3a29c6271729c04700299be3e3298f7bc0298b84d42987ab9229846617297dd77029218d52
  | 7, 10 => 0x339c01143388604633779558337332143370000c335dcf07335d231233486260332030ae331aecbb3305828b32cd9bd432c8ce8c328d688232826e463281c657327887f83267c23c324a73683230696632282f923212c830320e7b1f320085b931f1902b31e2ac6731c2b4aa31a8027731a7088031798dec317948f931315012312bae02312adc81312935733102e63230e9cdca30c6078930c173bb30be662f30ab28b9309b66803091e83a306e52a9306e2d2c305344f8304ff7fb304cf9653033796a302867893020dc452fd7b8fe2fd7080f2fd0c8bf2fb6dc102f7589442f611e1c2f39a3822f30afdf2f16662e2f04ba652ee471a82e9aea272e5eb9fd
  | 7, 11 => 0x3852bb353846eae2383b2726381b22b5381651b43813a48c3812b640380f0780380e1c7737f20fdb37d37b4237c282eb37767af4377419b1376d1d163764d9ef375eeb7f371cbdcd371057ab36faefdb36faa3d636f0edd136e708b236e6e94036d7a2e736cd95ce36ccaa4736bda81636ab16f13667ad59366673c7362f3a7a3628eb8635ec3f2435c9734a35a5f93c3583b552357abdbf35796dec3556bd4b35429a7d3533d958352e818b3519c1133515acf634ed0a3b34e3c5d234d0c36334ba77fb34b1742634a8d1893493b376349367f2347ce367346e9969346797383431f42d342174ef341d7fb933fda96533ec149a33e73b1f33c06956339d61b1
  | 7, 12 => 0x3e11e7fa3dfb65573df8aa513dcf9ce53d9b97143d71ebb03d5e093e3d29c6ea3d1667973d10a7fa3cf1e6c23cecbe2f3cdfe3df3cda57503cb744d83c8824a43c762ccd3c56dbfb3c4920a63c4350b73c4141b43bfec2b53bfafa423bf12e2e3b90129a3b8382913b7d06223b7b56f33b746a9c3b6dff9f3b2b436d3b22fe0d3b07b9423b009a3b3ae65d413ac6f2c43ab4b7dc3a8fb7033a84ec9a3a6375303a56bb373a4bdef33a47448e3a1f50983a0bfe5a3a06a7b13a02fe7f39d1b94939a9d874394855b53943bbec393afded392c28e0391c4a59391911993906b4d538fe1df738d4d05938cd5f0a38cc36d338948af4386b363b386345be385350a3
  | 7, 13 => 0x4450046544499ae544091cd043e5d0d043b0ca614373c8be434bda054320c758431ab5dd42f6db3d42f1e5c142e043eb42d2c4ba42ce789942cc9e1e42a5fd34429fefe042714d94426b710c42512fe94237b70c4224df5a421cc98942102a7141ed8b8241e63dd041e4d9174198f2664185d2e241581e3641541f5c41480096413caa754126cd6240ec10b0409bfd2a407ad7994061b8be402afcfd402aaf0b40070b003fb75f923fab89663f713d6b3f4917fe3f4436e83f33ece43f310d5d3ee55a4b3eddad0b3edba7753ed9472c3ec9ff3d3eaf30183eaa72463ea4581f3e8c501a3e760fb73e7371593e498ccc3e3382ac3e2fbf323e2959693e1fb06b
  | 7, 14 => 0x4b1e5cb94b1ac0df4acfcc974abd67124a87881b4a45679f4a42b05d4a0ceaa74a0301c849ef5b4249c60b8f49c4228a49bc686649ba1ef249b51b8449a908a549a72e4849a2a77149a1ea6d49805bb94979ffcd4971837a491d751c48efc86348c8761e48bf5d8a48984973485feb07480fd781480d38b34800546647ce41d147b3160e47aaca7947261a6847066f484705cd0c46e1e20046a68bd746a0d0e6468109b6465f361f4625627045f5016a45ede33245c13d3645bb74dd45b6ee064596594545840a65456bbb9145696de14543e7a1453fd8c74500ebf944d0f1d544b8416844a9683344a017eb4493bcc04481eb89447d133e44682de2445a79c1
  | 7, 15 => 0x52064a1951d0521c51c45fd151b1af6751b0d20051a4c98c518b7826517fdeed5154b6065148299a513ecbbc5110bf15510508405100d81050f34fff50df277e50a8b18c5090647c505f27c45041b7844fee39f64fe2267b4fcf68cb4f88b2c14f59f97e4f16eada4f13cc294f089c8d4f036c444ef461ac4eec407e4ea3ed1d4e7eed0b4e6ea55b4e6207364e49e7cc4e4968914e42c9944df4d91a4de14b654dda53ab4dc7833f4da47d144d65b9384d3bf93d4d39c14d4cf63ec74ce3a7e64ccf31274ca4ab114c76823a4c7184734c68960e4c4a52e24c087ea34bef00ef4ba3be234ba3a3cf4b9ecf794b9da3fe4b9ce6e24b55fbe84b4399284b2812be
  | 7, 16 => 0x580c98f25803c03e57ed05b357d3cd1357cdfde557a7bfd1579f0127577d1141576dffd5575d5f3b571e3fe45706f7b256ca85d7565daaef5654b9115639d0dd56140a84561247ff560c1f0d5607682a55ed9ebb55bd998555bc0b8755b754a455b47feb5582290e55244e4f550d8ab854fe4e1154e2c92b54cafd8d54c5e27454b82ef454ab23f154a7454554946af754862d00545b106b5459c7005453ada2542a28855413d08054123e4953fc1d2153eaf9ec53dd026653cddfe6539e9fb45371a5d0536fba1c53425c225320e06f531dfd52530345c852bc1b3c52ac65d65276fbb452759048526c07b65269003f523ea7d05221bed2522065a252163038
  | 7, 17 => 0x5e4eccd85e3c8a425e27cd255e25d5d65dfe22545de792e75db47fa65dabcd865da241285d7fe0e25d7dfb955d64b2555d5d06d95d5a70955d53a8fb5d530b685d2fc6655d291f4d5cef3ce45cccc3ef5cb9d0dc5caae9675c9b13dc5c9a03fe5c91a2d65c5c4f895c401e005c0772015be606ee5bafff2f5b3ee7ed5b3ec92e5b160d6a5b062cfe5ad3fabf5ad396205abdcfb65a7081345a636f4c5a4729ec5a3a1c6b5a338bac59f6a05859f3299659eeac1e59c3872459b21bcc59ab8033595b2f8c59581acc5911c4d458cd86d358c3789158af5a7158a3fa51589a74695898f0785896de2958907d425883b82e587d734d5870961e582b675f58255352
  | 7, 18 => 0x6652757e664988f46643d6af66405788663c6d8f660f2e6a6607fed46600f74a65bf1ae465be450b65542309653a16366516361e64f7ef7564e5eb1564cc948964bdd36464a7dbef6464d461646062936452889c6432ac73643018b164164b17640ac64664045c0363f089ec63cb339c63c2500063ae01fa63723c7a6325c87a62b8d1c26282649062495cd36207031462017c3061f8c03661914873616dcf4061589c74613b7c6961188d4e60f8234360dd09d460d219f960be03f7607d5c416069e45f6046f308601b90dc6004d0815ffef9ed5fbd4aa55f6ff9045f4568b55f2a1deb5eff9d7e5efcb9b35ef2ef285eae10715e71258d5e5ebec25e4f28b7
  | 7, 19 => 0x6ca39cd96c9239806c8e742a6c7ec19e6c7644146c1025116c03cafa6bcd52f96bb07b3b6ba9e56b6b8645bf6b75bf796b7573746b6bbd6f6b5bbbd86b4561f56af8966a6ac774876abe13446ab4197c6a8ac69b6a767dda6a7063146a6405f66a3ab3156a22150f6a0f75186a0651c969fc936f69fb3e0169eee69569b5ba4a69a979026973129b6968ecf169167c38690571e7690004a168f0bf1c68e3c6c268dfc3c068aff11b683394b668298c09681bd21c67f264f667de180f67d23e8467cbef9067c63fc867becd8167a4af04679bbb65677f7e4b677f3ad76753bc2566aa2d5066a56341668ac46f666f0f8f665d7c0566573a15665612d166554fbb
  | 7, 20 => 0x72a1824a728809d47273ef4a7263a6e2723209ce7220328e720127aa71ed7ac771d8d8dc71bfa24371b913ce71aa0f0a71a0e339717749907114f54a70cc62d870c48c3d70b7db5270979d387053321c704789b2702319b2701c6af4700c626f6ff3e55a6fece49f6fe3f7116fb55e3d6f9f37f76f98dba66f83b8556f612cdf6f5c23636f41c2626f2235ec6f21a2976f11b8536f0fd7ff6ee6d7d06ed2d60c6eb34fad6e72e3af6e6879856e677c176e246a4f6dfe6d946dca2e5b6dabe3896da667d26d95326d6d8b90256d6abd4f6d69c1856d3a36bf6d13802e6cece5d86ce61ab06ce24d066cced5246cc2f9956cbf49fb6cb5f6c46ca9a5cd6ca835dc
  | 7, 21 => 0x7c233dd87c1eee3a7bf5a4097bebfb5e7bcc30807bafeeb17ba909c97b8b29d47b68b4f37b215b757b18287d7a9f779c7a7d3f7f7a7c59567a7621467a3cb1667a3c0cd47a29c2e879f8ca2e79f1aa707989b39b798295637959286a790d26a178fe201278fcbb2778ee12a178cad403785d87997853ccf1782322e577d68fcc77cd0a2277b53b0877b1b8a577a10ee47797d67777916b6976dcde2776d2abdf76624703765fa8b575ece115757b6cfd75771fbf755e1645752ff7b0752b59777516ccc874c99b4174bace9d74993c927480c2e1745709f2744580507430af5b73de59c873db64ff73a08f1373908f8c73725661736f71c0734786c172b5bd0c
  | 7, 22 => 0x840c044983ef7ca683e064f883bdf8d683b886c183b452d2833cddeb833856aa83379ca48322e2f7831dab30831446b882e19f2b82c3eafb82b067ed8294bff3825ae3348233feca81ff23ac81d1a75481b94a2d81726cd5816633c7813fa4048136a628811f7aaf80ecb8e380e599dc80d83d3580c5613780a98418803cd5627fe679027fc47fb97fbe68c67f9ea93e7f8842657f844f6f7f546e5e7f31f1c57eea4a887ea3ecc27e9b4a8c7e87ba457e798a957e6f5d317e6b098c7e48455f7df712027de221a57de1e0b37ddc3a557dd476287dbfefbc7da6fe7c7d8c26cf7d76aed07d5809407d43eb207cc3dba17cb350587c9641c67c6c58367c60a138
  | 7, 23 => 0x8b8838768b7fdea08b6a312b8b694b9d8b4157cc8b0326d88afcf0cc8af021cc8ae9eb938ad44df68aa029168aa00e468a788f008a343b8389ff1eaa89a8dbe58995698f895f0d40895e89ab8958c85f894d1fbe8940e54788d8c4f288af402988aeeafe88ae31c9889ab849887a56398876ecbf885e1e43882739fc87fe6e3687f2ce1b87f02b3287d8350187d7267687c00b84877fac1d874d6d9a873d1db0872613878720f36987125c2386ec1d6986e3cfdd8694c4d18690ce778687fedd8625b9db85faae8b85b7a3f3859f4d148571ef1a85666b738560cba6852674108515384f850b341a84d8724e84b1951e84a336d48457b1728450fc588417fd9a
  | 7, 24 => 0x931094a892a9f8ab92a9857a928a28be92802a92924e32a1924b1aea9234637991df81f391c5bc6b9199de519183b0389175a8e5916e4d00916d3873913e367c913d63139136440c912ba5479115f49890ed4f8d90e6308690b296d390b16332906c1d3a904d8b17902db54c900572fd8fd33c9a8fce443a8f4561108f0723fd8ed5a4fe8ed39a1e8ed026018ecc23578ec2e7f98ec2049a8e98ef8f8e8be2818e7c433a8e6b57558e5e2b8a8e48dc098e244ec88e0aff088e0682918dc83ddd8dc741238db5daf88d9495508d62679c8d4481ca8d1136b18d0b4ce08ce245548ce099228c45bd688bf7e0df8bd0db288bc024a88bb95f238ba4df798b8e796e
  | 7, 25 => 0x9b3d2f209b28882d9b04591a9a6b73569a2c148e9a19941f9a105bf999f5d2c099ee7faf99e0c6f999ccbbfc99cc142e99cab83799a9728f9991b81a99726d0c9939ffe29932e1aa992c12a699275bc3991d534698c6191498aae84f98aaae2d989f72fb989a2293987deffc987916a2985a8fe9981213999806be7397cb178a979f7877975fe5cd9735468996f8379196cdf9889674144d9643d35d9621d33296201ce49602c64495f27fed95bb017d95a7e99b9577c3e5956683d49564e8ab9540593b95017f1694c4bd2594ad3f7f9444186f94310f289401f79c93f1c3f093e0fba29391d8c1939164d4938a30e3937711fd9365b3d29333e12093311a7b
  | 7, 26 => 0xa45b2434a44ac6d2a3d73d17a3c3e2a2a3a06a9ba361a76ea2edb34da2c31652a2ba84fba2b6ca18a2a88d24a27a40c5a277a927a25adf5ca1fcc985a1d4ee9da1cd4f59a1c86e9ea1c0cf5fa19fe14fa13a1999a1078680a0e34842a0e2e2a5a0aefadea08e5993a0635f459fef17179fd829379facb92c9fac86f49f575c759effbf619ef528f09ef14d789e561f909e4f2a8d9e4516979e19481e9e0515459da308f09d96a9699d914bd69d537f459d4a6c7b9d3b16c59d2829629cdf288c9c9d023e9c96a1ba9c8dcb9b9c853a7d9c619ad19c4649549c35e4c19c353fbf9c223ffa9bfcc0739bed7a6c9bc9c8fc9bc61ad49b6a8c989b66f0b59b60e1e2
  | 7, 27 => 0xaf0868b9aefb0d4aaed22343ae83e665ae433305adf4e5b2adbabcccadaaba34ad788a24ad71941fad0df7adacd28f0facc48ce7ac898aceac6c445eac427ba6ac1ff83aabf6549bab60e860aad9ad73aabbcdf0aa835fe9aa4f92dbaa4d8bccaa471273a9a62915a97805f3a93ada81a92f2203a8e4e9b7a8c6f30ea8aecd3da8ab7ef9a8ab3a19a87c6476a85768a3a81e3786a817e30ea807551da7b79fcba7674638a7527a04a73d9c15a734dc6da72ff864a7263615a6e24399a6dd7625a6d55f93a6c8cf8aa6afcffba661d261a6396b57a6369150a62076eaa60ee697a5f92247a53ec13ba4dcd29da4b1bb1aa49ab449a4998c22a46aef94a4663402
  | 7, 28 => 0xb9035688b8ee7b93b8c0616fb89e680db89b6096b88f76abb88ab407b886d3e7b85b3496b7e5d99eb7c75479b7a0b67ab78e4645b75aa7fdb74fc4beb74ac1deb73e32bfb6a6843ab686afd0b64c9982b601c922b5f5dd86b5a32078b573ad5eb5462c80b526c203b5071f06b4fe2a63b4db80d4b4994de8b45d8bc6b45810b1b41583edb413abbcb3d06016b3b790d1b37a0a35b36f36fcb35f0873b35342f9b34ae318b31901a0b27373cbb260e017b23d1bd2b1c214adb1bdba34b1128f85b0fc4ec5b0cfe059b0cadd84b05a31eab02fcb83b02abe4fb028d367b0082207b002409fafeec8bdafd8bfe1afa78559afa641c8af7fa041af7e67bbaf4ca1cb
  | 7, 29 => 0xc35b7fa4c306b21fc2ff2446c2eba095c2cd7433c2c41dfbc29b8d0fc2740a75c26ac619c260d588c1ec0e17c1ab1d45c1867556c15b09bfc1065b16c0fc2deec0e584b3c0de5671c08eefdac03061c1c0130c9cbfdde08abfbc276abf619863bf5629efbf1af8b4bec0a53dbeb61885be68cc5abe3827b1bdfed5fabdb5618cbdaf7198bdad7909bd317d78bd2660d9bd0f13a9bcfab8c2bc9325d6bc7e24a5bc44a856bc431250bc3adb22bc190613bc115de8bbedd491bbb7ed4ebba222b4bb905b4fbb5a466dbb4bdfefbb173cfcbb0eaf38bb02114abafbcc69ba7d12efba07c7f9b9c72d96b9a95f0bb98285ccb931e5ebb9235a3eb91362d5b9127b6e
  | 7, 30 => 0xcddc05d4cd217d36cd1e5f9fcd160209ccfa4a0accef75c7cce0332acccbef78cca16fe6cc955286cc453f00cc014114cc00b008cbd25794cbb340b7cba6c5cacb83cb03cb5ba59ecb56eebbcb4c7699cb472d95ca9aec82c9f58117c9a94d91c9a19455c983bb1ac92fa582c92321b5c91d6c7bc9184e59c89b3b9bc88e3907c85fca76c85bcb40c814f69dc8050081c7c23f5cc76fec33c6f4501dc6e75b74c6d79fc9c6af3317c695fe83c68c8539c6315a44c61eea4ec5ee92f3c5d7c782c596d6b0c5776c33c557b5e2c546c32ac52758adc4f21481c4ef0d82c4e6ecd8c4bb8146c4a884eac48cf1c7c46cb9e6c4382d57c40cc5e0c3f70916c3932303
  | 7, 31 => 0xd79c2651d75cc893d7552480d75102c1d728dc06d7262b41d70510fad6f6ec94d6ea3ba9d6d77f15d6433e3cd63e8750d6388e5dd5ef918dd5e564d8d5989859d554cdaad5418914d4fae6a4d4e5b004d4c5d1f9d4bd6416d4bbe499d4b76b4dd483c493d46d5090d45637a5d4096c75d3233cd3d2f04c81d2c94de7d2a8a46bd2684f7ed207f709d1f3036fd1e2db92d1dc45c2d1b8e328d1adfa4fd1a2f900d1570546d106f1c0d0f75a22d0e83176d0d61af4d0b81b53d0b0b45fd0a0b7d4d0943a65d087dc06d071b6a5d067bd9dd0653eb8d05b258dd021a31fcfd3f941cf9efa22cf62e073cf4ef02dcf3264f8cf1b78bacf007dd4cee25172ce101565
  | 7, 32 => 0xea079da0e946a70fe8c20684e88ce67fe8152bc4e7ea069ae7c5183ee7c26592e76204e2e6400815e617e2a6e5e723c9e57eee56e571c1b2e55df536e545ad22e4d64d19e46dbf75e4457638e40da0f8e39e7cb3e35e09c2e342401ce340f6b1e3258f39e2f0e32be2e98c4be27ba15be24325bde231d397e21121cfe1e207ace1aa2c11e0b089a5e0a96b6de059bccde00ef135dfef8e7bdfe3bdcbdfdc9f93df1c9502defe2f87def44bc5de576c52de2b0e55de012798dc39ca8edbe10172dba798ebdb743296db637e6bdb61d62ddb5eb4fbdb578565db40ddebdb08925adaf0ca65da3f54eada17e2ccd9a24820d979e718d911d691d81a2197d7c48194
  | 7, 33 => 0xfaae39defa242447f997513ff9473db9f9244fadf8d2f2bcf8754b92f7925f9ef76fc36af71fafe4f71208fef5fa7028f5dac454f59fddd4f55c25fff54b818af526f749f4ef13e7f4d6e3c3f4b8a3a8f4a64a95f423d55ef3d2786df3c6f5a7f376e221f2cc4b8bf29e5b54f27c3805f2596c2bf235c6dff22a4136f211050df1c0d9c5f15e4696f0df3eb4f0c62fa9f0a6189ff0987dbdf0317f01ef36d4e5ef1e38dbeef1fd61eee09220eea68227ee9950caee96c37bee907e9aee6a6e1aee1564eeeded0752ed71f4a1ed32607aed163034ecf45b25ecc788e4ecba5f34ec5a1977ec1b8618ebea044aeb571211eb0ad2a5eaef5a2eeab6ebc9ea274890
  | 7, 34 => 0xffff1c53ffdbd2e6ffd6753cffc24ae0ffa4cd63ff951389fee128cafe8667a8fe757a20fe241d2ffd1128f4fd0b0964fcbaf5defcb7e5ecfc8e6499fc582c3efbeabbd1fb6f1fbb
  | 8, 0 => 0x122c844c11d5b98d11855ffa117f85751147ecda111d105311005d5b10f09dc510e583f8107fec2310172fd210124d650eb7a5e40e793df60d2b6d5f0ce130140cd76b2b0c985a870c6122900bcdc8410bbdfb110b1fa5300b00fc670acdb5370acd14a00aac73550a675eb309d4320a09c074d0099997f4098ce0760931741d08ebb1c0087edbe008743952083fd6c2083a5173082ec85a07baa29c076b9df5076883d9074643240739549106a3543f065255c9060b942e05babcd80588a65a055de4cd055b48e2050e3999048e9be00419bb5603ead5be03c78c5103bd77c4039086ce032db16d02e41be102ba284d02578cf30254648e022beda20101f1f2
  | 8, 1 => 0x2d0d46bd2cea84e12cb759942c7270a62c3f529e2c0645762bfa44df2b2d79052b1a47b02ab7cd082aa1d2d12a3002a72986f63b297fb225297d23b6295a325f28f9a02128cee893288b4b632792c85a278723d52649f7a92515433d251458342459756a23e5475823bbeb8023317c972083415920640ac420635ecf2023f5f42013f7481fcf8acd1f2e6b4f1f019f701e6170631d9823f71d6150f01d5335221d0dc38c1ca951811c2bb17b1c040c071be34a5d1be02e6f1b7d41671b73b20c1b5222fe1b2d93c11a8610321a84e4be19c59f1b19bbc92a18c72253188ce57418472a3e18415b6a168aa1d4163e11fc16146e5d14e01fcb146ba58e127c97d2
  | 8, 2 => 0x4c4ba4724bfb90ec4b9ecf794ab951ba4a4aef8a49ea2e4849a72e4849a27765498cddff486da4f44846332c47f4d63b478cc9ec4737937046b8578946572a7745bb74dd456958aa453fd8c74425aaaf438f8170435cf6d641cbf2d741b5516f41ab531840a4db71405975403fe6b3ad3fe011bb3fc10d1b3f7bcc053f6f3bfc3e7b706e3d5afbe43c88bab03bfafa423b0050263ad2a2ab3a74ed063a5366c438948af4385350a3383b272637f559d337c9c3fb375eeb7f37341bcb370bea1936e6e94035ec3f2434b1063634871feb33436081323885a73235086e3229bb8f320dc10c31babfa630e024162f8e8f4d2f16662e2eeb32c42e42e6322d3138ba
  | 8, 3 => 0x64559dca6432ac7363b0c5166346a56262f3cb2a62eb56e9626452026148c044613f626660d1580f607d5c416069e45f5f9bb89a5f8e45915f6f3a435f3622025ebf4f8b5eb04ac75e4f28b75e25d5d65dd0b3515d92aea65d1aa7b05d0d2eb25ce9d39f5cb83a9f5c9b13dc5c1ffd945c099a345bbf867e5b96f8ba5ab09c6d5a624b4d5a40727c5a258a4859f3219559ec566d59aa3da559a30e0f5935cc6458b6b6f85892feb058297c2e575d5f3b559c8b6b5533e30554a1f722548576945459f7e2525a5ec65182bcc05136fe9350d16f5950b2e07b4f8f778e4f88a04d4e740afd4dceb5854d9e35834d94c2104d5d3ce54d16b6164cb10b1a4c68960e
  | 8, 4 => 0x846ad76e8466218a82b4482a828abfd282654400825e11d28233feca816367b6813c9c59812fa48b809f3ad6804c5aa37f546e5e7e8b31077e798a957e7017227e68f8ea7e0b9a187de483997d7ee0797d43eb207ce874927c4941047bd049db7bc249377bb8c38d7bae35bc79672668791712e278fcbddf77c71e6a76a176777644adbc754a03a074c64741746ad68273f81bda72ace90571d28de97192213d71774990717615057112400670ba8e8f70ab0366706a7b096fd1b8bc6d0235a36cb5f6c46ca0d72b6b6b37b669167c386901ef89681bd21c681178956802048267fe6b8d67db7a3667a8b2e96764cc5166e91b7c66a48b2d663a3ff764b7f462
  | 8, 5 => 0xa3c3e2a2a31a4d9aa2eb78cca230d002a2272630a18262d4a17d0541a113b3fda0c242fba0bce93ea05d83d2a04d543c9f4c9b4d9d914bd69d13152e9d0e3bc09c96a1ba9c85dbfe9c4649549bf277de9b9bd1129a14dea99993a306984021639762cb689745774796953ee59675e229965df89c95b175d6956162509558f1de94fa4fe794f2c3df949e503e93b9fda593894ce8933fa714933170ce92aea1649244fcf891f21f21913ebca490cc528d8f6b980b8e3e17e68e0dc23d8dc528b18d9495508d4481ca8cf552d48c660fa48bea27a18be0b38a8b8403d48a59bb02894c851188436add87db361187cc1e63860e11c38560cba684d8724e84d15347
  | 8, 6 => 0xc83842efc747390fc6eaddb1c6b92d9ec5ce18f1c4f21481c4d36ed5c4573e7ec40cc5e0c3c999f5c346d39ec2eba095c2cd7433c2a1d1f0c29b8d0fc1d2ca17c19b2b03c03061c1bf37995abee9174fbee785d4beb87532bdee6d33bd9a7622bcda34febc8a2178bc871a01bc46ee01bb868077ba2f7d93b9ed828db9e66ee7b931e5ebb91cf89eb9127b6eb8ee932ab7ff6527b6f5c38eb686afd0b67b7658b65f2d36b5462c80b42c17e7b41e11fcb3da8228b3d702d4b25df19fb1f5493fb1a04c49b0754439aee6ef2aad91e280ad654d41ad1e29afac898aceab8ee0b2ab295580aa2524c2a96a2274a6a63e66a694468fa5a19c53a525d304a4a6f237
  | 8, 7 => 0xfb0b694ff7b2af12f7629b8cf615faa1f5ac9330f41d386cf3c6f5a7f37d2702f376e221f2cc4b8bf27c3805f101e99ff0a6189ff0533a38efd5bdb5eef68c10ee75cb34ed7b2118ed32607aeb8cf794eb4dbe4deb0ad2a5ea102889e8c20684e88a3dc0e84bfcf3e76204e2e6675ac6e483bb1ce3dfa8a3e27ba15be183165edfa49711ddf97ec1dde57a71dd9eb97add65a083dcfed4a5dc70d9aadae2a5ffdad5f514d9f1bf8ed8d1696fd8105caed6dc05ecd6945dd6d5ce94fdd5c7ff2dd566e6acd31e1e63d2ce0addd19d980dd1509890d0a2edf1d08d2951cfe46598cf42a826cd152cf2cbec4a2acaf033bbca61fb61ca1d13afc9dccc86c8587351
  | 8, 8 => 0xfe99ab4bfe0fddb2fcc79f3cfcaf20ecfbccf520fb5b7cd5
  | 9, 0 => 0xf7b2af12f7629b8cf261849feef68c10eb4dbe4de76204e2e6675ac6e1e5382cd5895178c9b9d25cc6b92d9ec2d4d0bab686afd0b2d2a895b0754439a98d55bea17d05419c2bdace972b607f91b0e21c894c85118649cb3d82654400812fa48b7a3067276d0235a364559dca6106611b5e4e04b84d8e30d03fe6b3ad3ad2a2ab246efac40617a70d00b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa55555555ff00ff0000ff00ffaaaaaaaaaaaaaaaaf0f00000f0f00000ffff0000ffff0000ff00ff00fa00aa00c0c0c0c0c0c0c0c0aaaaaaaa00000000
  | 0, 1 => 0xffffffffffffffff003f003faabfaabfaabfaabfff00ff00aa00aa00ff00ff0000000000f0c0c0c0f0c0c0c0aaaaaaaaaa00aa00ff00ff00ff00ff00
  | 0, 2 => 0xffffffff00550055ffffffff00000000f0f0f0f0f0f0f0f0cc33cc33cc33cc33aabbaabbaabbaabbffaaffaa00000000ccccc0c0ccccc0c0c0ccc0ccc0ccc0cc
  | 0, 3 => 0xfffffffffafaaaaac0cfc0cfc0cfc0cf003f003f003f003ffcfc0000fcfc0000eaeaeaeac0c0c0c000000000ffccffccffc0ffc0ffc0ffc05540554055405540
  | 0, 4 => 0xf0c0e0c0f0c0c0c0ffffffffc0c0c0c0eaeaeaea00000000ff00ff00f000f000aaa0aaa0aaa0aaa0555f55ff555f55ffffaaffaafaaafaaaaa00aa00aa00aa00
  | 0, 5 => 0xf00ff00ff00ff00fccccccccccccccccc0ffc0ffc0ffc0ff5555555555555555ffff0000f0f00000ff00ff00fa00fa009999999999999999ffffaaaaffff0000
  | 0, 6 => 0xfaff0000faff0000ffc0ffc000000000ffffffffff00ff00ffffffffaaaaaaaa3f3f3f3f3f3f3f3ff0c0f0c0f0c0f0c0fff00000f0f0000000ff00ff00ff00ff
  | 0, 7 => 0xffff0000ffff0f0ff0f0f0f00f0f0f0ffffffffff0f00000fafaaaaa00000000f0f0c0c0f0f0c0c0eeeeaaaacccc0000f0ff003ff0ff003ffffa0000f0f00000
  | 0, 8 => 0x5555555555005500ff0000ffff0000ffccccccffccccccffffc0ffc0fac0fac0f0f0f0f0f000f000aa80aa80aa80aa80cccc0000cccc0000fac0fac0fac0fac0
  | 0, 9 => 0xfafaaaaaf0f00000e0e0e0e0c0c0c0c0ffaaffaaff00ff00ffffffff00ff00ff00ff00ff000000000f0fffff0f0fffffffffffff000f000f557f557f557f557f
  | 0, 10 => 0xffccccccffccccccaa55aa55aa55aa550000ffff0000fffffff0fff000000000a5a5a5a5a5a5a5a5aaaaaaffaaaaaaffffccccffffccccffffaaffaaffaaffaa
  | 0, 11 => 0xffeaffeaffc0ffc0f0f0f0fff0f0f0ffffcc0000ffcc0000f000f000f000f000ffffffffeaeaeaeaffff000fffff000f5555555555ff55fffafa0000fafa0000
  | 0, 12 => 0x50555550f0ffffffefeaaaafcfc0000f0ff0000f0f00000c0cfc0ffc0cfc0fff0ff0000f0ff0000000f000ffffffffffafaaaaafafa0000cdcdcdcdcdcdcdcd
  | 0, 13 => 0xeeeeeaeaccccc0c0fa00fa00fa00fa00f5f50000f0f00000ffffffff00330033cc00cc00cc00cc003333333333333333fff0ff0000000000aaafaaffaaafaaff
  | 0, 14 => 0xaa88aa88aa88aa885577557755775577f0f0f0f0f0c0f0c0fafa0000f0f00000c8c8c8c8c0c0c0c0ffffffaa00000000f0a0f0a0f0a0f0a0aaaaaaaaaa80aa80
  | 0, 15 => 0xaaaaaaaa550055005550555055505550f0f0a0a0f0f00000555555ff555555ffffeaffeaffeaffeac0c0c0ffc0c0c0ffaaffaaff00ff00ffffccffcc00000000
  | 1, 0 => 0x55005500ff00ff00000000ffc0ffc0aaafaaafaaafaaaff0f30033f0f30033ffeaffeaff00ff00ffffaaaa00000000c1c1c1c1c1c1c1c1ffff0033ffff0033
  | 1, 1 => 0xaaa0aa00aaa0aa00ffff00000000ffffaaaaaaaaaaa0aaa0c0c0c0c0f0c0c0c0faf00000faf00000f0e0c0c0f0c0c0c0aaaaaaaaaaa0aa00ffff0000fafa0000
  | 1, 2 => 0x550055005500550000000055555555faeaeaeaf0c0c0c0ffccffccffccffccfafafafa00000000ffffffff000000ffff000000ff000000ffffff0000000000
  | 1, 3 => 0xcccfcccfcccfcccfffee0000ffee00000f0f0f0f0f0f0f0fffaaffaaf0a0f0a000000000ffffff00fffafffa00000000c0c8c0c8c0c8c0c8fafaeaeaf0f0c0c0
  | 1, 4 => 0xf0ff000ff0ff000faaaa5555aaaa555500ff00ff05ff05ff5550550055505500f0f3f0f3f0f3f0f3aaaaaa00aaaaaa00ff00ff00fe00fe00ffeeffee00000000
  | 1, 5 => 0xfafafafafafaf0f0aaaaaaaaaa88aa88fffffffff0f0f0f0c0c0c0c0cfcfcfcffafaaaaafafaaaaaff00ff00ff00aa00eaeaeaeaeaeaeaea151515153f3f3f3f
  | 1, 6 => 0xfffffffffcfcfcfc050505050f0f0f0fccc0ccc0ccc0ccc0aaaaaaaa80808080c8c8c8c8c8c8c8c80f0c0f0c0f0c0f0cfffffffffafafafaffeeffeeffeeffee
  | 1, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaa0000ffff0f0fffff0f0fcccdcccdcccdcccdf0f0f0f0a0a0a0a0cccccccccccc8888fffffffffff0fff0ffff0f0fffff0000
  | 1, 8 => 0xfff00000fff00000555f555f555f555fffffeeeeffffcccceeee0000cccc0000ffffffcc00000000333333223333332200000000ff88ff88fff0fff0fff0fff0
  | 1, 9 => 0xffff003fffff003ffffa0000fffa0000f0f0f0f0f0fff0fffaf0faf0faf0faf0ccc8ccc8ccc8ccc8cccccc88cccccc88f0f0f000f0f0f00000000000ffccff00
  | 1, 10 => 0xaaaaaaaaaaaaaa00aaaa0000aaaa0000ffffffffffccffcccccccccccc00cc00cccccccfcccccccf0f000f000f000f00fafafafaf0f0f0f0000000000f0f0f0f
  | 1, 11 => 0xff00ff00ff00fa00afafafaf0f0f0f0fcfcfcfcfcfcfcfcffffffffffa00fa00000f000f000f000f3232323232323232ffffffffaaffaaffc8ccc8ccc8ccc8cc
  | 1, 12 => 0xf0f0e0e0f0f0c0c0eeeeeeeeccccccccfffffff00000000000330033ffffffffcccccccccccccc00fff0fff0f0f0f0f0f0f0f0f000000000cccccccccfcfcfcf
  | 1, 13 => 0x550055ffffffffceccceccceccceccfffffafafffff0f0eeeeeeeeeeeeeeeeaaaaaaaa88888888ffff0000fff00000aaaaaa00aa00aa00ccc8ccc8ccc0ccc0
  | 1, 14 => 0x3030303030303030cfc0cfc0cfc0cfc0ffffffffffc0ffc0ffffffaaffffffaafff0fff0aaa0aaa0fffff0f0fffff0f0ffffffffffffaaaacccccc00cccccc00
  | 1, 15 => 0xfff0ff00fff0ff00eeeeeeee00000000f5f50505f5f5050500000000ff00ff00ffaaffaaaaaaaaaaffff0505ffff0505ffccffcccccccccc00000000aaaaaaaa
  | 2, 0 => 0xccccccccc0c0c0c000330033003300330000fafa0000fafaaaaaaaaaaaffaaff00ff00ff00fa00fac4c4c4c4c0c0c0c01111111133333333f0f30000f0f30000
  | 2, 1 => 0xffffccccffffccccfffafffafafafafafafafafafafafafaaaaaaaaaa0a0a0a0ee00ee00ee00ee008888888888888888ccccccccddccddcc000000ff000000ff
  | 2, 2 => 0xffff0f0affff0f0affff0f00ffff0f000000555500005555ffeaffea00000000cccccccccccccfcffefefefefcfcfcfcffff0000aaaa0000fac8fac8fac8fac8
  | 2, 3 => 0xf0f0f0f0f3f3f3f3fefcfefcfefcfefcff00aa00ff000000000055550000ffffffffff00ffffff00ffaa0000ffaa0000fcfcfcfcfcfcfcfccccccccccfcccfcc
  | 2, 4 => 0xffffffffff00aa005555550055555500f0fff0fff0fff0ffffff00ffffff00ff00ff000000ff0000fafafa00fafafa00cfcfcfcfcccccccc0000cccc0000ffff
  | 2, 5 => 0xff00ffc0c0c0c0f0c0f0c033333333333322220000fff00000fff0ffffff00ffffaa000f0f0f000f0f0f00ff00ff00ff00000000000000ffaaffaa
  | 2, 6 => 0xffffffffcccccccccccccccc000000000000ffcc0000ffccfffcfffc00000000f5f00000f5f00000cececececececece0505050505050505ffffffff005500ff
  | 2, 7 => 0x3330333033303330f5f5f5f5f0f0f0f00000f0f00000f0f0ccc0ccc0c0c0c0c0fffafffafff0fff03033303330333033fafafaf0fafafaf0fa00fa00f000f000
  | 2, 8 => 0x55555555505050505555555555505550050f050f050f050ffffffffff000f000cfcccfcccfcccfccffffff00ffff0000000000ffffffffff5544554455445544
  | 2, 9 => 0xfafafafafaf0faf0c5c5c5c5c5c5c5c5ff44ff44ff44ff445500550055005500faaafaaafaaafaaaaaaaaabbaaaaaabbffffffff0000000f00000000f0f0f0f0
  | 2, 10 => 0xffff0505ffff0f0fffff0f0fffff0a0af0f0f0f0f0f0f0ffffffffffeeeeeeeeffcceeccffccccccaaffaaffaaffaaffaaaaaaaa00aa00aaf0faf0faf0faf0fa
  | 2, 11 => 0xccccccccffeeffeeffccffccee00ee00cc00cc000c0c0c0c0f0f0f0f5050505050505050ffccff0000000000a0a0a0a0a0a0a0a0ffffffffffff0000
  | 2, 12 => 0xf0e0f0e0f0e0f0e0cccccc88cccccc003333330033333300ffff0000ffcc0000fffafffafffafffaffc0ffc0f0c0f0c0f0ff00fff0ff00ffccccccccffccffcc
  | 2, 13 => 0xfafafafafa00fa00ccccccccccc0ccc03232323230303030ffeeccccffccccccaa88aa00aa88aa0000f000f000f000f0cc88cc88cc00cc00f0f0f0a0f0f0f0a0
  | 2, 14 => 0xffff0f0fffff0f000000f0ff0000f0ffcccccccc33333333ff00ff00ffffff00aaafaaafaaffaaff0000000033333333ffffffffffaaffaaff00ff00cc00cc00
  | 2, 15 => 0xff00ff00ff00ee00ffff0a0affff0a0a0000fafa0000f0f00101010101010101cccccccccdcdcdcdfafafa00f0f0f000ffff0f0cffff0f0cfafafafafafa0000
  | 3, 0 => 0xcdcfcdcfcdcfcdcf5555554455555544eac0eac0eac0eac0ffeeaaaaffcc0000f0f0f0f0f0f0a0a0ddcc0000ddcc0000ffff0005ffff0005ffff050fffff050f
  | 3, 1 => 0xccccccccc8c8c8c8ffaaaaaaff0000000555055505550555aaa8aaa8aaa8aaa800000000ffaaff00f2f2f2f2f2f2f2f2ff88ff8800000000ff55ff55ff00ff00
  | 3, 2 => 0xf5f0f5f0f5f0f5f0fefe0000fcfc0000f3f3f3f3f2f2f2f2faeafaeaf0c0f0c0aaa0aaa0aa00aa00ffe0ffe0ffc0ffc0ffeeeeeeffccccccf0a0f0a0f000f000
  | 3, 3 => 0xccffccffccffccffffff0000ffff0303aaabaaabaaabaaab3a3a3a3a3a3a3a3ababababa30303030f3f3f3f3f0f0f0f0ccccccccccccddddff50ff50ff50ff50
  | 3, 4 => 0x3f3f3f3f5555555555555500f0f0f0a0f0f0f000ffff5500ffff550055550000555500000000fffa0000fffa0505555505055555ffff0a00ffff0a00
  | 3, 5 => 0xccccc8c8ccccc0c0feccfeccfeccfecccdcdcdcdcfcfcfcfaabbaabbaaffaafffefefefefefefefecfcecfcecfcecfcefff0aaa0fff00000eeeeeeeec0c0c0c0
  | 3, 6 => 0xff00ff00c000c000ddccccccddccccccf0f0f0f3f0f0f0f3ffccffccaa88aa88fffcfffcf0f0f0f0c4c0c4c0c4c0c4c00f0f0f0f0f0f0f00ffffffaaffffff00
  | 3, 7 => 0xfffcfffccfcfcfcccfcfcfcc000000000f000f00cc88cc88cc88cc88ff00aa00ff00aa00ffff3333ffff00000000fff00000f0f0faaafaaaf000f000
  | 3, 8 => 0x32303230323032305555555055555550ffff0000ffff0f00fef0fef0fef0fef0f0f0f0f0fafafafaaaaaaaaaafafafafff00ff00fc00fc000000f0f00000ffff
  | 3, 9 => 0xaaaaffff0000fffff0f0f0f0f0f3f0f3aaaaaa88aaaaaa88afaaafaaafaaafaacfcfcfcfcececece3332333233323332fff0fff0faf0faf0fff0ff00f0f00000
  | 3, 10 => 0xffff000000000000ffff0000ffff0033eeeeee00cccccc00c8c0c8c0c8c0c8c0fffffffffaaafaaaf0f0f0f0f0f0f000000f00fffffffffffcfffcfffcfffcff
  | 3, 11 => 0xffaa0000ff000000aaaaaaa0aaaaaaa0ffffffff000500050000000055005500ff00ff00ff00ff555555555500000000bbbbbbbb33333333f0f3f0fff0f3f0ff
  | 3, 12 => 0xfffffffffff0ff000f0f0f0f0f000f00373737373f3f3f3fffc8ffc8ffc0ffc0ffee0000ffcc0000fac8fac8f0c0f0c0ffffaaaaff00aa00f0f0f0f0f5f5f5f5
  | 3, 13 => 0xcc00cc00cc00cc0000ffff0000ffcc3131313131313131ccccccccccccccfffafffafffafffaff55505550550055000505ffff0f0fffff3333333332323232
  | 3, 14 => 0xfffffffffefefefecccfccffcccfccfff0e0f0e0f0c0f0c0000f00ff000f00ffffff3333ffff2222ffffffff00110011fafafaaaf0f0f000ffffffff00000055
  | 3, 15 => 0xfafafafaf8f8f8f8ffccaa88ffcc0000fa00aa00fa00aa00ffff0000f0ff0000ffffffff003300ffffff0000ffff05050f0f0f0f0f0c0f0cf0f0f5f5f0f0f5f5
  | 4, 0 => 0xfff00f00fff00f0000000000050505050f0f0f0f0f0f0a0a00ff00ff55ff55ffffffaa00ffffaa00ff00ff00ff05ff05cccccccc88cc88cc00ff00ff0fff0fff
  | 4, 1 => 0xffffccffffffccff000000000000ffffaaaaaaaaffaaffaac0c0c0ccc0c0c0ccaaaaaaaaa0a00000ffffffff50505050f0f0f0f0f0f0f3f30f0f0f0f0a0a0a0a
  | 4, 2 => 0xcccc8888cccc0000cccccccc88888888eeeaeeeaccc0ccc0eeaaeeaacc00cc0000ff00ff00ff55fffffff0fffffff0fff0f0f0f0f0f0f5f5eeeeeeaacccccc00
  | 4, 3 => 0xfffffff0f0f0f0f0ffff0003ffff00030000ffff0000fafafffa0000fff00000ffffff00aaaaaa0000ff00ff00ff00aaffffffffffffff00aaaafafa0000f0f0
  | 4, 4 => 0x1111111111111111ffff00ff00ff00fffa00fa00aa00aa000000000000005555ffffffffccffccff00000000ffeeffeeeee0eee0ccc0ccc0fffaaaaafff00000
  | 4, 5 => 0xfffffff0fffffff0fffffa00fffffa00ffffeeccffffeeccffccffccff00ff0000ff00ff00aa00aa00ff00ff00ff0000ccffccff00ff00ffffffffffee00ee00
  | 4, 6 => 0xffffffffffffccccffaaff00ffaaff00ffaaaaaaffaaaaaa5555555555550000ea00ea00ea00ea00ffff0000ff000000ddccddccddccddccffffffffaa00aa00
  | 4, 7 => 0xeeeeeeeeee00ee00eee0eee0eee0eee0ff00ff00fff0fff0ffa0ffa0a0a0a0a0aaff0000aaff0000ff00ff00ff00f000ffffffccffffffccffccff00ffccff00
  | 4, 8 => 0xaaaa0000aaaa00ff55ff00ff55ffffaaff00aaaa00000000ff000000ff00ff88ff8888888888003300ff003300ff0a0a0a0a0a0a0a0accffccff00000000
  | 4, 9 => 0xff00ff00ffeecceecceecceeccffffffffff000000ffffffffffeeffee00000000ffff0000ffffffffffff00ffffaaff000000000000aa00aa00aa00aa
  | 4, 10 => 0xff00ff00ff0fff0fffeeffeeffaaffaaffff0000ffffff00ffffaaaacccc8888fffcfffcfffcfffc1111111155555555f0f0f0f000f000f0eeeeeeeee0e0e0e0
  | 4, 11 => 0xffff00000000fff0fff0ff00ff000f0f0f0f0000000000000000ff000000ff00ff00ff33ff33f1f1f1f1f1f1f1f10a000a000a000a00fffffafafffffafa
  | 4, 12 => 0xaaaaaaaaeeeeeeee550055000000000000000000000033330000aa000000aa00cccccccceeeeeeee33003300330033002222222222222222ffffffff0f000f00
  | 4, 13 => 0xff00ee00ff00ee00fffffffffffff0f0ffccffccffcc00001155115511551155fffefffefffefffefff0fff0fff00000ffffffff22222222ff88ff88ff88ff88
  | 4, 14 => 0xaaaaaaaabbbbbbbbeeaaeeaaeeaaeeaaffffffffeeaaeeaaffccff00cccc0000ffffaaaaaaaaaaaa0000000000ffffff0000000011111111ffffffff0000ff00
  | 4, 15 => 0xffffffff0a0a0a0affcceeccffcceecc0000000000000f0fffff0000ffffaaaaff00ff0088008800ffccffcceecceeccfffffffffffffafa0055005555555555
  | 5, 0 => 0x4400440044004400fffffaf0fffffaf0fffafffaffaaffaa55555555444444440003000300030003ffffffffffffaa000000ffff0000aaaaffffffffcccc0000
  | 5, 1 => 0xa0aaa0aaa0aaa0aafffffffafffffffa0000550000005500ffa0ffa0ffa0ffa0aaff00ffaaff00ffa0ffa0ffa0ffa0ffcceecceecceeccee00fa00fa00fa00fa
  | 5, 2 => 0x3300333333333300ff00aa00ff00aafffffffffaf0faf000000000ffffaaaa00000000330033000505050555555555eeeeeeeeaaaaaaaaffffffff00aa00aa
  | 5, 3 => 0xcccccccc00cc00cc0011001100110011ffff0000ffff5555ff0fff0fff00ff00ccddccddccddccddfafafafaaaaaaaaaffffffffeecceeccffff0055ffff0055
  | 5, 4 => 0xfff0fff0ffff00aaffff00aaffff0000ffff33330000ffaa0000ffaaff22ff22ff22ff220000005500000055bbaabbaabbaabbaa4444444444444444
  | 5, 5 => 0xff00ff00ff00ffffffffffffffffeeeeccccccccddddddddff00aa00aa00aa0011ff11ff11ff11ffff00ff00ee00ee00eeeeaaaaeeeeaaaaaaaaffffaaaaaaaa
  | 5, 6 => 0xffffffffffffffcc3333333322222222ffffffffcc00cc00ffffffff5555000000000000000f000f005f005f005f005fffaaffaaffaaaaaa000000005555ffff
  | 5, 7 => 0xee00aa00ee00aa00ffffffffa0a0a0a0ff00ffffff00ff00aaeeaaeeaaeeaaeeccccddddccccdddd0000000f0000000f1111555511115555aafaaafaaafaaafa
  | 5, 8 => 0x550055fff0fff0fff0f0f0ff00ff00ff55ff55aaaa00aaaaaa00aa00ff00ff00cc00ccffffffffffccff000033003300ff00ff0000003300000033
  | 5, 9 => 0xffffffffffffffaafffffffffffafffa3322332233223322ffffff00ffffcc00000000ff0000ffffaaffaaff00000000ffffffffffaaaaaaffccffccf0c0f0c0
  | 5, 10 => 0xffffffffeeeeaaaaffffffff55005500f0f0f0f0fff0fff0ffffffff00ff0000ccff00ffccff00ffffffffffffaaff00ffffff00cccccc00aaaaaaaaaaaaffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x38040040d400c0c02800400c0b02809402004004074018040040540080400400400c02004004
  | 5, 0, 0 => 0x58280202701540e02004004055098080102501541600c24004235058080100108941600c2100420507c080100100141602004078055010010141d03d4160201c06c05502004004050694160640400418505c080100101541600c150501350480801011015408010100140f5
  | 5, 0, 1 => 0xd40302c0a015416064390040550e012020010154160dc010143050d8040040507541c004050c00f50d41201001015434064040040050d008010000cd403030320b800505831004050c14030bc2e0140f503803054010354160102d0042c50582b0a801015403020150a40f5
  | 5, 0, 2 => 0xc060542e0254080042c1280f5124030bc2e01541602004004485058080100111d41611815114055058031100101540302c4300409505803090011094120203b10405500c3610001015416020040041350fc080f82e01543d0203c004055058080ec3a0154160640406c055
  | 5, 0, 3 => 0xc57048150814160542e1585550380400405075454010010143050580813c010154080100108c0f500c080b85303d416118150b852505851118150154160201c004095058500042012941613c01014305010050cc3003d4160104e0143050584d0040512944c010010144b5
  | 5, 0, 4 => 0xc020542e00141617c0406c055058190100102541602004024335058461782e0154161340404405500c0b1700102545d048150b8205048041702e08141600c2a014335020040442c03d45b0200400400505803054290c14161682f0b80550580801001165408160010b00f5
  | 5, 0, 5 => 0xc120200a015402054040b8005058080040519d416020660040550580818c010b141619401014305058080106401541618c010b0305058080100114940802c04004095058500101108140801001014625020040044203d4160206100405500c150b8070c141600c08180535
  | 5, 0, 6 => 0xc121b8010154160206d0042c50203b1042c03d46c00c151ac1350200c01001001408054040b807500c08054071a9406054040b805500c06054051a9436020040044251a404004050c141201001014305058010b04a0c1403048320b820500c0c1700100141602004004685
  | 5, 0, 7 => 0xc0b1d42e0254031502f0b8055140040042003d4161d073014305058580042c0c147202004004055048041c42e0814160a008028055058500ec41081416020040047050d40b0700101540e06404004055058080106f01541600c2e14c3050584d0ec410154030542e1580f5
  | 5, 0, 8 => 0x581913c010154160204f0143350587d004050c1416020040047c50587b01001109478020040042c5058080107a015416010011e40551e008010011dd416064040044850584d0100102543502c0401433505804004420c1416020040047650ac1202001015416010110b0305
  | 5, 0, 9 => 0x584d01001015408010010b00f50f482020010154160201b0144a5010010b03003d41600c4d02805500c080282c03d434020010004a50585f010010154160ec410b03050580302081015454020040042350588005414015403020150b87f505808010011f941700c150b8565
  | 5, 0, 10 => 0x580801001225416220080042c505803054141dd40302015004075064360100110940301815004055058040b405075416010010148750d0080101100141600c2a0042c5020040040521944900c5c0b88550580300801015416020840040550588301001015419010011080f5
  | 5, 0, 11 => 0x248910542e149490020040042c5058030282c0c14080100123c0f5058080040912948e020150b82c50580309001235458004050c00f505819010011c14030208c0140f50208b0040503d416008040040550582b1400108141600c4d228055058460542e0b141600c150502c5
  | 5, 0, 12 => 0x58030300a015408070010b00f505804264050c1416064040b405505808260410154160a801014555058040042025d416140040044250200400400259416010010b0305058041cc050c141600c082540550d0080ec41001416010011dc305058940102d0154030a893004055
  | 5, 0, 13 => 0x58040402c0c140e00c150b80d5058040b82d0b1419010010b00f5020040b03303d41600c2f27c05500c080b80727549e048150b820514012010010814030182e0149d5058032700108143422008004005020040040526d49a020580040550d0030a8010014161341c004055
  | 5, 0, 14 => 0x58150b8a60c1416020040048d5058030040529541602004004a450580328c14015416118150b8a2505803284010154160200406c0552800801001015416020390040550580406c050c143401001000305020040040903d43400c0802800505874004050c141613404014335
  | 5, 0, 15 => 0x582a0100101541f00c0800400500c57030150014162a8040040551240801001015426020042a4005058390040507541622001014305020150b80715541600c2a00405505808010052a1416020a700405505804004a20c14162202a00405524008010012894160204f044055
  | 5, 1, 0 => 0x1740c0542e00140c0105c0b80050d00807001001469020040048f50f4082ac0100141202058004055
  | 6, 0, 0 => 0x585d134150b805600c780202e014b262c43400c0800400600cb0048150b82060d01601001014306058082bc040b805605804004050c00f600c150b8230c00f60580302015004ae600090020040040550584d0105c0b805606436020040040560f4080f0150b80562b41600c082b00561b003020a30b80560d40b05401014556
  | 6, 0, 1 => 0x58b80542e0143062dc03020010140f605803020051a8b6600c12020152d4056150080542e08c5560d40302c15044056058030204000405600c0802c43004056058030202e0b09d616854020150b805605803020152a4b4605808054040b8136058080542e1f85562c4160205800405600c12020152cc056058030201504c6a6
  | 6, 0, 2 => 0x580302015014c26058500105c0b820600c080542e014c16058030205e0b8a260585a3005c0b8056058bf0202e2f89d62b403020930146a60d4bd02c2e0149d6058030b82027497600c12020150b8a2605803020152f00560d0082ec040b8006058032a8152e8056058030202f0b8056058080102e014b662e41600c24004056
  | 6, 0, 3 => 0x58030201532c2c624003020153280560d016020040040562b41600c2d00405605828020c90b8056020040b8010b00f600c080542e01c966058030201527c2c600c080542e014c86058c7020150b8c6600c0b054430b8096240030201511405605808070010142c62b40824c040b8056058c50201531005630c03020150b8776
  | 6, 0, 4 => 0x5803054b508c30605808054040b8476058030201534c056000160100101430500c08004053480f60d40302c750b8056058d11d02e01430600c080040503cd0600c08018150b8056058030201511c6a6058cf06415004056058ce020150b823605808334040b80560585d140150b8206058bd0542e0b030605803064cc004426
  | 6, 0, 5 => 0x2b403020010b00f63700302c150b805605828020010149d60580801001014db605803020150b0da6058030542e1643060584d0102e004056364030542e00030605803054d8014306058030202e35c9d630c03020150b82c6058080b809274556058bf2a8150b8d660f416020040042c63540302c153500560d00805404004006
  | 6, 0, 6 => 0x542e0b0301540f605803020e73980560d40302c150b8476394030542e014306174080542e014e46130150102e0144b600c08054e30140f6058e20200400405613003054051a84b605808070010143062b403020e13800560580337c150b805605808344580b8056058030b8de014306020150b82c1280f605803020dd0249d6
  | 6, 0, 7 => 0x5803054ca014306058040b82c27430605803020ee0149d6058030b06a274306020150b8771540f60584d0542e0144a60580305445014306058ed0207d0b805600c08054ec3ac0f605808344051a855605894010010143060d4ea02c150b8056058030542e3a430605803020150048d6038030542e0141d605803134153a0056
  | 6, 0, 8 => 0xc15004050c00f600c12020150042c600cf3020150b80063c812020040b805624803020c90b80563c4160200400405600c08054f00b00f600c080c82e1dc0f62b4160fc0800405600c080542e0b0ef60580802c040042c600c941e0080ec056058080540406c0560580805404380056058500102e00420636403020150b8006
  | 6, 0, 9 => 0x3d4030d8150040562400302015004a2600c080542e024fc600c08054dd0b00f6058fb02004004056058fa0202e0149d6058f9020040040560580801001014f860580302015024f761c803020150b8a260584f0542e01430605803020f6014d260980801001014006020150b82c1540f63d41606404004056058f402004004056
  | 6, 0, 10 => 0x5803020154082c605808010e613805600c080c82e0b00f6058080540401501600c080542e3180f60580828d000b8056058500542e0804a6058030201511405605803134153c0056058ff020040048f609803020153f80562b41600c5000420624003020150b85260580810c040b82c6058083f4150b8056048080542e080556
  | 6, 0, 11 => 0x5803020c90b87c600c08054010140f60580302015424056058031341537405616c03020150b80060589105445015086058030542c0cc30605803055070b03060584d0542e0145560580305414015066058e20c408004056058080542e0b105600c150b9040c00f6058030542e01503605808070150b8096058032c0151ac776
  | 6, 0, 12 => 0x5803021100040560590f020150e805600c120205c004056150150102e0143060d40302c2e0b09d60580813c150b805605808004050804a600c54054051a83060580343808004056058084342e430556020150102e08c0f605803250151ac136058032c01542d0a605803134320b805600c08054231a80f600c080542e1d80f6
  | 6, 0, 13 => 0x58150b8d60c115600d140641500405605803064150b8096098160100101430600c080542e4100f600c0b0542e02430605828020152d405600c080b8052749b60d40b054040146a6058030201544c05600c120203b0b805600c150b8050c062605803021121cc056058360200400405605803140153c02063c511020150b8006
  | 6, 0, 14 => 0x5808010050b03362b42b020930b80560580302015460056059170202e0149d605803140320b8206058c7020d10b805605803020152d4c66058c70201539805605803140080280560d40302c040040560580314015374206058030542e14830612403020150b8236059160b805274306058030540128830600008070010140f5
  | 6, 0, 15 => 0x43c1202015104056020150b8053905560580847c040b80560591b24415114056058030211e0040560591b474150b805605808344740146a605803020c939805605803054ba01430600c080542e1080f605808054010151c60d0160ac080040560591b468150b820600c08464010b00f62e4031505c0b805605819010010142c6
  | 6, 1, 0 => 0x5808054040b85962c403020010140f605803020150b852600c541b8150b805605803020151646a605803021210b09d60589e0542e01430605808054051a92060580330024004056020580542e0b00f600c4d0482e0149d60585001001014306058030201538c09600c080b8052c80f60580302015014a86000160ac01014305
  | 6, 1, 1 => 0x20150b06a1540f6058bf020040042c6058190100101430605808010050cc30605404004050c00f60580801001014a2605880020320b80560580302015005266058c7020150b87e605894494040b805605803020a3004056490150b80548c0f600c080542e1f00f60580302122004056058031351900405600c080c82e014e46
  | 6, 1, 2 => 0x5803065250b8056058500200400405605803054010243060592b244150b805605808054041140560d40302c150b859600ce21500800405600c080b8054a80f6020bb0102e0140f600c3605401014306058034a4150b8a2600c080b805275286150c7020150b823649c0302c150b8056058910542e1490860003502c04004055
  | 6, 1, 3 => 0xc9a020150b823605850054040b80960580305532014306058031406e00405605803140150246a605803004054c43064c003020150b805600c0b0542e0b12f600c080b92e0140f6058150b80521c5560582b02015380056058031411900420605803020150152d60584d054051a8556058150b8050c12c600c500482e0809d6
  | 6, 1, 4 => 0x5850054201a85564dc03140154d8206058030646e004056058150b8050c1356058030206e014336058030204f00405600c0b0545c0b8096058b80202e0b09d6058030200a01400600c083842e0b0d061b0030542e0143060580315c150b030600c78140150b820600d34020150b8236058084cc150b82c60580813c150146a6
  | 6, 1, 5 => 0x58034ed380b805600c940203b0140f6058030200101531605803020054e89d600c0c0542e00030600c540202e0b09d6058080100101409605803020150b868605803021390040560591b244150b852600c080b8a22740f605803064150040d60d403048150b82061240302015004056058081d1380b805609803020152a4006
  | 6, 1, 6 => 0x5803020150b13f6058030213e00405605808184150b805600c08054051a862600c080542e1f80f61b003020150b8056058280203b0b805620078020150b8056058fa020150b82c6058083302e0153d605803020154f02c600ca0140150b8206058034a4150b8096058030202e2892a6058280205c0040560580400405000306
  | 6, 1, 7 => 0xc080540101541605803020d12d405605803020151486a6058030202e5009d631c080542e0b00f600c36020150b8426058031782e01430600c690542e0143062b41600cb3014306058034940101430605808330010145560200b054040b8096020150102e01462605803020d12cc0560585d0542e1dc30600c0802c150246a6
  | 6, 1, 8 => 0xcc01702e08c0f65101600c01014306058030900101420624003020150b823600c08055430140f62e40302c430b80560580801001015066000160204f004055058032a8150040560594202004004056058041702e0b0306000160102e0b405505808054040b852600019010010140f500008010050cc0f505850010710b8206
  | 6, 1, 9 => 0xc010143003d486058030212500405600ca0020153b10a600c080542e0b09b6058650542e01430605803020010b147605803020cc044056058c7134150b805605803020150b94660580801011014206058030200101545600c083242e0b00f60001601010014305058630542e0b0306058080549f0145560585d0542e0b0306
  | 6, 1, 10 => 0x5402004004055058030214f0040962b408004051540f600c080042c2740f6130160100101430605803134c90b8056058030214e00405605803020152d47e605803020240042c6058030546b04d06605803534150b94c6058030205e0b805600c080b8092740f6058030214b0042c605803020150b94a652403020150b8056
  | 6, 1, 11 => 0x5808198150b8056058c7140150b82060580802c5800405655003020154d8eb600c780b8052743060580818c150b82c605803344730143060582854c080540562dc1600c01014306058911782e015086240030201538c056058030542e54951600c54020152d4236059500102e014306058030a8150040560d0030b800274306
  | 6, 1, 12 => 0x48080542e0153d6058080542e0146760582b140080040560580813c0400405603803064150b8056058084a404004056058080540400409656082020150b82c6058040b8010b030605957020150b805600c150b82d0140f609816020042a405605803134010149d6059560202e0149d61b003054051a830605803021550b8056
  | 6, 1, 13 => 0x1b003020150b81360480805401014556058f20200439805605808540040b805605808054040b86861c8030542e0143060d4bf02c150b8d66058030040534830624003020153c02c6020150b8053bc55600016010010141d500d0d0b9590c00f600c15040050c00f6130160200400405605803140c90b820605916020150b82c6
  | 6, 1, 14 => 0x3fc08010010140f6059250100101430646c12244150b805600c12054051a83062b41600c0800477605803140010809d60210d004051540f6058150b82c1283060d40302c1500409600c080542e0b12862b41600c010b030605808010010152f60580801001015316240080542e0b055600c0c0545c0b800600d5a0542e014306
  | 6, 1, 15 => 0xc084342e4300f600c120207100405600ca00202e0149d600c08030150006a60580306415004186058150b8770c055600c080042c56c0f605c030201500405605803054ec3ac3062c41600c2a00405600c12020150440561a4150102e014306058084340101505600c08054100140f60591b2445e0b8056048150102e014306
  | 6, 2, 0 => 0x58035840101430600c15004050740f6058030bc2e014db600c08055600155f60580315c0c05405605803578155740560d40b0b80527455605803054f00b0306058030c82e1dc30605803020051a95c62b41600c080042c600c08054b30b00f62f4120202e0149d6000190d8040040550200c054040b800600c08054010141a6
  | 6, 2, 1 => 0x5803434010b0306020150b80015496605963020580040560585a02015004056058030205e0146a60d0bd020150b80060580849404004056058150b82c0c0556058030656200405607c1600c0800405600c08054b50b00f6058030203b398056058280542e0143060d40302cdd0149d60d003020150b80760001600c08054295
  | 6, 2, 2 => 0x58030210d2cd0c600c121b8150b8056058bd388080b805605803134152d405605803020150b165630008010010140f6058030210d004776058081b4150b82c60001600c2f0b805500c153b10a0c00f605964020150b87762b41600c19004426058030c82e0b0306058030201507805605808178040b805605803054dd0b0306
  | 6, 2, 3 => 0x5964020150b82c600c12021670b80560d416020040042c605808010010154c6058280201559805600003018150b8055058080542e0b0556059570202e014b660f416020ab00405600cc01702e014626058030542e1d83062c416220080040560580305401014306058030542e024976058030216100405600c120542e548306
  | 6, 2, 4 => 0x58150b82025c556058030542e41030605803578155a405600c12021680b80560d003020001a89d6058031709f014db600cc002c430b805624003020150b87c60580c0105c0b80560d0160201c0040560210d160010140f60d40302c15014f760590f020d110405600003020150b8075200080542e0140f60380302015004056
  | 6, 2, 5 => 0x58030650d00442656016020040042c6058035b04d05405600c12020150b9526058030542d0042c60580358c6e0b959605808344041cc05605882020040040560585d030150b80560d40b070150b8056000160700101430505803140152d420600c080542e5ac0f600d250b8055a80f60d0080102e0009d61c91b244150b8056
  | 6, 2, 6 => 0x58f4468150b82061c808054040b80561c803020150146a605803020150b90463c8080102e0b00f6058030542e108306058c70201527c056058030202e2349d6058080542e35c55605803464010b030605803020155b82c605803020151145260f403020010140f600c780542e1dc30605803020153c0d7605803020d10156d6
  | 6, 2, 7 => 0x58f2134040b8056058ea020150b82362b416020040042c6058030542e1f030600c0b244150b8096058030216f0040560d003064150040060d0030201500033605803064150b84862c41600c01014306058080ec410142060d40302c150b823600c780542e0b0306150080542e0152c6058580542e0b0306058030b8052c8306
  | 6, 2, 8 => 0x140150102e0800f604808054040146a6058280201504405600c50054201a80f607c1602004004056058150b06a0c05565c4160200400405605880020a30b8056058040b40101430600c78020150b877600c2e0149d0c00f6059610100101430605819010010141d605828054051a8306058085c0040040560d40304815004056
  | 6, 2, 9 => 0x4dc03020155d40562c41600c0800405600c08170010b00f600d740542e014fc605803020150b973600c120200400405600c08054fe015726058030542e1e405605808054043b0eb62c403020bb0b8006058030b8054a8306058bb0102e014306240030202e2889d60580338819004056058033880801433600c36054010141d6
  | 6, 2, 10 => 0x58030641506c056059790202e014b260580302178004056058085840400405605828020150146a62b4030203e0b805605977020150b805600ca0020150b877605803021381cc05600c94048151ac056058f2140040b820600c080ec2e0b00f6058150b8050c17661c803021680b8056058031ec150b84260d40302c1538c056
  | 6, 2, 11 => 0x16020010b04a5058030542e54809605808010010150c605803020155ec056058031343b0b805605803020af0040560ac12020150b805605808434040042c6058033442e014306058030214f004056058031345c004056058030217a0b805605803054e6014306020040040503cfc600c08330010140f6058080102d004056
  | 6, 2, 12 => 0x6902004004055130030542e5480060580302001014b6605803020151d86a6000120200400405543c08054410b00f60d416020010144a6058080542e0157d60d40b0542e0b0556058080542e01576600c08054f00149b624003020c90b82c6058030b8a2274306058030201500413605803020010157c600ca0020150b82c6
  | 6, 2, 13 => 0x58031403b0b8206058080b8052751c60580809001014556058030a90d0b959600c08054053680f6058030542e1f83062b403020930040565f8080542e0140f60584d02004004056058031405c00420605808010710b82c600cc00485c0b80560f408010010140f6020150b8051549b6058032503b01430605808054040b8766
  | 6, 2, 14 => 0x5803134150246a605803020150044860580801001015726058c70542e0b03060580302015004476058035fc150b80560d0160640400405605803020cd0040560d0160200401433605808054040b904600c540542e08c3060590f1341510405605803494010141d605803020154106a600c9a0210d0b959605803030320b8056
  | 6, 2, 15 => 0xc9402c150b80962e4160200400405600c78020151dc6a6058030205e114056058033e4080ec05605808055820b82c605803055430143060585d020150b940605981020150b80562c41600c080050c605980020150b80560591b244150b87c60584d054040b8096058031702e0b0db600016010050cc305058034ec5c0b8056
  | 6, 3, 0 => 0x580325015574056058083442e0153d600c0c244150b8006058080118500405605808054e60153d600c9a140150b820613003054010144b605803020150b87e60d00315c080540060585002004004206134120542e0145560d40302c150b904605984020150b8056058033242e0b030605803021830b82c61e008054040b8776
  | 6, 3, 1 => 0x2c41602004004056058500201c0040560001600c080b853505803020150b98661e008054040b82c6124030b80527430600c78020150b06a60580834401014556058150102e1e4056058030b8092743060582b02001014d0605803054790146a6058540200400405600c54020150b8236058030201541c8d60590f14015104206
  | 6, 3, 2 => 0xc1541c050c00f60591b24415398056140120542e080556058030544e014306020150b8054140f60580801001014eb6059250101001430630c03020150b8a260580317c150b805605803620150b94c605808054040b87c6020150b8051552862b416004050c0556058030201561c056058030042c27430605803020151f06a6
  | 6, 3, 3 => 0x5828250151ac056058bd020e60149d6124030202e0149d600c080542e0158b605803020430042c605803004050c1486058030218a014da639403020150b8236058280200400405605803020d10440560580801143014d26058d10102e0143060591b244d10b805605803344051a830605815010e601430600d890542e014306
  | 6, 3, 4 => 0x58151f42e01430600016020580042c505803020d10146a60580805404398056058030201563c2c624003140150b82060d05d020150b80060591b638150b805605803020010158d600c150b82c0c00f6058080542e29915600c78020150b98c600c0802c150b8596058084940404005605803020600149d60d0080105c0b8006
  | 6, 3, 5 => 0x5803021950b805605803021940b8056058ff01001014306058030542e64c3060580364815398056150080542e0b05560582b020010150c605803644080540560584d011900b805600c54054010143061c80302015328056124030201527c05600c080540108c0f605808344040b8056058030205e0b852605803020c90b8d76
  | 6, 3, 6 => 0x27812020150b80561401202004004056058283005c0b8056058034342e43030600c08380052740f600c080542e0b00f60583f0542e01430605808658d10b805600c54020150b8c66058032a82e0149d6058086581539805613003134150b805600c080b8052754160d40b0540400405605803250151ac766058190d804004056
  | 6, 3, 7 => 0x58030201566c056058036682e0143060d0080102e00400600c540201508c6a6058bf020150b8a6605803054b50b030605808054040b87e6058080542e5005560580302015664056058ce020150b82c6058bd020150b8096058080700101400605803020151f86a605803660150b94c605803021970b95b62805d020150b8056
  | 6, 3, 8 => 0xf403020010140060580302015004596058c001001014306058030a82e0149d60583f020150b80560d4160200404405600c060542e0152f600c941e0151ac77600c190542e1080f60580313415598056058083447400405605803020320b940600016020040442c500c94030150b800615008054040b823603803054010141d6
  | 6, 3, 9 => 0x58080101b0b80560584d0542e0153d6058080102e0249d6058800542e01430605803020091a89d60d0150b8000c055600c941e0151ac2c60580810c040b8096020150042c1540f6058030210d0159c60d0080542e0004a605803020a30b877600c080542e35c0f6020150b8091540f60580325125004056020150b82c4f40f6
  | 6, 3, 10 => 0x58ed020740b805600c083242e0149b6054040b82c0c00f6000160200400442546c910542e0b00f600c150b06a0c00f6059a00202e0149d60584d054010145560585d0559f0143060581914004004056058500200401433605803020a30b82c600c9a0201532c0560599e020150b805605803020150b99d60590d16001014306
  | 6, 3, 11 => 0x58030542e1081d6058500542e0813d605803021950146a60d00302015374006058030203b015066059a4020150b9a362f4080b82c2740f605880020150b8056058080542e015a260f41600c010143060580813c1500405605808344040146a600c08054110b00f60d003020153c00060580302001015a1616c0302015004006
  | 6, 3, 12 => 0x1c8bf020150b8d6600c78020150b94060585d0201567c05605828021a50b805600c080542e0148660580317c1506c056058030641500409605c030202e0149d605803020150243360d003020320b80063e8080542e0140f659078020150b8056058f20102e0b03060f482020150b805605803134150440560585a0b805274306
  | 6, 3, 13 => 0x5803021aa0149d60580467c01014306058030640101531605803020050cd316059a9020150b8056550160200400405605803021070153162b43f020e10b805605803020156a0056058bd1342e0149d60580801001015a7605803020150b9a66020150102e0b00f605803250d11ac056130030542e01487600c080542c1a80f6
  | 6, 3, 14 => 0x5803494050cc3062b403140e10b820605803020151802c605803021430b09d600c0802c1500409612403020150b82c600c08054010146260585a0202e0149d60584d054040b805600c08054011080f6058030200a014206280080542e01455605803134150146a605808010ec0042c600c086ac010140f605803668051a8306
  | 6, 3, 15 => 0xc080542e6300f6058030ec2e0b030600c08090010140f6058033005c39805605964020150b8ae60f4080100101400605803020156b405600c0852c010140f605803020150b9ac605803170010b0306058030201500452600c190d8150b842605803140710042060583f020150146a600ca0020320b8056058fa020152cc056
  | 6, 4, 0 => 0x24803020150b852600c54020150b87e656016020ab00405605828020156bc05605803021ae0040560d00302119004006058084e0040b805605880054051a8306058aa0542e1040560580333001014306058030b80527430605819010010140060580801005000336058080119f00405605804004050803060585a0201527c056
  | 6, 4, 1 => 0xdb31e008004056150c7020150b82c605803054cb01430605803020156c82c605808010010b0306058030549f014306058030202e015b162b41600c080048d6058690200400405600c0b0542e0252f6059b0244150b805600c12020150b8236058032a8150b82c6058030652500405616c16020040040560580302125014336
  | 6, 4, 2 => 0x30c030542e0143060f4160100101430600cc01505c0b823605880020150146a60d008054001a855605803021b50b805600db4020150b800605803020cc004056058030214e01531605808210150b80560590f054410b0306058033005c0b87e605880020150b81360580801001015a160580354001014306058030a81541c056
  | 6, 4, 3 => 0x510030200b004056058030215000405600c9a020150b82c6020150102c1a80f605803020156d82c605828020dd0149d6058030201527c05605924054f0014306058030a8150b82c60583f0201538005605803141680b8206058030211906c056058030c99f01430605803008150b805600c080542e2889b60580305405368306
  | 6, 4, 4 => 0xc940546b0b00f6058086e0040b805605803054051a8876058030203267c0560584d054040146a60580818c0101430600c12468150b8206000160203b1042c50585d020a30b8056058030202e14d31600c08010010b00f605803064150b87060d4030482e0149d6058086dc040040560580315c08054096058080542e234556
  | 6, 4, 5 => 0x58430102e014306059ba020150b82c6058080542e015b9605803021ad014b66000160102d0040554dc03020fe0149d624003020153c0a260580313404004056240030542e0b030605924020153c0056059250119f0b805600c3602015004426058cf020150b80560d4160203b104056058150102e0148760580302060004056
  | 6, 4, 6 => 0x580302001015bd600008010010b00f500c080542e23c0f6059250102e0b030605888020150b82c62b41600c190042c62b41600c080b03360d003021830b8006058c502015104056058150b8050c10560582802015014f7624003020150b8776240080542e28855605803250156f020600c0803015004006058f46ec150b8d66
  | 6, 4, 7 => 0x5803021c1004056058080b805275c0600c080542e015bf60582b0210d0b90c60585d020150b8096590080542e0140f600c080542e0b01a60d408010010140f60d0c7020150b8006058030202e04c9d600cc01702e0b00f605803021be0152a6058030205e004056058080105c0b809605808054040b889605808004050b04a6
  | 6, 4, 8 => 0x5828064150b8056058150b8a20c055605803020151bc056058fa0202e5653160582b140150b82060585a020150b82c605808494040b82c600c150b8000c09660d003020c90b800605803021c400405605803054f02883062b41600c08004a2600c0870c010140f60580302001708056000161340400405505c030542e080976
  | 6, 4, 9 => 0x5c40302c150b80960d003020010009d6058080540427c0560591b020040042c6058030305c004056058030650d0042c6058030210d0b033605916021430149d6058030a82e00405600c54020152d42c605803020d16bc05605803020150b9c66059c5020150b8056058030210d41c2c605802054040b80560580800405128306
  | 6, 4, 10 => 0x58bf0542e2f8306130030b8052744b60580302015015c760d0030201563c0060580348405274306058080102e004096160150b8050c00f605808010010151563005402004004056058030542e0b03060580302015004706058080542e2f9156058030211200405605880250151ac0560208b0542e0140f60580302015289656
  | 6, 4, 11 => 0x58080542e0244a62b41600c08004096059ba020150b06a605803021cb0149d61c803020150040560580302015015ca62b4030d80800405605808030040040560580839805274556058bf0100101430646c90244150b82c6058037245c0b8056058037200800405605803090150b88d60580828c2e014556058030210d004a26
  | 6, 4, 12 => 0x24003020150b06a6058b002004004056058080102e0b0d2600c50054010800f60d4bd02c150b8056058150042c0c0556058910542e0b1086020150102e23c0f6058280540101430630c03020150b9cd6058150b8090c055600d34020150b98c6058150b82c0c13d600c54250150b82360580302001730056058030201b0149d6
  | 6, 4, 13 => 0x2c41600c0801433674c1600c0800405600c2a24c150b8056058b80b80527430605803021d20b82c6020150102e015d160d403048150b82c6059250b805128306058037400101430605803020153c009600ce10b8050c0d0605803140150b856605803020054049d6058150b9cf01430624008054040b82c605803021ce0b8056
  | 6, 4, 14 => 0x58c7020150b88d605808070153980560d003020152d40060580805460014556058150102e1dc30605803054771a83060580302015374096058030210d004096124080542e014556058280201500405605803020d1014f76058030201553805605803054110b030605803135a50b805600c360210d0040562c41600c19004056
  | 6, 4, 15 => 0x58030542c1a8306059243242e01430605803054054fc306058084942e0144a605803021d00040560d40b0102e0149d6059d6020150b80560d40302c051a89d605957020d10b805605803388082cc0560580302015754056058bd0b82c27430605808070d10b805605803020320b809605803055d401430600c540b805274306
  | 6, 5, 0 => 0x58030641539805605808010110142c6058aa0542e01455605803020710042c6020150b8051554165c403030150b800605803020750b87762b41600c2a004056058030201500476605803020155b8096020150102e00096600c08054001a89660580816001014306058033002f0b805600c08054f0015416058150102e0b0306
  | 6, 5, 1 => 0x3c5d7020150b8be600c540201527c0560580306415004486058031341500409605808054040b82c6058030202e1649d60d40302c1501433605803020750b82c624003020c90b8a2600c150b8050c09b605803020150b06a605924020c90b805605803020150b80d600c0824c2e014d06059c80200400405605803064d10b8056
  | 6, 5, 2 => 0x2b42b020010140f6058150102e0809760202e0b09d1540f6058bf020152f86a6058080101101430605803054201a897605803055d901430600c780201500477605803021670b87760580302119004096058030542e630306059b0474150b8056058030900101430600c540201532c05605803021d80b80560589e140150b8206
  | 6, 5, 3 => 0x580376c150b805600c080557501572600c080542e0149b605803020151e8056058ea020150b82c605808010010b1da6058034942d00405605803020010154764dc16020040042c605803054011e405600c78020150b809605803020450149d60d0f2020040b8006058033005c27c05600c083742c2740f60582a0542e014556
  | 6, 5, 4 => 0x580813c2e0149d6058800546b015066058033242e288306130030542e0b04b677403020150b805605808010a90042c605803021680b82c600c08055360b1726059160542e014306058030202400405605803134dd0149d605808054091a855600c080542e001dc60584d0b80527455600c78020150042c605803021670b82c6
  | 6, 5, 5 => 0x5803020152d48d60d0030203b0b800605803020154842c6058150102c1a830605803021121380560d0030205c00400600c080542c3dc0f605803020153802c60d0032a8150b80060d40302c150b8d76058cf0542e0141d600c080542e7780f600008160010140f500c150b8050c1286058033440101430600c08004053f1486
  | 6, 5, 6 => 0xd0030a8150b800646c910542e0149b67840302c150b80560584d070150b805605808780040b805600c0802c2e0249d600c080542e01528600c080b80527462605803135900040562b41600c010143060580313415014f7605803020d100405605c080542e01455605803010010b0306059b077c150b80560201c0542e0b00f6
  | 6, 5, 7 => 0x5803054055943060d016020040042c605803790d11cc0560d40315c0b05405605808010010b00f600c190542e0b00f600c080040556c0f60d10f02015104006058030205c06c05626808160150b80560582a160150b8056058030202e1489d6059e302015398056124031702e014db60001600c080282c505803021e20b8056
  | 6, 5, 8 => 0x16020040047750580302015015e8679c1602004004056020150102e0149b600c08054051a89b6124c7020150b805600c08384e0014d0600c54020150b8776058080102e015e6600c540201500423605803020d1015e5600016010010b0305058c7020150b8096058081606e00405605803020150047e605803054054e8306
  | 6, 5, 9 => 0x16020040042c500c086282e0140f60583f02001014d0605803020150b9ea60d088020150b80060580807001014206058032a9830b805605803020150153a6058083442e015e96561d70542e0b030605808090040040560585d020150b8136058030542e500306058034ed900b805605803020c90b80960580317c15004056
  | 6, 5, 10 => 0x3701600c080040562c403020e10b90c60001618c01014305058030542e0b01d600c150042c0c00f60588b0542e01430605803020150b940605803020157b0056058037ac0101430605803270150b820600c150b8090c00f605803020980b8056058940200400477605803020010249d600c082ac010140f6058c74942e014306
  | 6, 5, 11 => 0x14012054040b820605803021eb00405600c50048150806a60d4120542e0145560580302143014b26058030559f0b1ef62b41601001014306058080542e015ee605803020151142c6058c7021250b805605894020040042c60580834404004056058fa0202e0b09d6058083442e0157d6058080ec410142c605803020057b49d6
  | 6, 5, 12 => 0x7c803020150b80560d016020010144a605803020152cc096058ed020040b805605803021f10b8056058740542e01430600c19054011080f600d5a020150b96b6058031341500405605956020150b80567c003020150b80564dc08054fe014556058080ec4101430600c080302e0009d600c08054010b00f600c190542e014866
  | 6, 5, 13 => 0x5803021380040560580813c5c0b8056058030a81563c05600c08628051a80f605803020157d805605803021f539805612403020152d4056058080542e04c55600ca00542e0143060580801001015f46059f3020150b80560001600405128305059e3134150b8056058036cc0800405600c54020150153f60583f02015004056
  | 6, 5, 14 => 0x58030546b1dd06605803020152e82c605803494b5014306058030202e015f960d0080542e0013d605803021f800405605808054040b94067dc1600c0800405605803020155006a6058080101b004056059160202e0b09d6058080b8052d855605803020320b81360585a1702e014db60580320c1500405609816020040042c6
  | 6, 5, 15 => 0x2015010010b00f6058030546b0b1066130150b80512c5567ec03020150b805600c0805401014866020150102e0240f60d4160ac0800405600c08054091a80f60580360c2e014306058280207d004056059fa020150b8056268ce020150b805605880020150040560d0080540100055605819010010142060580801005080336
  | 6, 6, 0 => 0x58080542e0b12c60d0bd0202e0009d60582e0b09d0c055624003020150b9de60d40302c155b8056058280b80527430605803020150b8a460d0030201504400605803021252d4056058030201532c2360580813c2e0040560d0150102e000306059fc0542e0143060d11b244150b80060d003054001a830605819020040042c6
  | 6, 6, 1 => 0x59f3020150146a605803021fd00405600c190d815004426058030542d0141d6058cf064150b8056058030542e234306058080542e1dd356058034959f00405605803790d10b805612403020150b8856058033742c2743060580305401014876058080541b0145561b003020150b877605803021b80040560584d05404004056
  | 6, 6, 2 => 0x240030542e2883062b40315008004056058030558f01430605803056010143060580302001016006058081d02e014b6605803494010b0306058080542e0b135605808160010140f605808054047d8056058280202e0149d605808054054045561b003020150b82c60580310c0101430605803021ff004056059fe020150b8056
  | 6, 6, 3 => 0x2b41600c010141d605803020750b8ae605803250151ad406058030205e0b82c605803284150b805605803021250042c6058030202e1d89d60581c0542e0b030628008054040b8056150150b8050c0556058030202a00405600ca0020150146a6058033886e0b8056058030542c3dc30600c08435070140f605803808150b8056
  | 6, 6, 4 => 0x58030b8790149d6058150b8050c11c6058cf0201500405605803020cc00442605a034a4150b805605815114050c055600c780202e1dc9d605808054040b8a4600c540210d0040560585a020152d405600016010110143050200b10c040b80560d0160200404405624003020150b8a26058ce0542e01430605803135f50b8056
  | 6, 6, 5 => 0x58030202e01605605803020010b0d06058033980527430605808118150b80560580328c2e0143060d00302004004006058030542e014a5605803020d16b405600c080542e002046058080544501455605828020051a89d60580302015050056058087f4040040560d008054040006a600c780202e0b09d60591b02004004a26
  | 6, 6, 6 => 0x3d4160200400405605803020e60149d61245a020150b805605803250150b405605803020a30b8056058030201538c2c6058080102e016086058080b80527576605a070202e014d2624003020150042c6058030200101606605808054040b88d646c90244150b8a26058037240800405605803020152346a60d003250151ac006
  | 6, 6, 7 => 0xd0033005c0b8006058030200a0142c624008054040b8a26058460542e01508600ca0250151ac0568281600c080042c624003020152886a605803022090b80560003402004004005058150b8520c055605808004050004a60582806415004056058280201501433605803054011dc306058030200406c056058910542e289086
  | 6, 6, 8 => 0x58880a8150b8056058080542e148556058030202e1f89d600c080540100096605803020153c05260580305460014306020150b8051885560580350c05274306058030547301430605803021d20b8a26124030542e01430600c080542e834f86058030205e8300560592518c0101430605808010010160b6058043b001014306
  | 6, 6, 9 => 0x591b118150b805605803140150044260580328c051a830605a0f05441014306058bd020d10b80560580302015180056058150102e288306058bd0201539805605803054a21a830612403020150b8056058084946300405675c080542e0b20e60580801001014776000160200406c055058030200a01430600c540202e08c9d6
  | 6, 6, 10 => 0x580828c040b8056058032a8150b805605803020a30146a60d40302c152cc05600c2e0b09d0c00f605a0f02015104056059240100101430624803020150b82c62b403020932cc05605808054051a91c6058030201584005600c541702e014db6058bf02015004be60580829c150b80560580305401080976150c70542e014306
  | 6, 6, 11 => 0x58030a8150b8056058030542e016136058030549901430600c080b82c2740f605a120102e01430605803022110b805605803064150b4056059240200400405605808010010149660582815c08054056000160ec41014305058034a4150b8d7605808004054c45560d0160203b10405605808010e60149d60580801001014306
  | 6, 6, 12 => 0x58030559f0141d612403020150146a6058880542e0143062b41600c050cc3060591602001014d260200c0542e00055605803064d100405605803020d1014336058031342e0149d60580325015850056058033005c0b88d6059ba0542e0143060d003020152e80060585e0b8050c055605803021680b8a2605925004050c0556
  | 6, 6, 13 => 0x580302001015e66058ea020150b8096058080100101508605808010110140065500302015858006058081782e01455605803020150156d60580354c08054056058084940101455605803020c911405605803020158540560580302073014b66058030205e3c005612408054040b805605a12020040b805600c69020150b88f6
  | 6, 6, 14 => 0xd4161400400405605803020156a8056058800202e0149d60d0080b80027455605803301380b8056058bd134150b80560591b01001014306058aa054040b8056058032a8150146a639403020150b9de6058c50201585c0560585a0542e014306059250102e01430600016020150b8a65208032a8150b80562f4080542e0b00f6
  | 6, 6, 15 => 0xd01600c2a0040561e05d020150b877605803134051a89d6059ba054051a83060582a054040b8056058030a8150146a6020040b82c2740f600c080b06a2740f607c03020150b800605803250a31ac056058cf054010141d60585a020150b805605808494040b805605808344730145560d003020dd0009d6058080542e860056
  | 6, 7, 0 => 0x58030542e0161a6058f20204f0b805600c19054010b00f60d008070150b800600c080542c0cc0f61e05d020150b82c605804004050c04b6058040b8053483060580315c083440560d00302015000f761a408054040b88f60f4082ac150b800686490244150b8056058030b80527487604808160150b80560584d0102e0149d6
  | 6, 7, 1 => 0x58080105c3980560d003064150b800605828020320b80560d0162200800405605808010010144b605a1c020d10b805605828020153740560580327c0527430686c03020150b800605803134150143360001600c2a00405505925010051a830605803578151ac05605828020153c005605803301b80b8056058037482e014306
  | 6, 7, 2 => 0x87c9000c08004056058031d42e014306058030b8052d830605a1e020150b805607c08054040b8006058030209f0149d6124033005c0b80560585d020d10b8056058080542e0161d60585a020150146a60580801001014b460585d0201539805605808494040146a605808344741cc056058040b82d014306059160202e0152a6
  | 6, 7, 3 => 0xc57020150b00f605803020d13a00562c41602001014556058150b87901455600c78020320b87760d00305401000306058080ec4101400605808010e600405600016118150b805505828021190040560001600c1505005505a20020150b80561e0080542e1dc556058080101001430600c080542e1dce46058080102e0b4056
  | 6, 7, 4 => 0xc080542e01622605803020d13c00560580302015884056058030541b01430605808010010141d60580328c6b0150660580315c4d054056058d10b8050c055605815398050c0556059160201550c056058034942e0141d6058083442e0144a6058032501505005605808054e60144a605828020e70b805600c154d8050c1726
  | 6, 7, 5 => 0x1600c0a014305174080542e0b00f6058030201506c056058030203239805600c080b80027496605a1c134150b805605803020d13740560d01600c08028056058030201572c056020041702e0b00f60580305405404306058083442e014556058030641567c05605808054e6014556
  | 7, 0, 0 => 0x4dc03020150040503dc1650808244150b805705803250151ac0503dc1600c08894150b805705803020240b805275c03020150b80503d72700008070150b80503d80330078020150b805705850020150b8054f5c34058030200400405705803020150b805891c1600c080542e0160470d403140120542e015c00058030202e1dc9d688c1600c150b8050c1c35058030b805274307
  | 7, 0, 1 => 0x2e403020150b80503dcb1058030201563c0570589000c150b8050c1c1646c910542e014a27058080542e01627155c16048080542e014557058030201500405839cd505803020150b8777058500201500405155c3405803250151ac057058030542e01430419c1689803020150b80570d40302c150102e015c16508030542e0143070001600c04004050c18ad00c080b8010140f7
  | 7, 0, 2 => 0xc08464150b82c03dc03020152a4010140f746c03048080542e015c1600c0850c05274d2700c50020150b82003dc00058030202e0b09d6058080542e0b030155c1600c08054f00142070001600c080540540581600c080542e0162a705803056290b8050c1e2805803020150b805705803020150b885015c1600c150b9360b030705828020150b8050c1c030542e548050c00f7
  | 7, 0, 3 => 0x5803140150146a0c1e2305803020150b80570d41600c080b805275c168b403020150b80570580375c500542e081d58058bf020150b805705803250080b877275c1600c08054e657405700000058030200a01541600c08478150b8057058038b0150b8050c1c1600c150b8050c22b75601600c2e0149d0c1c340582b020150b80570591b00c081782e015c4c00c080542e014007
  | 7, 0, 4 => 0x3064150b80503d81600c500201504405705803020153f801015c16490030540101430705803300240542e015c1600c080550b00405705803468080542e081c16140150102e0143075c41600c080542e025c168bc030542e0143073541600c080542e0b1c168b803020150b8057058030201537405081c16020150b805154fc7000160ac150b8050c181646c50244150b8057
  | 7, 0, 5 => 0x3150150b8050c181705803020150b805705803020150b805419c1600c08488150b805705803135190542e015cad00c50020e10b805705803300080b823275c1600c08344740b80572c403020150b80503dc0005808010010140f605803020320b805081c0000c080542e08c0f60580802c040b801015c1600c1905401014427058030211d0542e015d540d003020150b8007
  | 7, 0, 6 => 0xd003444080542e001c1600c08056290b805705808054040b805289c1600cc01702e0140f7058bf00c080542c1a9c1600c08054e60149d700c080542e5480503dc1600c08054052886a70580302015004050c1c03020150b8053ac0f705803140081c401015c1600c08056310b82c700c12020150b801015e30058030201500405700034058080100101581600c0828c150b8057
  | 7, 0, 7 => 0x5513700c0805536015c1600c080542e0162b700c084342e0040503dcad058030b80527430700c54020150b80536dc34058033005c0b80570003502c150102e01580000016010010143053c41600c080542e2f9c162fc08054040b82c7864168c8080542e015c1600c940202e0b09d705803020d10b805275c000d40302c150146a605803020150b805069c162f4500202e0149d7
  | 7, 0, 8 => 0x5803020158cc01015c1602c150b8050c055705a1200c150b8050c1c00561d70542e0143061301600c150b8050c1c164900302015004057058c031c150b8050c1c1600c080540101496705850020150102e015c1600d290542e01430700c083b02e0149d03dc03020150b82c1540f70580314008054051a9c160200b0542e0144a72e41600c08054b5015c1600cc0250150b8777
  | 7, 0, 9 => 0x58038d4080542e081c0005808344740b805605803020152ec2e0b1c1600c501b8150b80575601680c080542e015c1600c150b8054c430705803134150b805155c1646c03020150b823705803300940542e0b1c1600c080542e0b23470580315008054b5015cb105803020152cc057000162f4080542e0b181600c086ec2e0149d705803141190542e081c1600cc01702e014db7
  | 7, 0, 10 => 0x58038c8080542e025c3400c08054010140f713003020150b8054bdc160201500405000557058031ec0805401015c35058038d8150b80570d4031400b0542e015c1600c500542e548307058030209305401015c35058bd020150b805743c032507802015015c0005803020152d4236058030542e014304bdc030202e0142c2740f7000000580801001015416020150b8050013d7
  | 7, 0, 11 => 0x3054010143003d803020150146a03d72705a1200c080542e015c4c05803020150b80578641600c08054e3015d1b2400302015004057058b0174080542e015c03020150b8052f80f78dc1600c080542e0b1c1600c150b879014307058030204f0542e015c1600c084640101420705803021290542e015c7246c03020150b8057058031400859c2e015c1600c150b8410b0307
  | 7, 0, 12 => 0xc78020150b805081c1646c910542e01400705803054050006a0c1d3705803054ec01430705808054040b805025c1600c0802d0d00405705803054051a830419c16490150b8050c1237058038e0150b8050c1cad0582b0210d0b8057000080542e0b05503d81600c50021680b80570580302015014091a9c160a0080542e0151c700c54250080542e015c00058030542e0141d6
  | 7, 0, 13 => 0x1600c080b06a27581600c08054110140073c55875c080542e015c35020150b8051540f70580805404004050b1c000580302015114056560bf208080542e015c1600c080542e0152f705828020151702e015c16054040b80500030705803020150b8054c5c1600c500542e08055700c080b8052743003de3930c03020150b805700016250080100101583400c080542e858007
  | 7, 0, 14 => 0x5803020150b813419c1600e3c020150b80570d41600c080146a275d58058bf020150146a7058030542e8ec050c1c000584d0542e01455605808054050806a155c353c80302c150b80570d416020430102e015c1600c08054010150874dc03020154d805081c1600c088e8150b805700016020040b82c27581600cc0020150b88d705803140080542e549c00058030559f015ef6
  | 7, 0, 15 => 0x591b00c08054f00b1c16490080542e0152370594200c08054051a9c1600c080563e0b805700003020150040503d81600c500542e6f020700e3d020150b80503dc030542e0143048c0f70d40302c150b805025cb905803020150b809700cff020150b80503dc1600d250542e0143070d416020040b805275c162f4080b8050009d705808330150b805155c1600c080542e1e4057
  | 7, 1, 0 => 0x3064360542e01581646c28020150b80570580805404004050c1c1600c240542e01420705803021ab0542e0b1c1646c030540101430705803020158fc2e015c03300150b8050c00f7560080542e0145503dc16020150102e015067058030202405507015d3705803020153b0057000160204f0542e01581650808054040b805743c03048080542e015c1600c08054051a9067
  | 7, 1, 1 => 0x5803020150b82c1f9c00058030201541c2c605803020150b82c51dc03020150b8059040f700016140150b82015581600c500202e0b09d70d41600c5005401015c1600c083442e01430705803056400b8050c1c1600cc0020150b9de70580302015398050c1c1600c080542e01545724803020150b805421c1600c08054710b82070591b020150b82c155d44058030542e014307
  | 7, 1, 2 => 0x1301600c150146a0c1c35058030201541c057058030214b0542e0b1c0325008054010140f700c150b8050c00f521c1614008054040146a700c080542e0152303dc16020150b8051551578641600c0805401015c1600c08494150b80570d41600c150b82c0c1c1600c150b80553030730054020150b805155c0005803064150042c600c08054010140f3e1c0005803020150b0336
  | 7, 1, 3 => 0x54020150102e015958058150b841014307058083308b0542e015cad020150b8051540f70d41600c080542e1ddc0000c54020150146a600c080542e0b09d03dc1600c080542e0164270d01600c08054ba015c3505803064150040570d41600c08054050cdc160a0080542e00405713016054040b8050c1cad058bf00c0800405705803020240542e0b1c1600c150b952000307
  | 7, 1, 4 => 0x8641600d290542e015c1658c080542e014557058080542e01423155c160200c0542e0145572dc1600c150b8050c1c162fc150b8050c05570588200c150b8050c1c03020150b80591c0f705803020150b805919c1600e45020150b8057058080542e0b055911c1600c5002004004057058030210d05405369c03300080542e0140f705803020152a401001c1600e43020150b8057
  | 7, 1, 5 => 0x1600c080542e1498030542e014305a80f700016458080b8052758ad058030550701430705803300152d4050c1c1600c4d0542e0149d70001600c0805401289800058030542e54a48600016020150b8d645581600d630210d0040575601600c150b82c0c1c1600c94140151ac05705c03020150b80525dc0009816020040040560580802c580542e015c0000c0802c150b8096
  | 7, 1, 6 => 0xd4030200b05401015c160ac50020150b80579301600c080542e015c4c05803020150146a70580813c150102e015d5805803020150b8777058084a4150102e015c1600c080542e0b24b70591b00d290542e015e4a058030542e0143070580302129054051a9c1600c081b81500405700e36924080542e015c3505803020150b82c7058bf020150b8d603dc1600c150b82c1a8307
  | 7, 1, 7 => 0x5a3900c080542e1ddc1600d63020710b805705808054040b8054c5c1600c08054051a92f705803020150146a4c5c1600c150b8050c15f705803054010143012dc162c0080542e01455700c54140080542e015c1631c080542e014207058030542e014d20c1c9246c03020150b805700e36020150b80503dd54058030201585805713016020150102e015e4d058030542e014307
  | 7, 1, 8 => 0x58086ec150b841015d71058030542e01430705803134150b969015c030559f0b8050c00f700c080542e0156a03dc1600d700542e01430705803140150b820275c1600cb0020320b80570210d0542e0145503dc0005850020040040565601600c080542e0b1d5400c080542e0140f72b41600c150b82c0c1c00000160ac08004055058bf00c0843401015c16020150102e0152f7
  | 7, 1, 9 => 0x5803250150b80536dc160210d0542e0150570001600c151ac0541983505803020150b8d770d416020150b809155c1600cc0020150b8a273fc08054040b80503dc16494150102e01430700d11020150b80503dc1600d25054051a830705803300501702e015cad05803020150b877700c08054ec0b82c03de4a05803020150b80573c41600c08054ba015c1600c083242e014207
  | 7, 1, 10 => 0xd0160202e0149d155d3705808054043b005700c12020910542e015c1600c086ec150b82c700c080542e0b15b03dc3500c0b0542e0152f70591b00c080542e1f1cb74dc1600c08004057058080b8052745503dc168e403020150b82c7561d7140080542e015c1600c089382e0149d709803020150040503dc0005819020040040562c41600c2a0542e015c0002015010010140f6
  | 7, 1, 11 => 0x58033ec080542e081c000580302015004096000160b8052743015593705803020150b82372b41600c080542e0b1c1600c080542e83405705803020150b80593dc3405803020dd0149d7058030200101420275d1b00c080b8052740f705803300081702e08dc1602015010050006a700c12020151c42e015c1600c08374052740f7000030d8080540101581600c08054010144b7
  | 7, 1, 12 => 0x580314008054ca015c1600c080100101400705803020159402e015d7105803020150b80570591b00c080b8054a9c1600c150b82d0143070001600cdd0149d0c181600c780201500405705803584150b8050c1c1600c190542e0141d700c080559f0b80503dc030542e014200c00f705803021700542e015c1600c083445c0b805700016020150b8054b181600c080545c398057
  | 7, 1, 13 => 0x5a03020150b805155c1678403020150b805705963020580542e015c1600c080542e0165270d003020150b86b001c1600c940546b01506705803056510b8050c1c1602125054040b80570580302015004052d1c1600c08494150146a743c03250080540503dc030542e0143003cfc707c1600c080542e015c3400c08030150b80075601600c080542e35dc163d0bf020150b8d67
  | 7, 1, 14 => 0x16020150b8054d581646c030201539805700c080542e0b03003dcc0020150102e0140f70006c00c080542e0158000580315c080542c600cc0020150146a03dc03020150b80589c0f700e53150080542e015c0314008054010140f7058030542e0150c0c1c00058030200101531605803250151ac05001c1643c28020150b805705803020240b801015c1600d0d0542e0b0307
  | 7, 1, 15 => 0xd41600c080542c1a9c1600c08054055306a70f416020ab0542e015c1695403020150b80570580302015014f703dcb105888020150b805705803020150b82d015c1600c08584150b805700c19020150040503dc1600e320542e0143070591b00c083442e015c1695003020150b80570580375c150b82c0c1c0000c120542e0143060d41600c5702015015c000580349401014306
  | 7, 2, 0 => 0x580330008054010b1c0000c08030150b80060580302015040050c1c160201c0542e0140f735416590080542e015c03020150b82c03c96712403300080542e015c1600cf9020153b005705803134150b8050c1d3705803020153b0eb70d416020150102e0b1c16020150102e0154c700c080542e8580503dc340580302015014f7705803300080542e025c1600c0b6ec150b8057
  | 7, 2, 1 => 0x2b403020e10b805341c1620803020150146a7058033005c0b805001c1600c08054e60040571b003250080542e015c1600c080b82c2753170580395c080542e015c163b428020150b805700c080542e0b1a303dc3405808070150b80570210d160150b80503dc0005803054053dc3060591b00c080b8a2275c00058080100101400605803958080542e015c1600c084342e564307
  | 7, 2, 2 => 0xad05803020b301595805803020150b06a70001600c084940101581600e5b020150b80572b41600c2e004050c1d370580305401014307058030225a0542e015c1600c080b80527659705894020150b8054d5c000585d020150b877605882020150102e015c1600c150b8050c172700016070150b8050c1a2f00c54020150b805705803020d10b801015c1696003020150b82c7
  | 7, 2, 3 => 0x5803054a9004050c1c1600c500542e08030700016020041702e0b181600cc04942e0143070f403020150b80503dc032c0a0020150b8057058030b8052765d0c1c3505803030150b80572e41600c150b8050c1c1686c03020150b805756016020150102e0b1c00058030205e0b805605803020150b813015c16020150b82c7685574dc16020150b82c155c03020150b80503e5c7
  | 7, 2, 4 => 0x8bce500c080542e015c1600c08434930b9597058080542e0b05597dcf400c12020150b805705803150150b8050c1c3405803064150b805700003300541702e015835058080105c0b805705803140153842e081c000585d020150b82c605803020150b82303dc1600e5e020150b993705803020152d405081c005101600c0800405605803064150b80503dc1600d190542e0b0307
  | 7, 2, 5 => 0x2b416020150102e0b1c0000c080040503d48600c080542e0166203dc03020150b8059840f7058030216f0542e015cad05803020150b06a70591b00c083242e0b1c1600c0805401015da700c94048080542e015cb1058030542e0143079801600c080b805275c03020153b00503d5f73005431c080542e015c350585d020150b805705803020150b8055c9c162505d020150b8777
  | 7, 2, 6 => 0x5803020153b0fe429c000d0030202e0009d605803020153b10b429c1f05808054040b80570589e140080542e015c1600cc0021250b80575c416020150102e015c16584150102e014307058085c0150102e015d7105803020150146a705803020150b80511dcb905803020150b8057058030542e014eb0c1c1600c085c0150146a700c08056630b80503dc1600c08054010141d7
  | 7, 2, 7 => 0x58033b02e0149d0c1c2605803020153b005705803020153b10a0c1c1600c150b82c0c0557561d7021290542e015c160a0030542e01430705828020910542e015c0005803020d11cc05605803020150b805995c002dc1600c080040560596331c080542e015c1631c080542e01423705894174080542e0b1c1600c08055850b805700c080542e014fc3e1c16020150b805156647
  | 7, 2, 8 => 0x5803021780542e015c1602161054040b8057020150102e0142003dc1600c080b82c5309d70d41600e680542e015c0302015014201a80f700c080542e99c0503dc00058080102e0042c6354031e0080542e015c034d0c0020150b80575c43500c0b0542e015cb105803020150b805705803020150b82c999c03020151702e0b00f700c12020150102e015c1600d250b8050c16a7
  | 7, 2, 9 => 0xc190d80805401015c1600d5e02015398057058030210d0542c1a9c1600c080542e3502c705828020150ba17015c162fc080542e0160e73553700c0805536015c08054040b80503cfc70d416020040b801015c1600c2e0142c2743070001600c0800405349803020150146a03cfc700c08330150b80503dc0000c084342e5640f6058fa0210d0542e015cad0580302024004057
  | 7, 2, 10 => 0xd016020150b82c155c00058080542e0b04a605803021250b8055a9c1643c0302015398057000ad05803020010b1816020150102e0150c79a41600c08054051a9c340580305401014307058080542e0b05503dc1600c080b8051dc9d705803020150150c1a9c1600c08054e0014d07058030200b054b3015c1600c15004050c00f705808434150102e0b1c1600c4d0545c0b8057
  | 7, 2, 11 => 0x304808054051a981600c150b9525643074dc030202e0149d03dc00058150b82c0c05563d07200c080542e015c352b41600c0800405705803021ab43401015c030542e1ac050c00f7000160a0150b8050c18163c803020cc0b8057058039ac080542e015c163c8080102e01420746c03020150b82c03dc1600c080542e0157c7058039a8080542e015c1643c03020d10b8057
  | 7, 2, 12 => 0x16020150b87715581600c50020dd0149d70d4160542e01430155c3400c08054bb0b800705803020150b9bc0b1c03020150b8054540f705803020150b8059b1c03140120542e01430700069020150102e01581600c080b8052760e705803020150b8052d9c16140080b80527455700012020150102e01581600c0802c150b8a2700003140150b82003d835058080542e0144a7
  | 7, 2, 13 => 0x1600c080c82e1dd834058030201500405700c080542e0042c03dc1600cc00202e014d2705808090150b805155c1600c080542e01487705803020158502e015e6e05803020150b82c72e4ad00c083842e015c1613408054040b8057058030202e0b09d349c1600c500545c0b82070591b00c4d0542e015c3d020150102e0140f70580313408054051a9c1600e6d020150b8057
  | 7, 2, 14 => 0x16020150b82c155816020150102e015727058ed00c083442e015c1600c083f82e0149d70592400c2e0149d0c1c1600c0842c2e0149d705803064360542e015c00058030540101430600d63020150b80503dc03020150b80508c0f705803020150146a5c9c3500e3202c150b805700c08030150b80503dc1600cff0542e01430705803020cd0542e015c0005803020153c02c6
  | 7, 2, 15 => 0x2c4ad00c083842e015c1600c0805401014db7058030202e0149d0c1cb905803020150146a705803134150b801015e30058030202e0149d70001600c08054dd0b181600c08170010142070001600c08434010b181658cce020150b80572c41600c080542e431c1600c084346e0b959700c08054051aa6203dc1600c080542e54959700c08054051aa6103dc3505803020153c0057
  | 7, 3, 0 => 0x58030542e016410c1c3505803020153740570d41600c0843401015c1600c089bc150b8057058033880805401015c1614008054040b820700003020153b10a03d816168c0020150b80570591b00c500542e081c1600c080ec2e0142070001600c080c82e0b181600c50020150806a70d416020150b805155cb905808054040b805705894020150b877155c0314012020150b8057
  | 7, 3, 1 => 0x5894020150b82c155c16020d10542e0145570592400c080b805275c1600c080b80527496705828250080542e015c1600c940540101430705803020150b8059c5c160ac080542e014d0705854020150102e015c1600c5002015014f779c016020150b805155c0330054020152d40570d003020150b841001c1600c54020150146a70d41600c080c82e015c1600c94020320b8777
  | 7, 3, 2 => 0x5803250080c82e0b1c1600c080542e016727058030542e0143091dc1600c0802c150042c705808054040b8053adc1600c500542e00420705803300150b8050c1c1600c08054053ac6a72b4160542e01430155c1600c150b82c274307058bd020150b8050b1cb105808054040b80570580358c08054b3015c1614008070150b80572c41600c08054051a9cb90d40302c150b8057
  | 7, 3, 3 => 0xe68020150b80503dc160202e014002745579d41600c080542e015c160a003020150146a70000005808070010154f5058030641500405705803020930b805275cb10d01600c080040570590f0201510405081c3500c080542e0240f70001600c080542e4118f200c12020150b8057058039d0080542e015c3505803020155b80573c41600c0805401015c169cc03020150b82c7
  | 7, 3, 4 => 0x5803020150b8059e1c1600c08244d10b805705803020150ba77015cad05803020a90b8057020150b8051540f839c1600c08374050009d7058030201510c2e0b1c1600c94020150b87670580302091054e6015c166c003020150b8057058030542e01430521c3400c080b8052740f7058033e40805401015c03020159d82e0140f7058086ec150b805155c160a008054040b8057
  | 7, 3, 5 => 0xd41600c0846401015e0300c080542e0140f7058080102e0142c275c1600c080142c1a89d705803020150b805635e7905803020150b80572b41600c0843401015c030210d054b30140f70001600c08464010b181600c19140150b80570d016020bb0102e015c1600e360542e014307000031e0080542e1dd80000c2e0149d0c00f605803020153984e015c162f4080542e014307
  | 7, 3, 6 => 0x582b020150b805431c00059240542e01523605803054ec0b82c0c1c3405808054040040579f003020150b80503dc1600c089ec150b8057058039e8080542e015c002c41600c08004056000031e0080542e0b181600d8e020150b8057058030202e0149d421d0f00c080542e0b00f700016020580542e0b1800058030202e014b265501600c150b8050c1c00058030542e1e4056
  | 7, 3, 7 => 0x5803020051a89d0c1c1600c0805405000f770001600c15398050c181643c03134150b80579fc1600c080b805275c00058080542c1a85560001605404004050c180005828020150146a63641600c150b8050c1c1600e7e020150b805700c941e0080542e1ddc1600d5e134150b805705803020150b8059f5c1600c3602015004057058ff054040b8050c1c1600d110542e014307
  | 7, 3, 8 => 0xc941e0080542e0b1c1600c080542e1ac09705808070150b805001c1600c08055070142c7a00162fc080542e015d5405803020150b805705803250080b8052c9cd500c080542e0140f714012020150102e015c3505808054051a8557058080102e0149d0c1c00058030202e0152a60591b00c2e0149d0c1c1600c080542e015a7700c5004808054051a9c00058033442e014306
  | 7, 3, 9 => 0x580314015004050c1c16960030210d00405705808344740542e015cd905803020150b8057a081600c080542e015c1600c080542e0168178641600c080b805275c16020150b8410160e700c080b8052740f3e1c1643c03250150143070d003020150b8001a9c1600c19054010142c705803020150142c0cdc35058031402e0149d7058030559f0b8050c1c1600c1567c41014307
  | 7, 3, 10 => 0x58030201567c2e015c1600c080559f1040570580302015014330c1c1600c0805401014a27059240542e104050c1c1600c153842e0b0307058030201541c050c1c1600c94494150b80570d41600c080542e2b9c3d00c080542e01400700c0802c150b805025c16300150102e01430705803300150146a0c1c1600cf3020150b805705803048150b8050c1c1643c03140150b8207
  | 7, 3, 11 => 0x58030201542c2e0b1c16a1803020150b805705803a14080542e015c1600c080542e0b2847058030542e858050c1cb900c54020150b8057059160202e0149d349c00058030202e2889d60590f00cf902015015c000d40302c1500405605803020150b852015c1600c080542e1dc307058bf00c08054010b1c1600c080542e01683705803064150b805001c1600c1905401014307
  | 7, 3, 12 => 0x8dc03020150b80503dc1600c2e0149d0c04b72e41600cc01702e015c163c828020150b805705803020150b82c0c1c0005803020150b87e62c4160ac080542e015c1600c94020d10b8057058030542e0b1a30c1c5b05803020150b8057058031400805401015c1600c94020153980570590d160150b8050c1c0005803250080ec0560d4030200b0b805275c16490030542e0b0307
  | 7, 3, 13 => 0x1301600c500542e015c3d058030542e01430705803300541702e015c000001606404004055058bf00caa0542e015c00000160200401433500c08244150b82c03dc00058c7020150b82c64dc1600c500542e081cf105911020150b805705803020150b82ca1dc16490080542e10405700003150080542e08d8c346c03020150b805705803020150b805685c162fc82020150b8d67
  | 7, 3, 14 => 0x58030542e0168a0c1c1600c080b8052744b705803140150b8054bdc1600c4d244150b805705803056890b8050c1c1600c150b8050c28870001600c083242e0b180358c9a020150b805705803020d10102e015c35058c7020150b80570592400c080542e0b1c1600c08054043980570d4033000b0542e015c1600c080542e0b09670001600c080554301581600c080b805275e67
  | 7, 3, 15 => 0x5803020150b82025dc1600c1567c051a830705803021b70542e015c3505803020150b88d70580305401014000c1d5405808054040b805705803020930542e0b1c00058030202e0249d65501600c08054051a9c1600c150b805988307058030542e016610c1c1600e5e020150b82c70d41600c083242e015c1600ce20210d0b8057058030201500405025c160a008474150b8057
  | 7, 4, 0 => 0x30542e0b03003d958058bf02015004057058080540101420155cd505803020150b809705803064080542e109d1b24003020150b82c705808054043b02e0b1c03021ab0542e0140f70d003020150b82c03dc002b4160200101455605803020153b02c1a9c0005803020010b09d6058030542ea2c050c1c16020159382e014557058150119f0b8050c1c16020150b8050813d7
  | 7, 4, 1 => 0x58030210d0b95903dc0005808344040b80560d4030542e0143003dc1600c080542e0168a705803140151c42e081c0005803020d10146a60001602015010e601581600c945c0150b805705803140910542e081c1600c080542e0168d7000030201541c0503d803140080b8052740f70580315c08054050b1c3505803a30150b805705803020150b805a21c3505803020010149d7
  | 7, 4, 2 => 0x1600c15040050c181600c080542e0b1087058080540467c2e015c16054040b8050803070583f00c080542e015c1646c910542e014207058030201567c051a9c1600c15014201a8307059a400c080542e0b1c03020240542e0140f70f408054040b805001c1600c080540101506700c0852c150b80503dc165080302015004057058030545c0b82c0c1c00058030542e0b4056
  | 7, 4, 3 => 0x58030542e0168f0c1c161400805404004057058bd0202e01420275d5800c150b8050c00f705a8e00c080542e015c038e15a020150b80570580315c08054050c1c1600cc00202e0b09d756016020ab0542e015c0000c080542e0b00f605803021ae0542e015c3400c08464150b80072b403020e10b805081c1600c080541101420705803330150b8050c1c00058034342e564306
  | 7, 4, 4 => 0x5808054040b805685c1600d500542e014307000031500805401015816020150102e0b03070591b00c08054f0289c1646c030542e0b0307a401600c150b8050c1c16174080542e0147772b41600c080542e235c161a408054040b805705803020e60b805275c1646c08244150b82c705803020150b06a0c1c4c05803054010143075501600c080542e3adc1600c500542e0800f7
  | 7, 4, 5 => 0x981600c08054a9015c03250080542e0b00f78641600c080542e0b1c3d058150102e014307240bf00c080542e015c1600c080542e016937058030542e01430455c1600c080542e01692700cc0150150b8050c1c16020041702e0142c70591b00c080542e1ddc1646c080542e2885570d41600c500542e0b1c03300080542e08c0f7000163fc080100101581600c08056910b82c7
  | 7, 4, 6 => 0xd41600c08054b3015c0005803020152d42c600c080542e014fc57de8005803020150b82c705803020150b805a51c3500c0b0542e0142070591b00c080542e0b1c0005803054010141d605803030150b8050c1c4c05803020150040570588000c080542e015c3400c080542e000557058030212905401015c1600c150b8010b03070585d020150b8050b1c000583f020150b8056
  | 7, 4, 7 => 0x58030542e01430a59c1600c08054010152f700c086ec150b80503dc0330054020150b80570580302015004054c5c16020041702e014307510030200b0542e015c163c803020d10b805700c12020150b80525de9505803020150b805705803020153b10a03dc1600c080b8057689d705803054051aa620c1c163c8030201539805705803054051aa610c1c1600c94134150b8057
  | 7, 4, 8 => 0x58bf00c150b8050c1c1600cb00542e014307058f400c500542e081c1600d250540101430705803020150b82c911c1600c08054600b80570d41600c080542e289c00058c0020040040560580818c150b8050c1c0005803054ec428306058032c01542c2e015c16174080542e01430705803020150b841025c03020150102e0b00f70d41600c08054b5015c1600c080542e015157
  | 7, 4, 9 => 0x58153b02e01430155c00058084345800405605a9800c080542e015c0000c190d815004056058080540400405001c1600c080542e01697700016200080542e0158ad05803020ec00405700034020150b80015581600c94140150b8207058080102e004050b1c1600c08054ec0157270590f00c0805405419c1600c150b82c0c04b705803134150102e015c1600c08030150b8057
  | 7, 4, 10 => 0x5803020150b82c12dc3500c08054051a80f7a641600c080542e015c1600c08178150b8057058080542e0b14c155c1600cb0020150b80570d01600c2e0149d0c1c1600c159d82e014307058080542e0142c129c1600c080542e015bd7058030212505401015cad05803020010142c700008054040b82c03d81600c78020150b877700003020150b06a03d800058034942e0156a6
  | 7, 4, 11 => 0x58031e0080542e0b1c1600c08054e631005700c0870c150b80503dc1600c08a68150b82c705803020150b9c2015c000584d054040b80560580805404014201a9c03140150b80503cfc70001600c4d054051a981600c08704150b80570003d058030200101581620094020150b8057058150b8050b030155c35020150102e0140f705a3900c080542e289c16020040b801014307
  | 7, 4, 12 => 0x5803020320b8051ddc1600c08054010154c7058080542e0144a0c1c35058f2020040b8057058030200400405081c1643c030542e0b03072b41600c08004050c1c1600c08434ec00405705803021c40542e015c16020cc054040b8057058030b8052743036dc00058f2020040b82c6058080542e01477155cad05803020150b8a270001600c150b80521d81600c08330150146a7
  | 7, 4, 13 => 0x130030542e4d8050c1c00058030219a0146a60d003020150b800275c00058030b80527430605803250080546b1ddc1646c08054040b82c700c50048080542e081c1600c940546b01420705803030151702e015c1646c03020150b06a705803a70080b805275c03140080542e0b00f70d01600c080b805275d37020150b8051540f70580302015a6c2e015c1600c08054f00142c7
  | 7, 4, 14 => 0x5601600c08054010b1c1600c080542e0246a705a9d00c080542e015c16020150102e01515730054020150102e015c1600c080b805274db705803020320b8050b1c1600c08054051a915700cc015008054051a9c1600c08344151cc0575601600c080542e025c16208030201500405705803020150b82c501c1600d1a020150b82c705803021120542e015c1600c08054dd0142c7
  | 7, 4, 15 => 0xc080542e0b2a003dc1600c08030150146a78c016020150b805155c162fc03054051a83070001600c080ec2e0b181600c150ba9f01430705803020150b805a79c03150080542e0142070001600c08170010b181600c94020151ac2c705803020153c0050c1c16020153f82e014557059240542e01430155c160201542c2e01455705803388080b805275c03300080542e014627
  | 7, 5, 0 => 0x58030542e0b1da0c1c4c00c080542e4d80574dc1600c150b82c0c1c3500c0b0542e0150a70580302015374050c1c0005803020cc004056058030201527c0536dc0005808010010142060d41600c0817001015c160200c054040b8057058bf054040b8050c1cf200c080542e0b00f7058032502e0149d0c1c16020150b8050c055746c03020150b80526dc1600dc8020150b8057
  | 7, 5, 1 => 0x58030641500405075c16020150b8051549670580358c6e0542e015d5875c080542e0142070d0162f4080542e015c163c803134150b80573c41600c080b805275d3705803020150b87772b41600c08054010b1c1600c0802c2e0b09d705803020150b9cc015c1600c080542ea8405705803020320b8050c1c1600cc01702e0142072b41600c080542e025c35058030203b0b8057
  | 7, 5, 2 => 0x5803300081702e0b1c000590f020151042c6058b0020150102e015c1631403020150b8057058032c008054051a9c3500c0b0542e1ac05705803020158c42e015c00058bd0542e01430605803020150b805a89cad058030202e015317058038d4080542e0b1cb905803020150b82370001600c080549f0159710580302015004057058030542d004050c1c16490080542e014557
  | 7, 5, 3 => 0x74c1600c080542e015c1600c0843493004057058150b8050c055421c1646c03020c90b8a270001600c0805405369803020159382e0140f705803740150b8050c1c350590f020151040570580824c150b805155c16020150b805156a470003d058080100101581600c08464010142c705803150080542e08dd3705803020150b82c705803a8c08054051a9c1600c152ec2e014307
  | 7, 5, 4 => 0x5808054050b06a155c0328008054ec0b8057058030210d05460015c1600c08434150042c70d016020040b805275c1600cb0021670b8057058c0020150b8054b1c3405803020051a89d700c08054010140f3f1c1600c910542e0b030705aa500c080542e015c031e0080542e0142c70d4bf00c0b0542e015c1600c080542d00405705803020152a42e0b1e37058030542e014307
  | 7, 5, 5 => 0x591b00c153c0050c1c1600c080542e016a772b41646c0302001015cad058030a8150b80570009000c080542e0b1816a98030542e01430705808160150b8050c1c033fc69020150b80570d003020150b8000c1c16020150b80515508705803021d00542e015c00058040b80527430630c03250080542e015c1600c084640101430705803020153c005421c00058030146a274306
  | 7, 5, 6 => 0xd416140150b805155c1600c080b8052760870001600c1541c050c1a1905803020153c00570d01600c1905401015c34058030201501433700016020150b80541581672008054040b80570d01600c0805507015c1646c150b8050c05570d003020150b800259c16020150146a0c05570d01600c150b82c0c1c1600c4d0201500405705803020151c42e0b1c1600c150b82c0c00f7
  | 7, 5, 7 => 0x5803135df0542e015c000d40302c2e0149d62c41600c082ec2e015c162fc030202e0b09d705880020150b805419c1600c080b8052889d705803021190542e025cb9058030201500405705803090150b8050c1e19058080542e0145570591b00c0805405595c00058030542e1dc3060001600c15014330c181600c08056a10146a7058080542eaa005155c1600c0805401015727
  | 7, 5, 8 => 0x5808054040b82c769c1600c080542e016ab705803020150b80551dd3705808054040b82c700003020150b8002598d50d40302c150b805705803020150b1da1a9d3705803020150b06a7058031500805401015c0005803020153c0a260001600c150b82c0c181600c08aa8150b8057058030201561401015c1600c08056a90b82c72b42b020150b80503dc160542e01430156447
  | 7, 5, 9 => 0xc084342e0140f521c1600c08ab0150b80570d40802c150b805155c1600c080542e350097058032c0940546b015c1631c080542e0142c705803020240542e015c1600d2505410014307058030542e0143092dc1600c080542e0b0db72c41600c0805401015c00058080542e2885560d41600c150b8050c1de705803020150b8057058034ec080542e015c1600c940542e1dc307
  | 7, 5, 10 => 0x1301600c150b952015c1600c94020150b87770001600c0848405275800020580542e0140f605803abc080542e015c1600c083242e0142c73c416020150b841015c160a00302015004057058030201550c05349c160542e0143012c55705803250150b82c0c1c1600cd10542e01430700c080542e014fc521eae05803020150b805705803020150b809155c1600c08056ad0b8057
  | 7, 5, 11 => 0x5803020010142c275c168e4030542e014307058030b8050009d0c1c1600c081702e014db7058f400c080542e0b1c00058bf020040040562b41600c0843507015c1631c080542e0143073fc69020150102e015c1600c080b8050249d7058030212505410015cf105803020150b82c70001600c150b82025d81600c080564e1ac0570d003020151702e001cbf00c54020150b8057
  | 7, 5, 12 => 0x5803020dd01420275c00058080542e02455600016020150b82c4f5958058bf0202e0149d7058080b8050809d155c1600c4d055900b80572b41600c150b8050c1c1600c083242e01430705803020150b805ac1c16020150b80512c55705803250080542e0b1c1600cfb020150b82c705803388081702e015c1600c150102e0b030700c080542e0b14c03de7005803020150b8057
  | 7, 5, 13 => 0xc080542e0155b03dc1600c0c244150b805700c500480805401015c1600c080542c1a80f705803020010149d0c1c340580315c0805405705803020150b805acdc1600c080b80527506705803020150b805ac9c03140080542e014ef70594200c080b805275c1600eb1020150b805700016020150042c15583446c03020150b8007000160a008054010158ad058030210d0b82c7
  | 7, 5, 14 => 0xd003020150b801001c000591b244150b82c6000162e0080b805275800058030542c1a83060d40302c150b841015c16020581b8150b8057ad01600c080542e0b1c1600cb0020156f005700003020e10b80534183405808054040b82c700c080542e0140f839c000580315c15014306140080542e0145503dc3405803020150b06a705808054040b82c03dc1600e8c0542e014307
  | 7, 5, 15 => 0x5803388080b801015c1600cc00540101430700c080550b0b80503dc1600c08090150146a700003150080b805275ab500c080542e0140f705803300150b805419c0005808054040b87761300375c150b8050c1de705808054040b80571301600c2e0149d0c1c0005803020151dc6a605803388080553c015c166c028020150b80570001600c08054110b1800058150102e0b0306
  | 7, 6, 0 => 0x981600c080542e0b1c1600c080542e016b6700016020150102e0b18160fc080542e014d070001600c080542c1a980005803020150153f605808054e60b805155c160201c0542e01420705a5800c150b8050c1c1600c080542e015f47058c0020150b82c155c03020150b80503c9b70580302015014203ddc1602024054040b805705828300080542e015c00058bd0202e0b09d6
  | 7, 6, 1 => 0x1300375c080542e015c340585d020150b805705803020c90b805421c1600c08054b50142c7000160105c0b8050c18162f4080542e01400705894020150102e1ddc4c058030202e0149d7058030201506c2e015c162fc080542e1042c72b41600c082a401015c1600c94020151dc6a7adc1600c080542e015c1600c080542e0249d700c082ac150b80503dc34058080105c0b8057
  | 7, 6, 2 => 0x5894020150102e0b1c16020d1054040b805705803064150b805081c1600c083442e014b6705803250080542c1a9c1600c08344150146a7058150b8050c05597dc162fc080542e359157058030202e0149d4bdcdc05803020150b8057058030202e0149d4c5c00058630542e01430605803140150b8053f1c000585d0542e014306058037ac150b8050c1c1600c150bab8014307
  | 7, 6, 3 => 0xc080542e0140f4a1c0330054250150b8057058f200c150b82c0c1c1600c150b82ca8030705803020152d4050c1c0005803020240040560d4163a8080542e015c1600d250b805274307058080542e015da155cad058150102e01430705803534080542e0b1c3505803020150b84772b41600c150146a0c1c1600c080542e0150170591b00cc90b8050c1c0000c080542e0149b6
  | 7, 6, 4 => 0x58030559f004050c1c1600c94030150b80575501600c0805401015c34058080102e004057058030210d2a401015c16020040b8050009d705803020150040569dc1600c19020150b82c705803020050006a275e1905803020c90b805705803020150b8a20c1d3705803020ec0149d705894174150b8050c1c16490080542e01508705803020150b805ae5c1600c087ac150b8057
  | 7, 6, 5 => 0xd016020150b805129cad0d01600c08004057058030542e350050c1c0005803020c90b8a260580394c080542e1ddc1600c0824c152cc05700016458080542e01581600c94020150b98c705803021250b805275c1646d240542e01430705803020150b805ae9c1600c0865c150b82c7000160102e004050c18030202e0149d9040f70d40302c150b8051a9c3443c03020150b8007
  | 7, 6, 6 => 0x58030641500405001c1600c0805405000337058030201567c01015c1600c1500405080307058030542eaf0050c1c1600c080542e1dd0670d0160542e01430155c16020150102e015f4705803020159d82e081c00058150b80512830600003020150b8054a181600c08056bb0b8057000ad05803004050c18163c8080102e0142c7058030564e0b8050c1c0005803020d1004056
  | 7, 6, 7 => 0x1600c08010010b185b058030201500405705803020150b8090c1c082ac150102e0140f746c9000c080542e289c1600c084e0150b80570591b00c080542e779c1600c080b8055309d70591b490080542e015c0005803250151ac776560162fc080542e0b1c0000c50048150b820605803020150146aad9c0005808054040b06a605942020150b841015c1600e53020150b82c7
  | 7, 6, 8 => 0x2b4030210d24c2e015c34058080542e0145570580330008054e6015c0005803250151ac2c60001600c153c0050c18002b41600c080040560588200c080b805275c16af4080542e01455705803021f80542e015c1624003020150b82c705803020150042c0c1df705803020150b8057058f2020040b8050c1c1600c080542e0b10670d01600c08054f0015c1600c2e0149d348307
  | 7, 6, 9 => 0x1600c320b8050c18160a0080547d0b8057058080542e014db155c168bc03020150b82c70d40302d0d0542e015c0005803054dd014306058030203b0b8050b1c3405803020320b805705803020151142e015ebe058030542e014307000160542e0143015581600c08170010142c70d01600c08054dd015c1600c080542e2890875601600c080b82c275c1600cc0020d10b8057
  | 7, 6, 10 => 0x58030203b0b8050c1d71058030202e0149d70d003020910542e001c00058033005c0b82c6058940542e01430155c1600c081700101430705803300080542e1f9cad058030202e0b09d7058030542e0b0307bdc0000016020040042c50580302015afc2e015cad05803250080040570591b00c150b8a20c1c0005803020150156560591b020910542e289c350582b020150b8057
  | 7, 6, 11 => 0x5803020150b82c4c5c00058030542d00405605803134150b80521dc1646c03020150b8a27058034941567c2e015cf1058080542e0145570580802c150b82c155c00561d7020150b82c605a7300c150b8050c1c1600c086e0150b805705803250320b8050c1c16300c7020150b82c70001600c080542e50181643c08054410142c78641600c080542e289c0330054020150b8237
  | 7, 6, 12 => 0x2b4160210d0b805155c1600c084342e0b09d700c50134120542e015c1600d250542e0b03070001600d19004050c1816020580542e0140f705803250080542e501c1643c080544101430700003020150b80903d834058030211900405705803054430b8050c1c1600c080542e016c0705803020150b82c7bdc1600c080542e0b12f705803021fd0542e015c1600c082a8150b8057
  | 7, 6, 13 => 0xd016020150146a155c002b41602004004056058036d0080542e015c16020150124e0b805705803020150b805b05c3500c08054010140f70580302015938051a9d3705803020153b02c7058038e0080542e0b1c1600c080545c0b80970003400c150b8000c181600c080555d0b80570580315c0805405001c1600c080542e01600700003020150042c03d89000c08054ec0b8057
  | 7, 6, 14 => 0x591b00c08054010b1c03300080542e0b00f7058030542e01430b0dc1646c080542e0164470580394c080542e631c1600c4d0202e0149d73d41600c080542e015c1600c08494150b82c700d1a020150b80503dc00058150146a0c0556058080540400405081c9000c080542e0142c70001600c4d05401015ac205803020150b8057058030202a0542e015c035d0080542e0140f7
  | 7, 6, 15 => 0x2b41600c1902001015c1600c08054f0014a270d003250080542e001c16174080542e014007058033004d0542e015c16174080542e0150672e41600c080b805275c033005402015004057058080105c0b805001c0315008434150b80573c43400c080542e001c166c003134150b805705828020150b86b015c1600c153b02e014307058030202e0149d5c9c1600c150b8051dc307
  | 7, 7, 0 => 0xd01600c0860c2e015c16021fd054040b80572c41600c080b805275c1600c080b80101531700e35020150b80503dc16020150b8052885570591b020150102e289c1600c0805507014d07058030200c05401015c162fc03054010143070591b00c08054a21a9d58058080542e1042c705803150080b805275c0000016020010144a505808494040b8050c1c1600c080542e016c37
  | 7, 7, 1 => 0x5803020150b805819c00058c70542e01430605803724080542e015c1600cb00201500405705803020150b82c349c160a0030202e0149d7058030542e0b03025dc1600c080542e0b0d0700ca0250080542e015c34058c7020150b80578c01600c150b8050c1c1600d250b8010143070d003020150102e001c1600cc0020152d42c705803020150e82e015c1600c150b805b10307
  | 7, 7, 2 => 0x3400c08054001a981600ec5020150b805705803020150b8050c1c1600c084942e0040570001600cc90b8050c197105803020150b82c705803020150b80526dc1631c080542e014db70592400c150b8050c1c1600c150b8050c09670d01600c083242e015c1600c080542e68d4c705803020150b805a11c00058031702e014db6058080102e00405001c1600c080542e0b15f7
  | 7, 7, 3 => 0x5808054040b80582dc16054043b02e014307000160a0080b80527581600c153b0051a83070001600c010149d0c181600ec6020150b805705803620080542e0b1c1602015004050b0557058150b80500030155e0a05803020150b82c73c41600c0860c2e015c3405803020010149d700034020150102e001816020150b8050b13d7058080542e01400129c1600c080542e0b0977
  | 7, 7, 4 => 0x5803020150b805a91e1924003020150b8057058150102e0142c0c1c1600c08054f0014007058080542e014304f5c1646c910542e0142c705803054050b06a0c1c1600c940559f01430700c50048080b805275c0005803020dd0b09d605803020150b805b1dc34058030201563c0570592400c080542e015c16494630542e014307000160202e0b09d15581600c080542e014967
  | 7, 7, 5 => 0x58033002e0149d0c1c1600c08054e61ac057058bd0202e0142c275c1600c080c82e01506705808494630542e015c1600c08054dd01400705808054040b8051ddc1600c083442e1cc057058030542e01430421c1600c08054051dc6a7058080540101430155c16020910542e015087058c50a0080542e015c1600ec8020150b8057058080542e01506155c1600c08054110142c7
  | 7, 7, 6 => 0x58bd0202e0149d0c1c3500c080542e014fc70d0f200c080542e001c1600c080542e0150874dc1600c080542e025c1600c15a442e01430700054020150b80515580005803020150b0f760580302015044050c1c4c058150b8050c05570009000c080542e28981646c910542e01430705803250080559f015d3700c50020154d805705803020d10b86b015c1600c080c82e014007
  | 7, 7, 7 => 0x1600c152d4050c184c058080542e014557a001600c150b8050c1c16020150102e0143070591b00c150b8050c1e3005808054040b805705803020150146a0c1e3005803020150146a7b241600c080542e015c3405803020152d4057058030542e5482c0c1c16490150102e01430705803020150b805471c1649003054051a83078641600c150b8050c1d3705803020150042c7
  | 7, 7, 8 => 0x5924020150102e015c16020150102e014967058030210d004054c5c1649003020150146a705803020150146a259e1905803020150b8057058030211900405001c16020150b8051552f705803020152d40536dc16020150b8054c4557058030542eb28050c1c00058030542e28830605803300080549f015c3505803140150b805700000058080101101541600c08054ec42a277
  | 7, 7, 9 => 0x591b244150b805421c1602015014001a8557130030542e0143012dd3705808054ec01455705803020150b805b2dc1600d9f0b8052743075501600c080b805275c1600c08448d10b805700016020150b805471816494150b8050c05570580302112054e6015c1600c08054a90b8007058030542e01430911d7105803030150b805705828020150b841015c1600c080542e5482c7
  | 7, 7, 10 => 0x5803250151ac051ddc1600c0867c2e0149d7058030b8050809d0c1c1602015010050b06a705803020150042c03dc16021250542e014557058032500805405989c0005803020e60149d605803141bb0542e015c1600c080542e016cd78641600c087482e015c0005803020a30b805605803021e00542e015c16b3003020150b805705803020c90b805289c16458080542e014d27
  | 7, 7, 11 => 0x12403020150b80536de190591b244150b805705803020150b805771c03020150b86b0b00f7058c500c08054e6015c1600c080542e015e670580302004004050b1c1600c94020a30b8057000163c8040b8050c1816020150102e01508705803020150146a421c1600c94020150b8a2713003020150b80512dece05803020150b805705a0f00c150b8050c1c34058f2020040b8057
  | 7, 7, 12 => 0x580302004004050c1c000591b244150b8a260d416140150102e015c0012403020150b80562fc03020150b82c03dc34058032a8150b80570d41600c50054051a9c0005808010ec00405605a0f00c080542e015c1600c4d0542e1ac05705803020150b9bc081c1646c150102e014307058033001567c2e015c1602015010051a83070591b00c150146a0c1c000580302015004776
  | 7, 7, 13 => 0x5803020150bad0015c160a0080542e0146a7b3c1600c080542e015c00058031700101430605803250151ac050c1c1600c94020150047770d01600c080ec2e015d58058080542e0b055786416020150102e015e1905803020150146a72c41600c080b801015c34058030205c0040570001600c08054600158039a189020150b805705882020150b805155c0005803021430149d6
  | 7, 7, 14 => 0x5803021250b80536dc00058032a8150b8056058030201567c05419cad058030540101430700c54020150b8050c1c0005808054040b8a260d01600c2a0542e015c1600c083242e01400705803578080542e015c0005803020152886a605803020d105401015c3505803020150b904705ad100c080542e015c1600c153982e014307058c7020150b805001c00058030ec2e014306
  | 7, 7, 15 => 0xc080542e0140903dcbf020150b80503e4b7058150102e0143012dc1600c08004050009d705803020d10b841015cf1058032a8150b805705803054051a83012dc1600cc01702e0143070001643c15104050c181600c08054e61040575c416020150b805155c00150c7020150b8056058bd020150b805081c340590f020151040570001602004004050c181600c08054051aacd7
  | 7, 8, 0 => 0x58080102e01420275ed205803020150b8057058034ec083442e015c3405888020150b80570001600c4d0b80527581600c08014201a89d705808054040b80512dc1600d250102e01430705803020150146a12dc1600c1567c050c1ef7058ed00c080542e015c00058030a8150b805605803054a90b8050c1c0000c080b82c2740f6561d7020150b8050c1c1600c150b805768307
  | 7, 8, 1 => 0x580330008054054fdc1600c19054010142070580302015014200cdc00059250102e0143062c4ad0580302001015d710d003020150b8007000ad05803064010158002b41600c080143360585a00c080542e015c16134080542e01455705803021250102e015c1600c15b4c2e014307058030201567c057bdc1600c080541b00405705803020150b805075c00000160203b104055
  | 7, 8, 2 => 0x58030542e0143036dc000585a020150b805600016021250102e01581600c080542e0b0fc7058030201511405421c1600c0828c2e01506705803020d10b8051a9c1602015010e60b80570589000c080542e289c1600c08054e60146a705828021190542e015c34058030542e0143070580302015b4c2e015c1600c080302e0149d705803020152d405001c16168080542e014db7
  | 7, 8, 3 => 0x5803022d50542e015cf1058030542e01430705803020150b80536dc1600c4d0542e10405705808054040b805769c160a0080542e0145570580302015015da1a9c35058035c0150b80570001600c150b8050c1803020150b8410b00f70001646c080100101581600cb00202e0149d705a2f00c080542e289ed4058030542e0143070580358c08054cb015cb1058080542e014557
  | 7, 8, 4 => 0x58030201539805405cf505803064150b805700016020040b8053498f105803020150b8057000160540101430155800058910542e015086058034ec4d0542e015cad058034342e01430705803020151ac05419c340580805401014557000160542e014304f58163c8080102e01400705803250150b8050c1c34058080542e0153d7000166e808054051a981646c0302015114057
  | 7, 8, 5 => 0x162f42e0149d0c181600c080ec2e0140072b41600cc002001015c34058bd0202e0149d72b41600c084342e015c1600c08170010140070001600c15044050c1834058030201504405705803020dd0149d0c1cb10d003020150b80070d016054040b8050c1c1600c57020150142070592b00c080542e015c340591b244150b80570d01600c150146a0c1c160202e0149d0c0557
  | 7, 8, 6 => 0x5808054040b80536dc16020041702e01420705803020150146a36dc1600c08054053dc30705803134150b8051a9c1600c08464d10b80570580302119054e6015c00058150102e0143060001600c150146a0c183405808054040b80570580302125004050c1c3405803020150146a700c080542e0b06a03ded605803020150b82c7058c00542e01430155cad00c08055070140f7
  | 7, 8, 7 => 0x3400c080540100181600c190542e0143073c416020150102e015cf105803020150146a705803020d10b805155c1600c08054e601455705803020150b805821c00058030202e014b6605894054040b8050c1c1600c94054051a830705803020d14e02e015c16174080542e01420705808070150b8050c1c1643c08054410140072b403020150b82c03dc160a0080542e0149d7
  | 7, 8, 8 => 0x58080559f0b805155c3400cc0020150b80070580394c150b8050c1c00058030201506c0560d01602015010051a9c1600c080549f0b805700016020d10b80515580005808054e6014556058080542e01455a05cad05808434040b80572b41600c08434051a9c1600c081782e01508700003020154d8055c9ad705803020150b80570581567c2e01430155d54058080542e014557
  | 7, 8, 9 => 0x560162fc150b8050c1c0005815010051a8306
  | 8, 0, 0 => 0x1650803020150b80570000005803020040040560580330008054ec0b80580580358c08434150b805800035058030202e0149d700158058bf020150b80570000005808054040146a600016020150b8050805570001600e53020150b80570580314008054040b805800000058030202e0b09d6058030200b464150b80580001600c08054010142c72b4162fc03020150b80580001600c150b805000307058bf00c086ec150b8058
  | 8, 0, 1 => 0x4c058030542e0143070001614008054040b8057000168bc03020150b8057000000582b020150b8056058bf00c08434150b80580001600c50020150146a7058030200b0542e01455805803300080542e0142c80001600e2c020150b805700158058030202e0149d70580394c94020150b80580000005803250151ac0560001600c080542e4d82c70001600c08054010143073543505803020150b80580001600c080542e015067
  | 8, 0, 2 => 0x4c05803020150b805700016300c7020150b80570001600c084a4150b805705803020150b8050809d800000058033005c0b805605803300080542e014308000ad058030202e0149d72dd3705803020150b80580001600c150b8050c1ef70000000016020040040555501600c08054ec0b805805a582fc03020150b805805803250080542e01400805803020150b8050c12380000000c54020150b805605803250080542e015068
  | 8, 0, 3 => 0x1600c08054050006a70013705803020153b00570001600e38020150b8057058f200c50020150b80580d41600c080542e10405805803020153b02e0162780000000c08054010140f605803020150b8050c16a88dd5805803020150b80580001600d250542e0143074dc1600c085c0150b80580001600c080542e1042c70001600c080542e0152f70001600c080542e01531705803020150102e01400800000561d7020150b8056
  | 8, 0, 4 => 0x591b00cc0020150b80585c43405803020150b8058000b705803020150b8057000162fc080542e01455700158058080542e10405705803020153842e01420805803020150b80508030800003020150b80503d4870003505803020150b82c70001600c080542e0154c70014405803020150b80570001646c030201500405700003300080542e0140f7058030201567c2e0143080001600c08494150b805700016020150102e014007
  | 8, 0, 5 => 0x17105803020150b80570001600c085c0150b8057000ad05803020150b82c705803020150b8055640f8058030200b0542e0142c80001600c080542e014d270d41600c080542e0146a82b41600c08090150b80580024d05803020150b80575603505803020150b80580001600c080542e0b06a7058030200b054ec0b8058000ad058030201541c0570001600cc0020152d4057058f200c080542e0140080015805803020150b82c7
  | 8, 0, 6 => 0x591b00c080542e0142080001600c4d020150b805705803020150b86b0142c80001600dd7020150b82c70000000c12020150b80560d41600c08434150b805805803020151702e0142080001600c08434150b82c700003020150b80503cfc70000005803020dd0149d600003020150b8050800f700000058080b8052745560001600c150b8055643070d4ad05803020150b805805803021ab434150b80584dc1600c080542e014eb8
  | 8, 0, 7 => 0x1600c08464150b82c70001600c08054a90040570001600c50020150b82070001600c080b8052765d705803020150b86b014308000b905803020150b805705803020150b801014208000ad058030202e0040570013705803020150040570001600c080542e0157270000005808070150b80562c43405803020150b805805803020150b805428308000000580302015014f76058bf00c08054ec0b8058058032c008054ec0b8058
  | 8, 0, 8 => 0x58030540101430600034058030201500405705a5800c08434150b80580001600c080b8050b09d70d41600c080542e0145580d41600c080542e35005805803140080542e0149780001600c083b02e0149d70001600c080542e0b0557000160a003020150b80575c41600c50020150b8058058bf00c080542e014308000b105803020150b80570000005803064150b80560d41600c08464150b80582b41600c08434150b8058
  | 8, 0, 9 => 0x1600c940201500405705803300080542e014db8058030200b0542e014d680001600cc00542e0143070d01600cc0020150b80580000005803020150040560001600c150b8050c12370001600cff020150b805700035058080542e0145570000314012020150b80570001600c080b80527430705803020150b9360142c80590f00c080542e01420800000058080542e0b055600003020150b86b0140f70000005828020150b8056
  | 8, 0, 10 => 0x1600c1567c2e01430705803020150b8410143080015405803020150b805705803020910542e0142080580330094020150b80580001600e36020150b80570001600c150b8050c16a705803020150b8410142c80d01600d11020150b80580d41600c080542e0149d85503405803020150b80580001600cc0020150b80570d41600c08054430b80580591b2fc03020150b8058000ad058080542e0145570001600c080542e0b09d7
  | 8, 0, 11 => 0x1630008054040b80570001600cc0020150146a70001600c50020150040575601600c08054ec0b80580001643c03250080540570d41600c080542e0142c80001600c080559f0b80570001600c150b8050803070d01600c080542e8580580001646c030202e0149d70000005803020d10b80560000005803020153980560d41600c08054ec0b8058000000580805404004056000163fc08054040b80570001600c08054ec0b82c7
  | 8, 0, 12 => 0x58030210d054ec0b80580003d05803020150b805705803020150b8051a830805803250080542e0142082b41600c080542e0142c80580330050020150b80580001600c080542e0b1a37000160210d160150b80572b41600c08054ec0b805805803020150b8050b06a80d41600c080542e0143080001600c19020150040570001600c08054e10b82c75601600c080542e0142c85601600c080542e0160e80001600c080542e0b0307
  | 8, 0, 13 => 0x1600c150b8054283070001600c08330150b805700000058030210d0b959600016020150102e0142070d41600c080545c0b80580000005803134150b80560001600c08054050806a70580375c080542e0142c80001600c080545c0b82c70003500c080542e0140f70580394cc0020150b80580000000c080542e0b00f60001600c08054010140070001600c080542e01662705803020150102e0142082b41600c080542e014308
  | 8, 0, 14 => 0x3d05808054040b805705803021190542e0142c80001600c080542e0151570000330054020150b80570d41646c03020150b80580000005803140150b82060001600c150b86b01430705a2f00cc0020150b80580580375c080542e0143080580314012020150b80580001646c03020150b82c70d01600c080542e1ac0588643505803020150b80580015800c080542e0140f70d01600c08030150b805805803300080542e014008
  | 8, 0, 15 => 0x162fc03020150b80570001600cb0020150b805705803020150b8050b055805a3946c03020150b8058058f200c080542e0142080000005803020153b10a605803021190542e0143080001600c08054051aa6270001600c08054051aa6170d41600c080542e0040580001600c08030150b8057000162fc030542e0143070001600c080542e0042c7058030210d24c150b80580d0162fc03020150b80588655805803020150b8058
  | 8, 1, 0 => 0x16020150b8050c05570d41643c03020150b80580001643c03020150b82c700000058030b80527430600016020150b8050b055700034058030202e0149d70d41600c080542e014d680001600c08056760b8057058bf00c94020150b8058058032c094020150b8058058031400802c150b805805803020150b8050c05588dd3705803020150b805800016020153b02e0145573c4162fc03020150b80582b41646c03020150b8058
  | 8, 1, 1 => 0x1600c150b8410143070d01600c080542e10405805803020150b8052743080001600cc0250150b805700000058bd020150b80560d53705803020150b805805803140080542e1ac0580001600c080542e0b1da70013705803020150b82c70580358c50020150b805805803020150b8050b09d8000162fc08054040b80570001600c940202e0149d7000162fc03020150146a70d01600c08054bb0b805800000058030202e0149d6
  | 8, 1, 2 => 0x58030201501433605803020150b8050b030800000058030201541c0560d43405803020150b805800000058030542e0b03060001646c080542e0145570003405803020150b82c705803020150b86b0140080001600c080542e0b00f70001646c03020153c005705803020153b02e01430800000058080102e0149d60000005803020051a89d60d41600c08244150b80580001600c08244150b82c70023705803020150b8057
  | 8, 1, 3 => 0x592400c080542e0143082b43405803020150b805805803020153842e0143080580330054020150b80580003505803020150b80570001600c150b8051a83070001600c94020150b87770d01600c080542e0146a805803140080542e4d80580000005803020150b82c62e41600cc0020150b805800016020150b8051564470001600c08090150b80570000005803020150b877600035058030542e014307000000580306415004056
  | 8, 1, 4 => 0x5808054040b82c60000005803020150b06a62b41600c94020150b8058000000580315c080540560001600e8c020150b80570591b00c08054ec0b805805a3900c94020150b805805803020151702e0142c8000ad05803020150b80570001600c08054040b82c7000168e403020150b80570001600c080b8050009d70d41600c94020150b8058000ad058030542e0143070001600c94020150b82c70001600c08344150b8057
  | 8, 1, 5 => 0x5803020150b84101400805803020150b80101430800016020150b8051565f7000000585d020150b8056058bf20803020150b80580001600d190542e0143070d41600c50020150b805800000058080105c0b80560d01600c08464150b80580591b00c080542e01430805803020150b8010142c80001696003020150b80570001600cc0020150040570591b00c080542e0142c805803020151702e0143080001600dd70542e014307
  | 8, 1, 6 => 0x34058080542e01455700000058080542e0144a6000002b41600c080040560001600c080564e0b80570591b00c080542e01508805803020150b8050c04b800000058080102e0040560001600c150b8050c0557000162505d020150b80570d01600c080542e014558000163c803020150b82c70001600c080542e0b2a075601600c50020150b8058000ad05808054040b8057000ad05803020150146a70001646c03020c90b8057
  | 8, 1, 7 => 0x1646c03020150b8a274dc1600c080542e0142c80000005803020320b805600000058030201537405605803300080542e014208002be05803020150b805700000058080542e01455605803020150b8050006a80590f00c080542e0143084dc1600c08054ec0b80588641646c03020150b80580000005803020153c00560001600c080b805274d2700000058150b8050c05560001600c08054010142070590f00c080542e0142c8
  | 8, 1, 8 => 0xd01600c080542e0143080001600c08054ec0b80570001600c150b8050b03070000005808054051a855605803020150b8050b00f805803020910542e0143080001600c153b02e0143070d01600c08054ec0b8058000000d003020150b800600000058030211900405605803020910542e0142c8000169cc03020150b80570001600c94020320b80570001600c150b80527430700016250080542e0145570d01600c080542e0149d8
  | 8, 1, 9 => 0x1649003020150b8057058030200b0542e0142080001600c080542e014967058bf00cc0020150b805800000058c7020150b805605803020150b8050005580001600c080542e01430705803250080542e0142c80023005803020150b805700016490030542e0143070d01600c080542e0149680580325008054ec0b8058000162fc030201500405705803250080542e014778058030210d0542e01531805803021190542e014008
  | 8, 1, 10 => 0x1600cc00202e0149d70001600c080542e01508700016020150102e0142c70001600c151702e0143070001600c08054050b06a70d41600e32020150b80580d01600c080545c0b805805803020150102e0143080001602015010ec0b80570001600c08054ec0146a70000005803020010149d600016020150b8050005570d41600c080542e01559805803250080542e0143080000005803020c90b805605803020150102e0142c8
  | 8, 1, 11 => 0x58f200c080542e0142c80000005803020152d40560028005803020150b80570001646c03020150b80570001600c150b8010143070021905803020150b80570d01600c080542e00405805803020150b8050009d80003505803140150b80570001600c08056910b805705803020150b86b01420800016020150102e0143070001646c030542e0143070001646c08244150b80570001600c08054051a83070d01646c03020150b8058
  | 8, 1, 12 => 0x591b00c080542e014a280001646c08054040b80570001646c03020150146a70001643c030542e01430705803020150b8050003080d01643c03020150b805800000058f2020040b8056058bf00c0802c150b80580001600c080b8050809d72c4ad05803020150b8058058f200c080542e0143080001600c150b8050c04b70591b00c94020150b80580001600c080542e016447058030200b0542e0150a80000005803020150b8a26
  | 8, 1, 13 => 0x5803021250542e0143080001600c910542e0143072b41600cc0020150b805805803020151702e0140080001600c08054a90b80570d01600c08244150b805805803020150b8410142080001600cc00205c0b8057000000590f0201510405605803020150b8050c1ef8000ad05803020150040571301600c080542e0143080001600c08054e60b805700000058030203b0b805600000058030205c0040560001600c94020151ac057
  | 8, 1, 14 => 0x1600c150102e0143070d01600c08054040b8058000f105803020150b80572b41600c080542e0142080000005803020150b80560001600c940542e0143070d01600c94020150b80580001600c080542e014db705803020150b8050806a83c43405803020150b805800000058030542e0143060003405803020150b805705803020150b80101400805a2f46c03020150b805800034058030542e0143070591b00c080542e014008
  | 8, 1, 15 => 0x1600c94020150146a70000005808054040b80560000005803020150146a600016300080542e01455700000058bd0202e0149d600000058030201504405600000058150102e014306000000591b244150b80560000005803054051a83060003405808054040b80570003405803020150146a7000000580805401014556000ad058030210d0b80570590f00c080542e01400800000058080542e0153d60001600c94020150b8057
  | 8, 2, 0 => 0x560162fc03020150b80580001600c19020150b8057000163c8030542e01430705803020910542e0140080d0163c803020150b80580001625008054040b8057
  | 9, 0, 0 => 0x580375c080542e015cad05803020150b805705803020150b8051a9c3505803020150b80570001600c080542e0b181600c080542e1040570001600c080b8052758162fc03020150b805705803020150b86b015c1600c080542e0150a705803020150b805081c1600cc0020150b80570001600c080540101581600c080542e01559705803020150b805001c163c803020150b8057
  | 9, 0, 1 => 0x5803250080542e015c0005803020150b80560001600c150b8050c183405803020150b805705803020910542e015c1643c03020150b805705803020150b801015c1646c03020150b805705803020151702e015c1600c080542e01430705803020150b8050b1c1600c08054ec0b805705803020150b805275c00058080542e01455605803020150b805155c1600c08464150b8057
  | 9, 0, 2 => 0x5808054040b80560001600c08054051a981600c08054040b8057
  | 10, 0, 0 => 0x5803020150b8056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80b0ffe64defa3c0fc3887f9089ff80b0e239b6325f3800300f800000ffc00ffffe00003c0fc3880058c808834880201a1063e02c3888010880
  | 0, 1 => 0x1ddffbddfffffff88ff90887ffcb7e23ff6325fc0fc3880058c80f03f0e20004220320d23008068418f80b0e220163203c0fc3ff007ffe0
  | 0, 2 => 0xfffffe226442223fffff888010880ce3ccc03e1fd07299d96f078e8f05fe4b5e23fb6325fe0fc3888010880a9b48bc21da106226d2a00876841a
  | 0, 3 => 0xfffffe23fb6325e27d2e0087e841b07c07001fe0001fbe003f0ff00000f83f8e2201e32600000077076f77af83f8ffe01fffe000d20770027368
  | 0, 4 => 0xc83c8c0201e1063fffff888078c98f83f8e220042203c0fc388007fc80f80b0e2381632501fd3c771fa737ff83f0e239bff25fc02c3880058c80
  | 0, 5 => 0xc1fc3c001ffd00ea6daaf08768f1a8ff4f803ffa107c1fd3c771927368ffc00e23e000003c0fc388007fc80ae425a1e793f1cbff2c3ffff90880
  | 0, 6 => 0xffc00e23fe00003e0fe3888010880fffffffe01fff83fffff88e6d8c9777cb77fdfe5ef9f20f2300807f418fe000e23e0000003f03c00ff8001f
  | 0, 7 => 0xffc00ffffe00d8f38f33778790363fffffe23e042203f82c3888010880ce348c03e1a1063e62c3f88710880cfc07c03fe0001ff800388f800000
  | 0, 8 => 0x7f4f1dc009cd83c003fff000001fa9b6fbc21da3c7fe0fe388807fc98ce3ccc0201fd003e02c3888058c90a9800bc21c00003e0fe388807fc98
  | 0, 9 => 0xfe0b0e23e04220320f23008078418f83f0ffe01fff83fffff88ff9089f0fc0f0020000000c7ffcff07ffffffffffe221e4220c1fd3c777fa736f
  | 0, 10 => 0xf9b6affe1da3c6bdf2ff881958c88003ff00001ffffff8ff3888010880c9c83ddf8561dd3e02ff88e6d8c9ff9b6fffe1da3c7fe0fc3ffe6ffff7
  | 0, 11 => 0xf83f8ffe01fffe338f3f00f87f41ff9800ffe1c0000300f0300007f400fffffe239be327fff00fffff8000307f4f1ddfe9cdfff800388fe80000
  | 0, 12 => 0x1f4f1dc1fbddfffe2c3f8ff10880cfc00c03e00000227d3e0087e841fcfc00c03fe000000700c777fef77ffe0b0e23fa42202a7daef78768f7a
  | 0, 13 => 0xf9bf8fe21de3263c0fc388007fc80cfc00c03e000003fffff88f890885a0360bc001a3c01592550f78970e5fe3f0e220042203e72ff88e7d8c9f
  | 0, 14 => 0xf80b0e2219632481fd3c7779a736dce3ccc0201fd063f800388f800000a8368a0201a3063fffc3888010880c83c0c0381fd053e02c3888058c90
  | 0, 15 => 0xf80b0ffe00def8018d30771827368ce080c03e0400001fd3c77192737ff83f8fff9bffffe20d3e00806841fffcbfe23fe4227fe6feb888010880
  | 1, 0 => 0x7c0f001fe0007c0000077006f778f9cb3e239f6325f3901700f880005f83f8ffe01fff83ff2c38880108808874981e01a11e3ff017ffff80005
  | 1, 1 => 0xf80b0e238163203ff00388806f77ff80b0e23816325220d22008068418fe000e23e00000320d23008068418f80b0e238163203ff00388fe80000
  | 1, 2 => 0x7c0f000640002000000771927368f83f8e2201e3263e6febff877fffafe3fce220042203fffff88801089ff0000ffc0000003fffc3888010880
  | 1, 3 => 0xa9f6bbc21fa3c6fe6003ffe78000031c333fc1e02f8fe0fc388e07fc94000001ddffbdd83f8ff38880108808834880219a106bf8fe388f878c98
  | 1, 4 => 0xcfc03c03fe0000fe0d3f88e6a73680fc0f1dffe00dfc18d00771827360ce7cdc03e3fd077e02c388e6d8c80f03f0fe001ffe03e6feb888010880
  | 1, 5 => 0xfe3fce23fbff273e02c3888658c92fffffe23e1ff27220d227787e877bfe0b0e23fb6325fc0fc3ff0058c80f83f8e239be327c1f01c777f87367
  | 1, 6 => 0xffffffe3fdffe780700c770780363a8368bc201a3c63e02c3888058c90a8368a0219a3068c60c8ff0700be2fffffe23fbff27fe6febffe7fffff
  | 1, 7 => 0xffcb0fffff6325fe02c388e690880ffc33ffffe02f8ea7daef08768f1ace3ccc038161052a6daaf08748c12ffffffffe1ffff3ff0cfffff80880
  | 1, 8 => 0xfe000fffe0000001fd3c771fa736bffffafffffe3e6be6003f88700000ffffae220042201592410f78970e5000001dc19bddcbf8ff3fff87fffc
  | 1, 9 => 0xffc07ffffe0001ff8003fffe80000ce3ccc03fffd07ff8ff388f87fc9ca8368bc219a3c6aa6d82f08768f12ce3c0c03e1fd0000000077076f760
  | 1, 10 => 0xf80b0e239b63203e000388e680000fffffffe1dfffeaa6daaf08068f00a9b6bbc21da3c6cc00c0ff0000be0fe3fce23e1ff27000000770780363
  | 1, 11 => 0xf03f0ffc01ff203e72cfff8790be3b9f7bbfe1fa3feffffff88807fc8001c030001e0000d58251087897085fffffe23ff6327ea6daa808768c1a
  | 1, 12 => 0xce3c8c03e1e1063e6febf88778f9affffce22004220019014777fef77fa9b6abc21da3c03f8ff388f87fc9cce3ccc020040002a6daaf787e8f7b
  | 1, 13 => 0x7c0f1ddffbddfee6deaf88768f9affffcfffffff273e6febf8e7f8f9ff80b0e22196324bff003fff800000f80b0e220163202a0da2f08068f18
  | 1, 14 => 0x46084401e05c012e0de2ff8068ff8fffffffe01fffe3fffc3ffffffff7fe3fce238163253fff33ffffff41cffffffffff6325ea6d82f08768f00
  | 1, 15 => 0xfe3f0fffe1fff83e6feb888010880cfc03ddfe400d800000077006f760f83f0e239b6325fff00fffff80360f9bfafe21de3e68000000066c8417
  | 2, 0 => 0xa9b6aa0201a306019014007880005003fc00001ff27fe02c388ffd8c9f0fc0f003fa0007e26d2a0080684180640501de21c1973900300f880000
  | 2, 1 => 0xfff6afffffa3c6bf8ff388feffc9ffe3fce23fbff27fe02c388e058c94f03f0fe001e3e02a0082808648c12a9b6abde1dbfde80003c00000001f
  | 2, 2 => 0xffc30ffffe02f8fff0c3ffff80be00034f000009cda3e0fe3888010880a9b6abc21da3deffeffbf8ff7ff9effc00e239a00003e0fe388867fc9a
  | 2, 3 => 0xce3ccc1fe3fd1f7feffbf8ff7ff9ef00b0ffc004220000d3c00006f77fffff0ffffffff83e0003ffe680000efbeefc3fdffc7aa6daaf78768f7a
  | 2, 4 => 0xfffffffe01632001fd00771927360cffcfc03fffd07fff03fffff8001f0fc00003fe00003f8fc388feffc80b9f7bbe21da3e6800da800006ff7f
  | 2, 5 => 0x1fe0007e20d2200806f4185649543de24021400ff000007fffcffff0fffff63200c70c0ff0780be0f03f0ffc0042200000007766ef777
  | 2, 6 => 0xffffffe21de3e6aa6daa808000800003fa00001fffebfeffb888010880ce000ddfe000002e6deaf887e8f9b01c031dc0400d83fffff88991089f
  | 2, 7 => 0x5609443de05c3933ff3f00f87f41c003cc00001fd072a0da2808068c18fe3fcfffe1ffff119215007897005fe3fce23fbff273c0fc388007fc80
  | 2, 8 => 0x7f4f000609c0201fd3c77182736801c031dc1e00d8ffffff88807fc80b9b7abfe1da3febfffc3ffff908800000f1ddffbddfc06d28770127368
  | 2, 9 => 0xfe3fce23e1ff27227d2e778168778f1bfaffc05fffa000d00770027360f83f0e239bff25fe02d788e6d8c97fffffe22004220c0000000786f41c
  | 2, 10 => 0xffc03ffffe00d8fff0cfffff80883ce3ccc03e1fd07fffffff8e7f8f9ff9bfaffe1de3e6bff2ff88ffd8c9ff80b0e239a4225f38f3300feff41f
  | 2, 11 => 0x1c01da1c6be6febff877fffaf03f0fe001e3e0086088f70780b630634c000609c023e6fc3888010880c8080c038161053fffffffff90880
  | 2, 12 => 0xc83c8c0381fd072a6d82f08768f005649043de25c383ff003ff8700000fe3fcffffbfffffe0fe388807fc98cfc0fc03fe0007ea6daaf7876ff7a
  | 2, 13 => 0xfe3fce2201ff202a6daaf08068f1856094421e05c213e6dabff8768f1af80b0e2219632003803000f80001ca8360bc201a3c0338f0300f87f414
  | 2, 14 => 0xffc33ffffe02f8000f3c00007f41fa9b6aa1fe21e197c0fc3ff7ffffe0f9cb3e23ff6327c00000077887065ffffffff9bfffdfc0fc3f80078f80
  | 2, 15 => 0xf03f0ffc01e3e03ff0c3ffff80883003fc00001ff27001004070000060a9b6abde1da3debf8fc388f87fc80ffc32ffffe02f8bf8ff388fe90880
  | 3, 0 => 0xa9f6bbde1fa3dec1fd28771927368f83f8e2201e3263e62c3ff8710880ce3ccc03e161052a6002f78700000ffc03ffffe00003ff00fffff80363
  | 3, 1 => 0xa9b6aa0219a306be02c3ff801088007c0f1dc6400da3e02c388e658c96000001dd9bbdd8378f7308f8ff49df83f0e220042203dffffff007ffe0
  | 3, 2 => 0xce3ccddfe1fddf3fe003f8ff00000de7ddc23e3fd277e0fe388807fc98f80b0e220163203e0fe3ff807fff8f9bfaffe1de3e6b20f0300807f400
  | 3, 3 => 0xaff6fbc3ffa3c7fff003ffff80061f84b1e239b6325dd82d1887e97887fe0b4e23e05e21379f7708f87f49ca9b6abc21dbfdebd8ff3ff187ffe8
  | 3, 4 => 0x1ddfe1cd9c1fd3c771927360ce3c0c03e1fd003ffd03ffffa736007c001dc640000000ff000007ffff01f4f1dc049cda3ff0c3ffff80880
  | 3, 5 => 0xa9b68bc21da3063e6febf8877ff9aa9f6bbde1fa3deff92d788ffd8c9fffbfefe3ffffe7ee6deaff87e8ffbfe0b0fffe042203e6feb888078c98
  | 3, 6 => 0xf03f0e2001e3202a6daaf78768f1ace3cdc03e1fd077e6feb888658c92ffbfee23e1ff27220d2270806871831c333fc1e02f83fffc3fffffffe0
  | 3, 7 => 0x1ddfdbddfae7deaff87e8ffa000001dc0000d82a0d82f08668f12f00b0ffc0163203ff257ffff90080003fc00001ff273e0fc388807fc80
  | 3, 8 => 0x56094421e05c2101fd30771927368ffc00ffffe00d83f8ff3f8f87ff9cce3ccc03fbfd07fe02c3ffe7d8ff7f03f0fe001ffe0000f3000007f77f
  | 3, 9 => 0xf83ffe2201fffff38f3300f8ff41df80b0e239b6324be02c3ffe6d8ff7b9f7bbe21fa3e6d582510f78970e5fe3fce23e1ff273f8fc388f810880
  | 3, 10 => 0xffc00e220000003ff003ffff80005f9bf0fe21de3e02a0da2808068c18fffffe239bff25f38f3300f87f40001c0f1ddffbddffbffbff0fffff1f
  | 3, 11 => 0xf8000ffe0000003e02c388e6d8c94fffffe22044220000000770027360f03f0ffc01fffa01fd3c000000000fe4b5e3fe25e39739f3f00f8ff41f
  | 3, 12 => 0xffffffffe1fff80c70ccff0000be057c975fdfe5cf9fe0fe3ff807fff8f9800ffe1c00003e0fe388807fc98ffcb0ffe016320338f3377f97f77c
  | 3, 13 => 0x980a0021c0006800ffc00007fffa4648541de05c192a6daaf08768f1ffffffe23ffff27c18d3077002736001fff1dc1fffffd59255087897085
  | 3, 14 => 0xffffffe3ffffe7ea7dbef087e8f1fc83c8c0201fd0600703c00078001fffc95ffffe40217fffff889810880fe3f0e23e1ff203fffff888010888
  | 3, 15 => 0xfe3fce23f9ff27be62c3ff8710880f00b0e200163203ff00388ff80000fffffe23e24227fff003ffff8036031c333fc1c02f8b38f3f00f87f77c
  | 4, 0 => 0xfe030fffe002f800000077010036031c333fc1e0220c3f03c77ffa737fffcb0fffff63203c0fc3ff017ffe0a9b6aa021d230683f03c77ff8037f
  | 4, 1 => 0xfff6ffffffa3c7c0000000006f77ff80b0fff9bfffde20d2a00806841af80b0e238042203fffff889837888ce3ccc03e1fd1f4c70cc880680883
  | 4, 2 => 0xa9820bc21c02002a6daa808648c12f83f8fe201e3e63e0fc3f88078f800fc0f003fe9cdfffff3fffffff41fce3ccc03e1fddf3e6fc3f88778f80
  | 4, 3 => 0xffffce23e1ff273ff007ffff80001003ff00001ff27ff8003fff800000ffff0e239b632003f03c00ff80017fffffffffffff83e0ff388807fc9c
  | 4, 4 => 0x640501c601c183ff03f88ff8001ff03f0e20016320000000000027368ffffffe3ffe3e7c000007767ef77ff83f8fe201e3e63f82c3fff810880
  | 4, 5 => 0xffffcfffffffff3fffc3ffffffc80ffffafffffe3e6be6febff807ffe00fc0f0039a0005c3f03c00ff80000aff6fa03fe0207fffffff88078f80
  | 4, 6 => 0xffffffffffe3e6be0fc3ffe6fffe0f80b0fff9b6325c1fd3c771900000f03f0e2001e3203ff003ff8000000a9b6abde1dbfdebfffff888058c80
  | 4, 7 => 0xf9bfafe201e3e03e0fe3f8e078f9cf03f0ffde1ffff3e0fc388e058c94ffc00e23fe00003c0fc3ff007fc80ffffaffffffffebe6fc3ff877ffe0
  | 4, 8 => 0xb0000016325c3fd3c00ffa737ff83f0e239a4220000fc000007ffe0f83f0e2219632481903c00788001f300302201a0220ebfdbe808000800
  | 4, 9 => 0xf001fe0007fe6febf88778f9afffffffe0042203fffffffe7fffff000001ddfe00003fffffffff9089ff83f0e2200422002000000e680017
  | 4, 10 => 0xf03f0ffc1ffff8fe6febffe6ffff7ffc00fffffbdd83ff2c3f88758c92ffbfeffffdffff819014771927368ce3ccc03e040073e6feb88e078c9c
  | 4, 11 => 0x3ff0000042203f8ff3ff807ffe031c33220000220000000770000000f03f0ffde3fff9739f3707f87f47c300302200002203ffff3ffffffc9f
  | 4, 12 => 0xf80b0fe39fe3e7c00d0000000000000000000001c194002c0000058c80a9b6abc39fa3c7d402410f00170e0500904218240217fffffff8010be0
  | 4, 13 => 0xf03f0ffc01e3e03fffffffffffc9cf9bfaffe1c422001f03c071907068ffbfefffffffffff8ff3fff810880fffffe238242217e0fc3ff867fff2
  | 4, 14 => 0xf80b0e3ffb7f3dfe0fc3f8e6f8f97ffffffe39be3e5fe6fc3f88710880ffcb0e239b6325c00000007fef77f0000001c601c183fffff88807ffe0
  | 4, 15 => 0xfffffe221a4220fe6febff8778f9a000000000000d8fff003ffffc8417f03f0e200163203e6febf88778f9affffffffffff27c1f03c771927368
  | 5, 0 => 0x3401c00080c03ffff3ffffffc9cfe3fcfff9bfffdc1fd3c700120308004010000200007fffffffffd8c80003ff000016325fffffff88710880
  | 5, 1 => 0xc8080c039b6105fffff3fffffffff00340000009cd83e0fc3ffe07fff4ffc0fe23fe0007f3f23f00ffd841fa9b6abc39fa3c7c3803000fe8001f
  | 5, 2 => 0x640501de21c1943f00000ff80017fffffe23e1ff27000000777fc84170000001c001c1800700c771927368f9bfae239b6325ffffff88e690897
  | 5, 3 => 0xa9b6aa021c0206819014001800000ffc00ffffe9cda3c7fcfff007ffe0aff6fbc27da3c6bf8ff388e6d8c97ffffffe21de3e6bff03fffff80008
  | 5, 4 => 0x1dde1bddf3ff003ffff80017ffc00ffffe1c19400fc000007fff7f03f0ffd83fff940003c000000008f80b0e3f9b7f3dc06d28700120308
  | 5, 5 => 0xf03f0ffc01fffffffffffffff8f9fa9b6abde7dbfdebc02c3880058c800fc0f01ffe1c1ffc0fc3f80078f80f98b0fe39f6325fe0fff88e6d8c97
  | 5, 6 => 0xfffffffffffffe959255086090085ffffffe201e3e03fffffff9910880000000001e0000c1f03c001f8000bf83f0fff9b6325c0000077196f77f
  | 5, 7 => 0xf00b0fe00163203fffff88e058c94f03ffffc01fff83e62eb88e7d8c9fa9b6fbc21dbfde80000c0000000030674f01c609cda3f82f388fed8c9f
  | 5, 8 => 0x6400023f8ff3fff87fc9cf03f0ffc65fffa3e000388e6800170fc0f0021c0006bfffffff877ffe006405001fe0007c00014000000005
  | 5, 9 => 0xfffffffffffffdfffffffffefffff5009043d825c397fffc3fffff8f800000f00001bddffff2ff888010880ffffffff9b6325fe6feb88807fc98
  | 5, 10 => 0xffffffe39f6325ffffffff8037be0ce3ccddfe1fddf3fffff88ff90880afc0fbc3fe0007ffffffffe6fffe0ffff0fe21de3e03e02c388e6fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x886488023d5fdc44ab0425800000e679b676df3a82322fb62018ffe08fffff88063d5fdfff54fffe78aa08882ad8006000000000000000
  | 0, 1 => 0xeefffef6ffffffc44000424000000e679b676dfd5fdfdd44ddfe7f57f711000109033a82322fb6201800000e65136769fd5fdfff54fffe7
  | 0, 2 => 0xfffff1102410923ffffc440004240ceb8cc8bedfc0728498af00460f0200000e679b676dfd5fdc440004240aba08bc2bd800622a82220ab60018
  | 0, 3 => 0xffffffffffffffe2a82220ab60018000000000000003be823f2ff620188aa08882ad8006000003bbfffbdbffffffffffffffffffffc661926248
  | 0, 4 => 0xcea08c8bed88063ffffe64ab642588aa080000000003d5fdf66507f24400000e679b676dfffffc661926248f57f7fffdbfffdc000039944d9da7
  | 0, 5 => 0xc4384c8941fc012ae9aaf0af60f1a8aa08882ad80063ffffc661926248ffe08d9bed88063d5fdfff54fffe754595a5ad91b54bff823ffffe2018
  | 0, 6 => 0xcea08eefff88063ffffc440004240fffffffd53fff9ffffffdde6ddff7755f777d527ff9f3ae3322fb7f01cffe08d9bed880602a02000ab00018
  | 0, 7 => 0xffe08fffff8b6ef3ae30990484da3fffffd9bed989633a820000000000cea08c8bed88062ae822f0af60018cea08c8bed88063ff82366fb62018
  | 0, 8 => 0xfffff1984098903d5803ff54e2000aba6abc2bd83c6bffffffffffffffceb8cc8941fc0100000399e6d9db7aba08bc2bd800633ae33bbffffdbf
  | 0, 9 => 0xcea08c8bed880622a82220ab60018f57f7ffd53fff9fffffc44ab042580a8080000000000c57dcdd049dfe7fffff1100010903ffffc661926248
  | 0, 10 => 0xffe6afffff8bc682a023994dd9daf001f70000077f9fffffc44000424031473d1389649500000399e6d9db7ffe6afffff8bc6bd5fdffff6ffff7
  | 0, 11 => 0xfffffffffffffff3ae3322fb7f01cffe08fffff8806310e1322507f004fffffff7bff7fffff823ffffe2018fffff19aec989633a823bbffe2018
  | 0, 12 => 0x315f73741277f9fbe823f2ff62018cea08c8bed880622a82220ab60018cea08c8bed8806000003bbfffbdbfcea08eefff88062ef9eef4af60f5a
  | 0, 13 => 0xaba08bc2bd8006310e13bb54ffda7ffe08d9bed88063ffffc440004240a1262bc01183c09516550f509f0e5fffff11000109000000399e6d9db7
  | 0, 14 => 0xe679b676dfffffc661926248ceb8cc8bedfc0733a82322fb620188aa08882ad80063ffffc440004240c4384c8bc9fc0500000399e6d9db7
  | 0, 15 => 0x884088003ffffc661926248cea08c8bed88063ffffc661926248ffffffffffffffe2a82220ab600180a808002ac00063ffffc440004240
  | 1, 0 => 0xa808002ac0006000003bbfffbdbf00000e679b676df3a82322fb62018fffffffd53fff9fff8204400000009ae19892ad80163ff823ffffe2018
  | 1, 1 => 0xe679b676dfff820440019da700000e679b676de2a82322fb62018cea08eefff880633a82322fb6201800000e679b676dfff823ffffe2018
  | 1, 2 => 0xa808000240002000000221922008cea08c8bed88063ffffffffffffffceb8c0000010003ffffc440004240f5600ffd5388003ffffc440004240
  | 1, 3 => 0xaba6abc2bd83c6bff823ffffe2018314733741203f8fd5fdf66f27f25400000eefffef6ffffffc4400042408aa08882ad800633a82322fb62018
  | 1, 4 => 0xcea08c8bed88060007df99e6c42500a808002ac00063ffffc661926248ceb8cc8bedfc0700000399e6d9db7f57f7ffd53fff9fffffc440004240
  | 1, 5 => 0xceb8ceeffffc0700000399e6d9db7fffffd9bedfc9722a822b9afe0dbbcea08eefffef6ffd5fdfff54fffe78aa08ee7bfe76fdd57dddf549ffe7
  | 1, 6 => 0xffffffdbfdffd78c51ccdd0480fe3aba6abc2bd83c680000200a2400108aa08ac2bd83468c51ccdd0480fe3fffffffffffffffffffffffffffff
  | 1, 7 => 0xffe08fffffef6fc0000399e6c0010ffe7bfffff8bfeeae9aaf0af60f1aceb8cc038974052ae9aaf0af60f1afffffffffffffffff9efffffe2258
  | 1, 8 => 0xffe08fffff88063ffffc661926248ffe6afffff8bc6aae822f0af60018fffff1100010901516550f509f0e500000eefdbef6dfffffffffffffff
  | 1, 9 => 0xffe08fffff88063ff823ffffe2018ceb8cc8bedfc0733ae33bbffffdbfaba6abc2bd83c6aae9aaf0af60f1aceb8cc8bedfc07000003bbfffbdbf
  | 1, 10 => 0xe679b676dc0000399e6c0010ffffffffffffffeae9aaf00460f02aba6abc2bd83c68c51ccdd0480fe3ceb8cc8bedfc07000000990480da3
  | 1, 11 => 0xf57f7ffd53fff9cc51ccdd0480fe3bbe7bbf6bf83feffffffff54fffe7000000000000001106110b509f0a5ffffff77bf77ffe2a822b0af60d1a
  | 1, 12 => 0xcea08c8bed88062ae9aaf0af60f1afffff110001090000003bbfffbdbfaba6abc2bd83c6bfffff66fb7f25cceb8c0000010002ae9aaf9afe0fbb
  | 1, 13 => 0xa808eefffef6feae9aaf9afe0fbbfff8cffffffc072ae9abf9eff9fbf00000a42990344bff823ffffe201800000e65136769eae9aaf0af60f1a
  | 1, 14 => 0x44184409407c012ef9eefdafe0ffbfffffffffffffffffffffffffffffffffff779b77fdfffe33ffffff01cffffffffffffffeae9aaf0af60f1a
  | 1, 15 => 0xffffffffffffffeae9a8400000200ffe7bd9bed8896000003bb54fbda7f57f7f779b77fdfff9efffffe2258fffffbd2bd93d680000399e6d9db7
  | 2, 0 => 0xaba6a982ad808600000000000000000184000007769c0000399efd9dbf0a808002ac00062ae9aa60ab602185459543d427c3973a82322fb62018
  | 2, 1 => 0xffe6afffff8bc6bffffffffffffffceb8ceefffff6fc0000300e259014a1262fe513e7e9c0000290a640d12aba6abcafd8bc6800000000000000
  | 2, 2 => 0xffe7bfffff8bfefff9efffffe2ffb001f70000010903ffffc440004240aba6abc2bd83eefbefbbf2ff7ff1effe08f779b000433ae33bbffffdbf
  | 2, 3 => 0xceb8ccafeffc2f7befbbfbfffffbff5600ffd5388000007dc00001dfe7fffffffffffffffd5803fff6e2010efbeefcbfdffc7aae9aaf9afe0fbb
  | 2, 4 => 0xfffffffd53fff9fffffc661926248ceb8cc8bedfc073ff823ffffe20180a808002ac000633ae33bbffffdbfbbe7bbd2bd83d6800188000019fa7
  | 2, 5 => 0x2ac000622a82322fb7b01c5459543d427c394007dc00001dfe7ffffffffffffffcc51ccdd0480fe3f57f7ffd539890000003bbf6fbdb7
  | 2, 6 => 0xfffffbd2bd93d6aae9a8400000200001f70000077f9fffffc440004240ffe08d9bed88062ae9aaf9afe0fbb314731100000903ffffc440904248
  | 2, 7 => 0x5459543d427c397fffff66fb7f25c001840000074012ae9aa60ab60218ffffffffffffffd1061102501f004ceb8ceefffff6ff10e1322507f004
  | 2, 8 => 0xfffff1986498923ffffc661926248314731100000903fffff66507f244bbe7bbf6bf83feffffffffffe625800000eefffef6ffffffc661926248
  | 2, 9 => 0xceb8ceefffff6feef9ee64ab60258fffffffd77fffbfd5fdc661026240c4384eefdbff6dc0000399e6d9db7fffff11000109000000322fb7b01c
  | 2, 10 => 0xffe7bfffff8bfefff9efffffe2ffbceb8cc8bedfc073ffffffdeffdfffffe6afffff8bc682a02399efd9dbf0000000288000433ae3322fb7f01c
  | 2, 11 => 0xac2bd8346bffffffffffffffa1262bc01183c0884188d90480fa3ceb8c0886498023ffffc44000424000000c038964053fffffffffe6258
  | 2, 12 => 0xceb8cc8bedfc072ae9aaf0af60f1a5459543d427c397ff823ffffe2018ffffffffffffffffffff66fb7f25ccea08c8bed88062ae9abfbfffbfbf
  | 2, 13 => 0xceb8ceed53ff69eae9aaf0af60f1a44184409407c013ff9abffffe2f1a00000e679b676dc2a02000ab00018a1262bc01183c0b3ae3322fb7f01c
  | 2, 14 => 0xffe7bfffff8bfec0061000001d004aba6a52d426ca97d5fdffffffffff00000e67bf676fc000010b509b0a5ffffffffdbfffdfd5fdef40464f42
  | 2, 15 => 0xf57f7ffd53fff9fff823ffffe2dbb00184000007401041044040000040aba6abc2bd83c6b3ae3322fb7f01cffe7bfffff8bfef3ae33bbffe6018
  | 3, 0 => 0xbbe7bbd2bd83d6bffffc6619262488aa08ee7bfe76ffff823ffffe2018ceb8cc8bedfc073ff822f6bf62018ffe08fffff88063ff9efffffe2258
  | 3, 1 => 0xaba6abc2bd83c6bd5803ff54e20003bc7b11024009200000399e6d9db700000eefdbef6df3ae332bfbff0bdf57f71100010903fffffff54fffe7
  | 3, 2 => 0xfffffd9bedfc973be823f2ff62018def9dcbfeffc3f73ae3322fb7f01c00000e65136769fffffffffffffffffe6afffff8bc6b10e1322507f004
  | 3, 3 => 0xaba6abc2bd83c6bff823ffffe20b900000e679b676dd106119b549fda744184409407c0137be7726fb7f05caba6abc2bd83c6bfffffff5dfffef
  | 3, 4 => 0x66d526f69fffffc661926248ceb8cc8bedfc073fffffffffe6258ffe081986488020007dc00001dfe7315f71100010903ff823ffffe2dbb
  | 3, 5 => 0xaba08bc2bd80063befbbfbfffffbfbbe7bbf6bf83fec0000399efd9dbfefbeefefffffefeef9eefdafe0ffbffe08fffff88062ae9aa60ab60218
  | 3, 6 => 0xf57f79900190903ff9aaf6bf62f1aceb8cc8bedfc073fffffdde6ddff7fffffd9bedfc972ae9aa60ab60218314733741203f8fffffffffffffff
  | 3, 7 => 0xeefffef6feef9eefdafe0ffb00000264120368e8498af0a660f12f5600ffd53ef69fffe77ffffe6058001f7000007491310e1322507f004
  | 3, 8 => 0x4418442d427c297ffffc661926248ffe08fffff8b6efbefbbfbfffffbfceb8ceefffff6fc0000399e6d9db7f57f7fd951ffd180061000001dda7
  | 3, 9 => 0x1f70000077f9f3ae3322fb7f01c00000e679b676dcc51cfdde6d9ff7bbe7bbf6bf83fed516550f509f0e5ffffffffffffffffffff66fb66258
  | 3, 10 => 0xffe081100000003ff823ffffe2018aba6abc2bd83c6a2a822b0af60d1affffffffdbfffdf3ae3322fb7f01c00000eefffef6ffbefbbf2ff7ff1e
  | 3, 11 => 0xf5600ffd53880000000399e6d9db7fffff110001090000000221022000f57f7ffd53fff9fffffc4400042405459543d427c3973ae3322fb7f01c
  | 3, 12 => 0xffffffffffffffcc51ccdd0480fe3755f777d527ff9fffffffffffffffffe08fffff880633ae3322fb7f01cffe08ffd53ef69f3ae3322fb7f01c
  | 3, 13 => 0xa808002ac00060007dc00001dfe754595419407c112ae9aaf0af60f1aceb8ceefffff6ffffffc661026240315f73741277f9d516550f509f0e5
  | 3, 14 => 0xffffffffffffffeae9aaf0af60f1aceb8cc8bedfc07000000000000000fff9dffffffc3f7ffffc440004240ceb8cc8bedfc073ffffc440004240
  | 3, 15 => 0xceb8cecbfdff47bff823ffffe2018c4200eed53ef69fff82366fb62018fffff1100010903ff823ffffe2018314733741203f8f3afff22fb7f25c
  | 4, 0 => 0xffe7bfffff8bfec00000000000000314733741203f8c2a02022bb22018ffe08fffffef6ffd5fdfff54fffe7aba6ab42bd03c682a02099af80dbb
  | 4, 1 => 0xffe6afffff8bc6800000000019da700000eefdbef6de2a82220ab6001800000c038900043ffffc661926248ceb8cc8bedfc2f4c51ccdd0480fe3
  | 4, 2 => 0xaba08bc2bd80062ae9aad0a640f12aba6abc2bd83c6a8498af00460f020a808002ac00063ffe33ffffff01cceb8cc8bedfc072ae9aaf0af60f1a
  | 4, 3 => 0xfffffd9bedfc973ff823ffffe2018001f70000077f9fff823ffffe2018ffffff779b77fdc2a02000ab00018ffffffffffffffc0061000001d004
  | 4, 4 => 0x545950184018103ff82044ab00018c4384e65137769c00000000000000fffffbd2bd93d6800003bbfffbdbfaba6abc2bd83c6bff823ffffe2018
  | 4, 5 => 0xfffffffffffffffffe33ffffffdbfffe6afffffefefffffffff54fffe70a80800288000402a02000ab00018aba6a102ac00863ffffffd44fdfe7
  | 4, 6 => 0xffffffffff9bd6bd5fdffff6ffff7f5600fffdbef6dfffffc66192624880200ee513e769fff823ff54e2000fffffbdafd9bd6bfffffdd44ddfe7
  | 4, 7 => 0xaba6afe513e7e9eae9abf9eff9fbff57f7ffffffffffd5fdf44e25d2540a808e67bf00063d5fdfff54ff244fffffffffffffffffffffffffffff
  | 4, 8 => 0x6769c2a7fc00ab04258f57f7f779b10940007dc00001dfe7f57f7b529913d480000000000000000000264120368eae9a8400000200
  | 4, 9 => 0x2ac00062ae9abf9eff9fbffffffffd5398903ffffffffffffff00000eefff88063fffffffffe6258f57f711000109000000000a200010
  | 4, 10 => 0xf57f7ffd53fff9fffffffff6ffff7ffe08fffffef6ffff822f4af60d1affffffffffffffd51654261926048ceb8c002ac10062ae9ab60eb7921c
  | 4, 11 => 0x1f70000010903fffffff54fffe731473110000090000003bb54e2000f57f7ffd53fff9f7be7726fb7f05c00000264120368fffe33ffffffdbf
  | 4, 12 => 0xee7bfe76ffd5fdc44000424000000000006429400000000019da7aba6afe7bfe7efd516550f509f0e5000004250264297ffffcdd0484fe3
  | 4, 13 => 0xf5662ffd53efe9ffffffffffff25cffffffffff989617b674061906048ffffffffffffffffffffffffe6258fffff5350274b97d5fdffff6ffff7
  | 4, 14 => 0xe6fdb6f6de8498bf9e6f9fb7fffffff79bf7fdfffffef4af64258ffe08f779b676dc0000000ab19dbf000000084008003ffffc44001dfe7
  | 4, 15 => 0xfffff3741213f8fff9abfffffbfbf00000000000368fff823fffffbdbff57f7b501113d0bffffffdeffdfffffffffffffffffc2a020221922008
  | 5, 0 => 0xa12621800080803ffe33ffffffdbfffffffffdbfffdfffffc640924248000000000000003ffffffffffffff001f70000077f9fffffef4af64258
  | 5, 1 => 0xc038964053ffffffffffffff001f70000010903d5fdffff6ffff70a808e67bf000602a02300eb5901caba6abc2bd83c682a02000ab00018
  | 5, 2 => 0x42d426c2942a02000ab00018ffffffffffffffc00003bbfffbdbf0000042d426c294c51cc661922248aba6af679b67edfffffc44a204250
  | 5, 3 => 0xaba6a102ac0086000000000000000ffe08fffff88063d5fdfff54fffe7aba6abc2bd83c6b3ae3399e6dddb7fffffff7bff7fffff823ffffe2018
  | 5, 4 => 0xeefffef6ffff823ffffe2018ffe08fffffec2f4007dc00001dfe7f57f7ffd53fff9c0000000000000054595e7fdb7f7deae9a8600920208
  | 5, 5 => 0xf57f7ffd53fff9fffffffffffffffaba6abcafd8bc6bd5803dd44d9da75ed9d01aec18163d5fdffd44fdfe7aba08fe7bfe76fc007df99e6ddff7
  | 5, 6 => 0xffffffffffffffd516550d409d0e5fffffbd01193d0bffffc6619262480000000000000002a020000900008f57f7fffdbfffdc0000022193bdaf
  | 5, 7 => 0xa1200fe513e769ffffff44e25d254f57f7ffd53fff9c2a02399efd9dbfabbffbc2bd93d6800000000000000545f701840189002a02399efd9dbf
  | 5, 8 => 0x2400023fffffffffff25cf57f7ffd77fffbc0000399e6c00100a808002ac00063ffffffffffffff00000002ac0006000000000000000
  | 5, 9 => 0xfffffffffffffffffffffffffffff5459543d427c397fffffffffe6f5a00000000006769c2a020000000000ffffffffdbfffdffffff66fb7f25c
  | 5, 10 => 0xfffffff7bff7fffffffc661026240ceb8ceefffff6ffffffc44ab04258aba08bc2bd80063ffffffff6ffff7fffffbd2bd93d680000399e6d9db7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 728 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 728 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 728 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 728 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 321
  | 6 => 2143
  | 7 => 3773
  | 8 => 668
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf39eaab3ab90a5b78a04f643
  | 5, 0 => 0x1d992fcb1d397f2a1ccd52781cb0dca21c98dc341bc0ad591b399b051a74a85719c92bec194a5e0818f7c468174de19a171af1c91713d39114e3b30514bfa78814a357f3143e651613df6c0a13abd087137b761a134bcc8512a350311267dbf911bbf28a11a1ccf1112783bb11050dd7106d8df8106314d20f07cec30f00b08b0eead8eb0ec038f00eac3bae0e939aac0d9fed260d464db80c6bd9700bb38c4e0b568a740aac7355096d23d709139f030805966206f15e6506c0b9ea05cd3e52048dbfe10485544b0454fa2b0439be2804329ff0041b819103ce00a4032c4a1803252be00284c74f024cc9ae0247475901f1941701dfafd30114a541007a98c1
  | 5, 1 => 0x426dfb6e424bf6f2422d6fea41b04e324142e6383f681ded3f4ef5a13f4667593ef7f0b23e79cc773e4a71d43db4f2873d9b97143d00fc583b08a5173aca3eea3a4fc4c638e489e038396e403763e5c336df726e36d8543635b508ce3510319f3504ca2c34fdabf431e0d3be31d9b58630b4905d308c9c66305fbaa62fc509e62f53afbc2f4430002d91799f2d1e9f032d1debc72c74013b2c48d1f82b7be10c2b549cd02b4d7e982a56539c29d9949929208fbc28eb957e2815d50e2815abc627c224492770efd42619505225eddb2e25ed996c2578316624cc819b249fb31e2486f9fc2477a27c24708444237f75ef221f5a48209b40911fc64ef51eddb741
  | 5, 2 => 0x700a2ae76f05fc0b6e4af21b6cee0a5e6c8909f56c81ebbd6b81ebda6b530b51689824ff6844b672671084066550ca7164de7c976462028d63b923b463a014d061f49cde5fedfb0b5fba92f55f92c6a75ee8b3cc5ecb74895e5db76e5e2bd8fa5e121cce5c930bcd5c16a0575bf0bdce5bb9e9785ae437d95a6aea965a5aa1d2566e99ae5566050d54a2824e549b6416547f972554698e515420aa8553052ae851db23a1517a4ba2517945ad5040a7ee4fdf2dd64f25a0544f18ec8b4ef3feeb4e49e7cc4e42c9944a57102949a15b3a482b345847b8f608472bb87046e5d8dd46dc3c4946ae683f45b74e784561867f454b7dab44c1af8f440132f242bd12fb
  | 5, 3 => 0xaf1f6051af184219adab5a05ad4915c3ad2a5dd1acdb5f4babbbea46ab93e6d6ab8819feab320009aa7a8fa9a9a66126a7cbd0d8a756982ba713bb3ba6eaf0aba4334a62a3122b22a2ff3740a08e5993a0843490a07850bf9df8e2aa9de9e60f9d96461a9ac2f5049a7fdcf89a48386a99afe6e299083f6a970b735e94cb6b979351b8c0908c7c609084437c8f4a7b668c8a554588fefaf688f7dcbe87d681f285fb53bb85d486f084ae392a8356e037833c423f80412db77f5b97de7e79481a7df342237d7c6d427d4633e87b467f537b353d707b1131f37aa0bcf179e6df7277e6e17077411aa875d9803d757729fd7424977c72fcaf11718f8e7d7047baa5
  | 5, 4 => 0xff621f85f50cbb63f341fdf7ef2a3d15ee437406edf3aedcec2db412eb5d4fedeb44f2eeea886522ea8146eae6958d7fe5c4e77be4a26ce4ddff5637dbe10172d890c768d868e00ed861c1d6d65477e1d4e99f67d4331d88d3939798d367747ed3206ab5d1470194d0848c33ceacc185cdbec26acc3f5e4acb6bd6b1cac1081aca880a88c98fb280c972e00ac8b251fec852a2dbc575af64c4d22e5ac461dadec3f70916c09c49b1bffca2b0bf726cb0be6e85f8bd4c078bbbecf9f1baa8bbefba82cc8dba2462e1b923932bb90e59a6b7baedbbb6667bddb6603677b6118e2db505e2d3b4eb9dddb495edeab3e52f1cb3c20859b23e4453b08cbd10af7fa041
  | 5, 5 => 0xffe24739
  | 6, 0 => 0x46fea3e0466522c04594cde04541d57044a9090043610f4041e3246041895a1040b644d0407f82703fca8f203f476ae03e4b40303ce00a403c78c5103c4afa403ac956c03a8ab9303a755050398901a03861eaa0329864c031c1cfd03168df80313560a030bc72d02fc5e8b02dc985302d1b86d02cecc1602a3320a023b255e023702f50234072602302f9c02262cfd0218a31f01df239e01c5e34501ad16a601a993b0019ff1af018542dc016f8f7701402a1a01244f94012397c901171e46010779bb01005b8300effc5c00e5a7c700c2178500aabb8900aa17610082cdf500520842004aac56003fa85d003c319b003632c8002b853a001cc1890011bbc1
  | 6, 1 => 0x92aec9a0921a83f091f9f9b09041a2308f576a908f3555e08dc42e908cf8c1508b2bd3208abeda9089847330862bfbb08621779085d874a085c4c2508552ded083fd6c207f57a6707e48acb07d0b89c07c35b2d07bbfadb07aa1255078415160776ce67076c1b49074872760741815a073acb2f0713a71306cf67a906a3543f069b3a69068a6729067f54230677f2cd06597eda065099c506122c3c05feafbf05f697fc05adc9ba05a1270b059c5acc0586ad8005804df105741486056796aa055b48e2055b3ed9053f1801052a91c4051b87720518ed74050715860502d7b104f24d0204ea178b04cefeba04be0de904bbe6f504a3e0680497d1820493e316
  | 6, 2 => 0xd39a4c90cf7bd790ce46ac00ce130140cb51b660ca499220c8167f70c694c660c6917d10c54859c0c492d430c4351780c3b8c510c2d57bb0c28af840c1f53730c159f1b0c125d9a0c04dea70bfc23740be3f2fe0be1893b0bdcf0660bcd5c810bc936950bbdfb110bbdc15c0bb977120bb3e3640bb396000ba4357e0b89ac6b0b8835fb0b81400a0b423c7b0b1dc75d0b1419b90b1384960b0b42ed0b0009ac0af651d60af529680acd18c60ac5fa8e0aac73550aa981390aa2c8ac0a9b32620a5057d80a4538450a41853d0a2ecd8f0a2026d309fb3c5c09da021809d4ec3909cfb8a109b7185f099f17f1098ce07609622a18095b0be0094deb5e09308004
  | 6, 3 => 0x125d762e1229be4a121e83af121aca4f1218cbcf12049cb811fcb72711dcd26511bc492b11b9ea5311ad89dc11a66ba4119539a1118d35b91182bb90117dde391172e97711709c8b116f2916112dcab31121f653111ec1151108714b11050dd711026af110d004e010b0e62c108b7565106d57001068fa9610602863105f31e91045f318102f0ae310089d6d0fe1972d0f975a9e0f6b31110f490ca60f410bc80f0663670ef8f9200ed412910ec5ae070e7827510e70009b0e68e2630e66bba30e61c0690e5630170e3bae7c0e2ed27e0e2e1fef0e14dfde0ddc7dfb0dce2e5e0dcc58510dc8e37c0db697c60daf89000da17c4e0d90725e0d6d11850d517d3b
  | 6, 4 => 0x172e256417148d0116f5456916ac6c9516902009168c40ba1686db6f1677d511165395641646fc6115f89faa15f1d13b15eedf5715e8709215cc3fb115a5a3be15a1bdb5159c7a3a15885cc3157dd462157931d115737ecb157047721555c716154f9cfb152ee472150a53e814d96dba14ae7cc114948aa21486bb2414806822147ff2641477140e147126921455a19f1451fd60144adf281437be7d1436a79e14355e33141e177914182ab414169f1d14029a2b13ebb55913c669d713c1f59a13c0de5c13a9a69b13a36ac2139d48e9138e9ffe13786cfa13716db8136a4f80135866411336a64712fcb18d12ed4e1f12cf0b4712c94af212c18c23127e0dd4
  | 6, 5 => 0x1bd021d61bbf72901ba3d1fb1b953e4f1b8369fd1b6b542c1b5f323e1b5de9e51b45b04a1b399b051b1526b31ae3713f1ad4f1601acdd3281a9318241a89d12e1a8834711a86a0ef1a787f001a68249c1a4e99e91a473bfc1a3f7ea61a3a91541a36d7801a2167a61a0a7e0d1a09a7a919fb6a7c19d8a6b719c0d20319a4bd93197dadc4197a3cf8197a106519550f6e195219b4194e8208192fc6101929fcdf1922b65818f17efc18eb332c18c31148189b1fa61883ca2318821cc91869fd7e184ccda918426dc018364a0817f84ab317dd57af17c973c717b37e4f17a983b5179a99c617929e931775bb46176cc03617672f85175c8f59175b429b17440fed
  | 6, 6 => 0x20b9e94020b6ee2520b4a61820afcfed209cb0bb2084959f2067b445202b5a9c20236a6a20217c7c20163c82200cc0642008f1cb1ff98ded1ff2b0f31fac8af01fa3825e1fa2598f1f9ed2271f5ead561f504bf51f4e88ab1f45c32c1f296b151f2678091f1f59d11ef544b61ee70f7b1ee268c81eae06a01e96fbf51e73eddc1e69a35c1e698e9d1e4a4a941e39b1d31e2e4b7c1e2290eb1e1d5dcd1e19de321e1612271e1479841e03e9811dfe94ad1dfa72b81ddafb411d75899e1d6e92ba1d65f6631d654e201d62df6b1d356e891d220c641cfa5ea31cd402621c9206571c8d04cb1c72b4b51c5558af1c5055471c4a6bbd1c1ebab21c14871b1bf9c274
  | 6, 7 => 0x26afe48b26726775265a283e263f387526311240262a453326232324260b13b325ff3e2825ec141e25eac59d25c3c0ea25c36bae25bcddfd25b10ad1259ab2172593f8ba25765c1525528ce02550e830253f56fb24ff8b3f24e276682496453e24886a262486f9fc24778da824738013246f2f1424424874242d6362242a52fe240d27f223ebd8a423e5475823be60f423b29b4823a93de0239b6a6a239a6b0b238c74ed237f75ef237a140a236798cf23317c9722f7bd7d22a58b08228f2f512247f5e2222d88c92206ae7a21f6177621dfc22f218572d42168a39f216130822147d16321445ee92122ad5e211f71dd20f6166320de236a20d8bbcf20d8219a
  | 6, 8 => 0x2bc1682f2b9fc0482b86a9b72b8008342b5aa06b2b50ad912b34b8ce2b1883202b03a98f2b009a0b2adcb49d2ad8dea12ace7f622aa1d2d12a9c251b2a88cb1b2a8781b02a775e972a631b2d2a2bc9a82a03b05e29fd1d3a29dac62729d9949929b5571d29ae38e5299be3e3299a5f4e29846617297fb225296caa8f296c0c7b295c2474292912292923cfaf29200fed290bf37728f6a90c28f13aa628c32438289087a228877fbe286ccc63286150c2284991fb284393712821593d28160c6927d44fcf27d1379d27cd036827985bf1278be75b278723d5277748f3274fb3372742c1d2272b62d42722aa3526f7705f26dd6fc526cde7eb26c725d826b27f3d
  | 6, 9 => 0x312faaf33115860431076eaf3104534230e71dd630e6959130b8824c30ac86733091e83a30684aef3057f9a3305344f830281122302183452fe1c8412fd7f8552fcd1e122fc7d1502fc34eb82fb3794a2f7c760e2f7589442f5f80702f56fcc42f487a702f41926a2f33aba72f0834242eeb32c42ebbc3182eace6a72e92798e2e8dd1a62e4988b42e48a35e2e2398612e235d7f2e1783132dfbba6a2df275d02ddd4e492dc198ff2dacfdc82dab7cc62d9a59c62d8e9c652d7fd4752d69eb542d47c3512d40b54e2d27e3712d27778f2d2157142cf26fbe2cddccd62cd115c02caedda32caa55e02c8fa94b2c5e7eb22c208c8f2c1a40582be844802be3d00f
  | 6, 10 => 0x377e5fbd37150882370bea193700874d36b4f2a936a042a636822666367877ff36620dff362f3a7a3628eb863611fa79360383c535fc4d0735d2205c35c8231235b0c12235a3488e3588612f35852210355f4b88354620f03543886f34ba77fb34a564e13479a320346d77b2345eb3363431f42d33f0d82033ec149a33cf57c733c0695633b4a3fc339c0114339614e5338ac6f63387503433649076335415043346b504333f692733340bbb330c4d9e32caf6a532b8271a3287e3d7327e32f93267c23c3230dede321a90a53217decc3213e3a0321226be3209d3f231f8e97f31e666f131ab516331987b9331709a1f31701e243162a1d631506ee43148680d
  | 6, 11 => 0x3e82e8a33e7c9f7b3e69c5533e693c3d3e65091a3e5ea32f3e3054a93e2e15e83e27e6ef3de863773dc61c7c3dc01acc3d8ba1a33d46e3ab3d451ad83d3c05533d2b7fe63cf11b503cb835bd3cb372263c9bfd203c83cd813c7fead03c793f833c6d67543c6822373c4ecb713c3ce91a3c0bf0c73bef1af13becd5943bd9bba43ba6832f3b970ce33b8a66833b6ee8a83b352ca43afb8a5c3ae544c73ae376763ae16a873ad2a2ab3a9508a63a7b16873a2899583a16e0ff399032803983799d39429e0e3938a9553919119938ef12c738d8756138d1572938d06c2e38cd5f0a3870e611385d310b38392c1b382e6aa03812b640380e1c7737eb9a7c37a59064
  | 6, 12 => 0x43c187264373c8be436297d6434bda0543407da542da6db642c97f8742a9f34342942b3f428ddc4b42823d9a42718b2342714d9442648ab2425ef486424d0651423dc8c54239ad35423830654224698141ed8b8241cd6b8c41b4475f418cc2b0418cad614185d2e241728d1741709ec041581e364145be2341160fb941037baf40cf553a409b40864076f312406e163c4061ca02405bdded405aabca4046d16c40419b60403c0646402e659e40260a8b40233e47401d60a9401cc7b440105c0c3ff1022c3fe1f6613fa0cd4b3f90be713f7f8e8e3f46b9243f38ef293f1108413f1033ac3ede31f23ebd2ec13ebb299b3eb5f8553ea99d2d3ea571973e91ecd8
  | 6, 13 => 0x4a16bfee4a1685994a0ceaa749ef5b42499f2ed34999272d494d68ae48fd22e948fac20248c3f62548ab7c6f489e77c048994901488fc1794846332c483b2cae4836e6af47f99e9847f6d87e47f4d63b47bed44e47ad4091479103b0477e7cca476bfeb9476b751b4760dd8f4749f2f047379370472aeace471c9c8b46ffa48746f17d6246addce3469ee5674691a7ac46819058466c65aa465b16bb464ca7d1463ec4f7462c8cef4610093f45d12feb45a7b65d45a5b32a458be749457e025e45787c1b45324fcf450ff6fa4505e5b644f179d544e23c4944b5955f44b288ac4493bcc04491eced447dffd04477a705444a5d47440c655d43f1b62e43e0fe9d
  | 6, 14 => 0x4fec7e4b4fe3305c4fd744ba4fcf68cb4fc48cbb4fbb6be64f8b8e814f8379624f41ab1a4f2e6cb24f2005af4f11a3a24f0f9e0e4f0ee4084ef27f5c4eec407e4ee72e5f4eba24bc4eabe5784ea247ad4e862ad34e7605524e4ec59e4e4c7e9d4e49e7cc4e45c5634e42c9944e04d49e4de5bdd04de14b654dac4eff4d9b31d64d9ab0214d902df24d7e67054d6cfb754d6033c74d2af5474d2a54ed4d277e854d21e8894cf436c84cc325754c9d8aef4c9670704c754cd14c2da8064bf7cd804beeef894be6dcaf4bd1b0464bb80d1d4ba1966d4b55c4f44b3cd7e14b3214b74b16a4394ae400d64ae201314ad3bc1b4a8ce17e4a7cd1234a71ecea4a5a0bf8
  | 6, 15 => 0x5613ca8e55dc0020559e60bc5558ef0755529f5c554b0c42553c327c5532ae18552f0655551f149d54c5e27454c15b9d54c01e035487c4e15477316054745d8b54745ab9544a875a543ebf345423aacf5422f4fc5421ac5654123e4953dd1cca53d901b553a5a545539836975373617053681d65535c7b585358270a53504061534beb825348932b52b4817152a752b652a71241529425e35293d0db5290e1c552759048527542565273e38f5269003f5252f76b523c535c51f2b58f51eb9757517fdeed517e8178516c761451683e4a515e9492513964b55116fca850bf5f7150ad59b850a899ff50a6ca2c509bdee4508dbc34505db6795019617150100ded
  | 6, 16 => 0x5c0b26c55bfe7adb5be4460a5be2d8ec5ba69bdf5b80eae05b7acc265b73adee5b6466ef5b5131435b45d76d5b0a72195aef389d5acd7b535ab3b6635a84abc95a7a0dc65a6968825a5a479e5a4aae955a3e99335a31821f5a258a4859ffc3ef59f628a459e95e5059d3a20e59c4fdbc59c2dd8b59b21bcc59aa6a4a59aa3da55985e509597ec6d15975b816595ee676595388d5594b15615911c4d458e1be6858b5f532589eb2ff58882797587a5b075865fe95581d04cc580c63f057fed18057f2fea657e8539f57cf284357baecad57a6aebd57971f2a5740df3957344c9656f0e45356c9fcbb567bfe1c5671db6c5668271b5639d0dd5621c7e656140a84
  | 6, 17 => 0x641c452763fca63363f8ab5063f63a2d63a66642636c8b3e6325c87a62eb56e962ea5e86629ec1a2628264906278fb496264ad03624eae1c623c689d6207031461ffe4dc61fcb10a61bddfcc6182b9a861589c74612ad339612aa7df6108ba326104e8f960dabfb360cc799460af781f60772f0e602208c8600a960a5ff316725ff2cd265fce92575fc90b545f9e01625f9dd8b45f8c445b5f8b33cf5f6b5eef5f59e8475f2aac495eff9d7e5ed2ed135ecdf1045eb744945eb3723c5e5771f65e4375595dc72c405dbf5b795d92aea65d5e355c5d291f4d5cb986075cadb4285c9c77ab5c9c4d915c9a03fe5c8d88685c68b24b5c60edb15c3459905c21e087
  | 6, 18 => 0x6be2fe006bb07b3b6b9a72676b81ebda6b7f83d76b648e436b4546206b4456ee6b35d0686b24ad596b183de36b015f116af06e406acac5816ac894dc6ac28e6c6a47fef36a26d7056a021713698e1012698c54f5695b53f06945b6616922bde0690c07b7690ab93668fef4c368fcacb668f7f02e68ca36026869831a6830a41468176db0680c9e5a67f8512d67a25e0c678a15196743ce77673ad28e672e6813672c847866e6d8db66dc77b866d43e4f66c370ab668555556664b4b46633f8646630c16766165da8660c4ae365f06ba765eeccfa65ec62ba65bb01416576b59965542309653660f56516614a64bf6223649d04d66481f591645e521864220a16
  | 6, 19 => 0x7157b428714cf79e71409b39713b986d713a79a2711d48ec71162ab470fd82c770faba6e70f430c370c4b2a970c34bc8704c521a700c626f7001cb4c6ff6748a6fddfc546fb956686f8e4d436f8ab93f6f5488006f3e89ae6f3aa5b96f316f4e6f241e2e6f1cfff66eee2c966ed36d096ecfe4d96ecaa78a6eca77536ec5864d6ebfd2426eb8f2ac6ea8d27b6ea851a76e9520126e7a29146e7280316e6bf3d96e69abcc6e5188296e4c7d6c6e1bbb836de7aa6d6dddd0676dd682306dd1f68e6d9e7ba06d4769746d316fcc6d21da8e6d20479f6d1abc566d0235a36cece5d86ce1c7736c71bd3d6c6b631f6c61d39b6c5246e36c3110166c11f9406c09d795
  | 6, 20 => 0x7982019879745ddd796726687959286a7940ad927920c841791712e279164d6678db34d978c713a978a25cb2789bf8a2788b2153788734fb78156c007812906777e98c7377e95fce77a5a3637797d67777356e857729cc5476d4979576b49b0576b44357769fb757769e580a767c54bd7678536f763afdc4761ba7707590df57757b6cfd756e1ce3752b5977752607e67523b17f750eb5aa74dcbdaf74b86f2c74b1ae0b74a7262d74983047747d3e73742f5cb174283e7973f81bda73d8520e73a482977312fdbb730fb468730bdf8372ec7d2d72deff0072dac2ad7283ecce7280d97d723209ce71f1973f71e5f65771ce51fc71b913ce71a02d5d71749cd2
  | 6, 21 => 0x81d1a75481b93edb819f750381904a3c81546538814af4c281390b8b8131ed53812fa48b812a791280c73f1980824d8a80809ef1804e85667ff62dd07fd829567f92cf4c7f6db6bd7f5b1f847f4bcfaa7f23df537f0f4b627edbbcaf7ebf17aa7eb842517e8b31077e87ba457e7017227e68f8ea7e42dbef7e403e467e2e76297dea6dd37de483997dddab0d7dd476287d9b6d867d995c117d92b81d7d8a7f397d5809407d3558197ce8a3237cdb85ae7cd5e0217ca549a27c795cb87c714dec7c6ad3817c66bc117c2342d77c213fae7c1eee3a7ba5df227ba2a7c97afc5ff67a9f779c7a7d3f7f79f8ca2e79c8cafe79c65ffd79c1005579909102798ac698
  | 6, 22 => 0x8aa00e468a9c97848a47ac1e8a2d11e589c0405b89bcfa058984e4c4895f0d4088ea05ea88d7eb5f88aeeafe887a56398860ff61885243688812228687dcacc6878618b5874e74278736052f870b1c2686e3cfdd86e2304486dc29fb86cffec886cdc70986ba99bc868264be867cffad865dbaf3863a8e2885faae8b85e6e39a85d1327e85b7a3f385adcfe485a4e789858771f5856e05a98551c4c184f0475d84b739f1847caaeb846dd411846bb9358446d9db843f5c59842ce72283b6d88b83a47f7783a064f0839d613f839b87d783779a37831e6b138313306f82e19f2b8282b59e824bd3d982463b7e8237cbda82292da882035fcd81eca69a81e66ee9
  | 6, 23 => 0x93f12c6893d2db6d93b9fda5939bd65392f3473692e0dbe392aea1649279056f926e29809245218d91f631f291e9a42d91e03e0b91cc813291ad4222917d4f00914ae3779140c4bb91229a6b911fa86790d7c81790ce857290badabd9092c8aa90720810900d267e900572fd8fce443a8fb8f5fd8fafb0f18f8671008f7a41248f405a388f08ce9e8ede53fb8ec996f68ec2e7f98ea451be8e83e6c48e6a18258e363ea18e2a55f58e0cac7c8de684938dca5a838dbba0cc8d7445dc8d44b0e88d15d73f8d1136b18cf286508c660fa48beff9c88bcde7618b8e796e8b5d165a8b5693828b4346238b4157cc8af021cc8aeb0f928ac41f648aba11028aa9edff
  | 6, 24 => 0x9b27264c9ae4bdef9ad7c5389a9e676a9a1c5ea09a09203899e0c6f999cc142e99c2849f99a9728f9993a3069991cf059986755b99762776995dfb0b98a81989989a22939898bb9c988e55bb986ae5c89869038d984a3f23983d63059814a5d797af936197a836e897a6489197a356ad9756350b9736b35c9725d3729704ff0b96f8379196f3814a96ac9ce396640f6f965eefd0965c895d9653e39c9643d35d963ea651961304bf960be687960674b695ff567e95d08ab095a7e99b9576f9c79573ea7f957366ea95369ce295309ff49513dbc3950a1a2b94df46fe94d20c9594c3c83d94c22da594ba3edd9457605e94301e8a9421c2849416d14b9406036d
  | 6, 25 => 0xa20c1e90a1f3f114a1e074e5a1bcc6daa19fe14fa199c638a1978277a1877b22a181ff85a17d0541a1746f00a1610246a0c84416a0c693c4a07ce08ba07850bfa064335ca04d543ca042c007a0305a3da020938ba01ea2cea00609a7a003f7859fe419569facb92c9f544d299f439d2e9f306bd39f27a0469f1266429f02cc859effbf619efb6dcb9ee9e5df9e8f60b39e4516979e1afd6a9e0e02629dd56e989db29eda9dae0ccd9d914bd69d662fc39d4f90439d48720b9d144da89caf394b9ca81b139c85dbfe9c853a7d9c619ad19c4649549c2cf6569c1a503c9c0c94669bee68a79be321799bdd23589bb5a22c9b6d5e1b9b5f09759b3d2f209b3a4c2e
  | 6, 26 => 0xa8b49df1a8abe7b5a8a3eb7aa871852ba86a90bca821683ea81111f2a80d0bf5a80a4676a7fc7227a7dc21e1a7bf9d19a7aef7aca75e1207a7487010a73d9c15a6eaf0aba6b8550da6758ee8a66ce533a660c5f5a645b7bea642bc63a61fd907a618bacfa5f92247a5e1bcffa5c57e73a5bb6ad7a5ba9642a59cb7e0a51c1025a4d8e296a4d5ba61a4aeffd2a48ae53da475b209a45c3cb8a451ee13a44ac6d2a449e57ca3fc6d38a3f9e9f9a3d87644a3b88090a38e3900a3794402a36cb79aa361e593a35d2856a34aa9caa30d14d0a2ee85f0a2ee7c7ea2eb78cca2e2dd2ca2dbbef4a2c31652a2c1aa67a258b09ca248370fa234b8fba230d002a22b26f3
  | 6, 27 => 0xb2da7fadb2d94a01b2bdab8db2aaacd8b2a7ad28b266a5a0b25a3f40b2380212b1f91fceb1ea6d74b1d3f6c4b14a6465b0edc38db0cee443b0afb797afdae064afaf9a8fafa21555af7fa041af4defb2af46d17aaeff26a4aee555ecaee4bca3aed7f391ae4e07cbae4a2839ae04d214adce9b61adc6ff21adbeaab6adb4be8eada2856ead91e280ad817375ad460ca3ad23ddb9ad07c65fad02de6dacf1a0b7acac2601aca218c9ac8b1308ac7f0828ac11a9f1ac0d21a9abac98bdab9e8c1fab64b026ab505b39ab30df4fab295580ab149ca0aac16eecaaaa075caa77da9faa5e2af4aa312473aa2524c2a9a62915a96349c6a9042a8da8ea2b42a8c68b96
  | 6, 28 => 0xbbfb2872bbc2504bbbb54368bb9d35f8bb941f65bb584253bb537f23bb4b1f3ebacd88efbac4fe27baba2538bab23babbaa991b7ba9a29b4ba7fb4fcb9fd4798b9fc7af9b9ed828db9d1d28cb9c72d96b9b762adb97e4bd9b9459a07b91362d5b909b6ccb8c0c44ab8b58ef4b89b6096b872126eb821fee8b7ff6527b7e3b1d0b7d2c52fb79ed66bb78e4645b77e20d6b73e32bfb722ba12b6ff754db6936693b66eef51b641c954b601c922b5e2b24cb5bfb02fb5740b71b51fd942b5198eb6b4d50adfb4d46880b4ac1d25b4a60f9bb4994de8b41c3992b414dba5b413abbcb39f3fc3b38e71acb36364bab3627195b34c3481b3286e04b326add2b2e94233
  | 6, 29 => 0xc74aa911c747390fc5c4b5a1c5a1ade1c59a7805c535aa5bc52912a4c500515bc4b2da1fc46cb9e6c425c4eac3d973e9c3d78ac2c3bfa800c390a5dcc377e816c369541cc35b7fa4c35ab39ec3446694c31c3bb6c2f8275cc2b5895bc295e5f1c266b9e7c247a311c241bfa6c230db32c228a57ec2221201c216a661c1f78f8bc1d8fc36c1939c60c18f5b1cc13cd270c12a9af5c0fe3eadc0e55923c0ae2b27c09c49b1c099d355c02888fbbfbc276abf9146cdbf70aabcbf619863bf594e86bf140e67be8c7665be68e953be60500dbe511153be41a97cbdffb462bdf7f2a7bde91b46bdd9bb1bbd6a0544bd5692e3bd3ed190bd067e9ebcbd24dfbc871a01
  | 6, 30 => 0xd7c881dad7a025a9d7762413d70c2420d6945dd6d67a59cad63e8750d628d4e1d5ce94fdd5c6b59fd570ea05d55a1c9bd529f395d4e60dbbd4d32908d4bd6416d46e555bd46d5090d447d550d41030bed364b57dd2b74834d2a41d94d2637213d262d034d21be115d2155e57d1e2db92d1d7ce1cd1a8a8a1d19def18d1820a8fd1568bb2d13e3a2ad13b1615d0a7c5f4d0a0b7d4d09e8015d08d2951d087dc06d04fce54cfc07069cfb51bcccef8d836cedb5c68ce63046bce101565ce0c9ea3cdbc7570cce072b9cc61d99acc359385cbd104a9cacdda18ca495cd3c992a1f4c93d0fc5c9237677c8970d5ac86bada5c8587351c80fc1b6c7a9629cc751c749
  | 6, 31 => 0xe96519d9e949c281e9497d30e93488fce90e9a62e81f06f1e8047520e7e11d11e76204e2e6ee1eb5e6e3bcc5e6c12f2ee68665cde67d1befe633742ee600bc53e5c8b7bbe58d7fdbe54f56cce50d72ffe3ae0943e37610c6e2e52d6be265fde6e230aa29e0d24155e0b2ec66e072f2f5e06bbbeae05cac75e04839b4dfe3bdcbdfdc9f93dfca6810df8a575bdf532898df396ff5df0d9530def97400debd81aadea20e8ade85f4cade4e7b54de47cc57dd7efa2bdd0370dadcdf449ddc9cb945dbc33faedbb43b45db201448db05534edad5f514dacceb07daa0beffda9a3b5fda7b8e16da3c9eedd9cc907cd93e3fdad8ddec04d8b64d25d857b354d82ca4b6
  | 6, 32 => 0xf9093864f8c2c473f85cc631f7fee189f7b2af12f797b82df795f650f787652af7629b8cf625d1a0f5b9845af5ac9330f41d386cf3e692bdf3c6f5a7f3c23b40f38419e9f37d2702f376e221f341fdf7f31d14b8f315f680f2fbc7e1f1e7ad99f1c0d9c5f18f76b1f101e99ff0cd3472f0196d7defd5bdb5ef95ed17ef8b4f4eef8b030cef48588deeecf484eea19797ee9cbd6bee94b54eee84a3bfedf0d384ed80d47eed71f4a1ed163034ecf45b25ecc9e3f9ecb6eccceca7ddb7ec677740ec5d16f3ec48ae90ec466683ec419058ec30f580ebea044aebcf79aeebc74b35eb4dbe4deb22a7b4eac8430aeac6b903eaa8fbe3ea38ccf3e9cfc196e9c45d8e
  | 6, 33 => 0xffdbd2e6feb7789ffe8548b8fe3d9e82fdd5b704fd5833c9fd531c85fd2769ccfce4b51ffc966fc6fc8e6499fc31b6d5fc02eb07fbffaeedfba605b2fb920607fb501b7ffb1d529afb07fd20fac303b4faae39defa691b8bfa657a83fa5422dbfa4c8975fa30db0afa29bcd2f9b5e1d6f9b51deaf99352aff986d1e0
  | 7, 0 => 0x278fe44025cd0870258b6a902578cf3025574f002515b67024fd5bc02331f120232bf99022beda2022ad7e00228e53e0204f0430200d1f901f3295701e8aa0901c1706f01bc2ca901b4661001a652eb0191295e018816fe0177624f0172f9ca016e6ba1016840200149f7c90143ed34012f0de30124533601126cc3010d96c1010b78840108d5e80106c49200ef041900ea1dad00dcd38400daf8f000d43fb000b8c26200b358a700a0437f009ef093009712380094dbbb0093fbeb0088ae1700850ab70084bf5e00822931007a367e00776e2800725b41006875860044c835003ce204002a808900248e7800245a5500206c0f001d70400018d2f7000d6174
  | 7, 1 => 0x597195b05772ae1057639c4056def2105623e9d055de4cd055b48e20543bdaa05327c8f0526dc560514cb0b0502d7b104eb217604b132b004a67cef04a2887a049e4e56048a7b490488d7a5047078c9046ca8bc045a5086044a4baa0434f893041f8522041289280409592703fa382403ccc69703c78c5103c4090403bd77c403ade24503a44c360399087503927c77039086ce038c83d90374f1f00370cbd303639f470359d121034d381e034d0a2a033982730314819a0310e3ae030fb9cb030734d703046bcb02fedb6702fe2d0a02fd249802eeac4f02dd936d02d9bb1d02d36fba02d3543102d27b6e02a7b4b802a02b56028d7fe7028b734b0288ff8a
  | 7, 2 => 0x90de6e0090416a508fa529f08f32b0408ef869608eca40e08dff9df08dc7c7b08dbf6620889a5ba087de2aa087439520867443208656dfb085d894308447251083fd6c20821ca5f0820b1fe081b6270080af09807fe429307facc8d07e87a5607e666ab07e57c6a07d06d6e07ba58170797d73a079005a10784498507705a14076883d9075dac3f074643240745ba6307347ee8072c5978072aba94071f31bb0718acba07050d9e0701a63907003b0506fb733606ee8bc406ea94d206d00a9206ba441006b192b306a3543f068d68cb0687fde90683e98106724531065255c906520e3a062aae28061ada350617a70d05f7bab905bebe8205aee7cf05a7e614
  | 7, 3 => 0xc4940b50c3f38f10c319ff90c2b01560c0824ce0bfaf1b70bf467c20be8a4850bdde84f0bdcf0660bd9664c0bcdf94e0bcdd53e0bbdfb110bb680e10b81b0990b6329f90b53ab7e0b4a7dae0b3d70130b3bb0310b2eb7570b25a32f0b21762a0b0f5a520b0a253e0b03a6c90b00fc670ae4ad860ad929ee0ad549c40acd14a00ac06ab50abf59ea0aba11b80ab3bd350aa5dd510aa1e9450a74ce770a691b280a56a2150a562c3b0a4538450a3f7bc20a3c32b10a24baf10a0b8f2909fd6f6c09f7e23309f7461509d5c56009a27106099f710209917bed098fad67098ce0760982d2c60972a073097266eb09646f30096370c1094e7ab8093275ae092c9001
  | 7, 4 => 0xf33c4860f2be6ba0f03898e0ef6fc580ef428ca0ee5fdec0eceed930ec8dbcb0ec4e3590ec1c14c0ec17ddb0eba8bab0eb8ce0b0eac24200e8677ed0e78c1b70e78252a0e77fb720e6dfbad0e3bae7c0e3768370e1a86fa0dfc52200df79dcd0de45f270dc6be800dbd7f980db71a910dac3e9a0d9e9ef70d8ad15c0d84d5430d6e044c0d6dd9e10d6db9180d6d11850d68eb230d5746d30d4c91dd0d39a4c90d33586a0d30a5cd0d2e16be0d1c783f0d1c5c270d12e8400d0c30880d0573f30cf8ecb00ce2d0360ce130140ccbb34a0cc835e60cc1dd220cc1d7870caecf090caa21390ca8d92a0c985a870c93e9710c8642670c5f195c0c5dafb40c55c005
  | 7, 5 => 0x126733081259b51812585942124ff088123e7ecc122c844c1226b64e121a8be9120445b511feec2211f6e29e11f2e57a11ed907311bcc35311a93903118fe2aa118d35b911855ffa117c5d7a117c2bc91172e977113f3cb111339f1f1123093f11200f61110d9edb11092e0110f7e9f310ea2a0610e6535d10aaacb910a3a20710a0a6c8109fea87109b27f8109192411089fdd710823634105a2ecf1054d13c101e3666101d4a8810124d650ffdf93a0ff577930ff3de390fe29e060fcb1d740fade5b40fa5640d0f898b9a0f87f9b40f8622690f7c57f30f79c0830f79a0070f78da370f6b31110f66c8d40f5d88ad0f539d140f4c45d40f468fbf0f3a0f23
  | 7, 6 => 0x14d92a1714bfc8c214b2edb7149e97ae1497675914891691147d4bac147a9d641473cb8614633358145c39d21454b401144ddaf7144be1ce1448fd8f14468c931440bb2c143703d2142cec5d14226e95141178ca13f7318b13e6f09113e67ef513dee89613cd749e13c9736a13c342b413c29d0413ab33e913ab250a13a4e2e013a3e081138fab59137d61181379219c1369e6bc1365597213652bca136063fb135b2063134f8597134e7e531349eea413477c841338ba14132913f0131945841310507513084504130453ed12ff721112f0686812e92e8112ccdc6612c171b512b7468e12a7204012a6cce1129b8283128f9eed1280c9e3127c97d2126ed9b2
  | 7, 7 => 0x17b32b0717a260d8179a6d1217780738176ea95a176956ea1765ed2c17642665176286c9176185ea175fab9a173efb461738daf81735a80f17320565172edb51171943641715d9a617144e0b1709ec1b1709d74016e1f1df16cbca6916ac6c9516a6edd916a5bc5f168aa1d4168a3f6f1678f51d166fc20f166e481d1663e955165a931d1652c7941642d249163e11fc1639d67e1626eba91619ef85160808511605f70a15f7766315ebbf3715e8709215caff8e15ca007815bff2ba15bca5e11593336a158dbb7b158277e4157a8c30156e74fb155c55f615581bc915559eba153a23ae152c7ca4150ec2aa1503d79b150343e514fac20614f41e6a14f0c1c9
  | 7, 8 => 0x1a8610321a84e4be1a816d6b1a7cc1371a787f001a5efc491a5e7d251a431aa41a2a75d41a258fe91a10f99619f498b919e4591519d4b6d819c7572a19c59f1b19ac0b2819a3a8ac19a1f80d19873df71985d4d8196fac86196c09741967e70b1964eb3c195533b9193f62e0193f2056193e208f19386a3f1930a40f1926c5ef191a9ddd191742be18f60d5318eefd5018ee05ef18e75b3c18e64e5b18df6fc118d6af4e18b85c4c18b424a318ad37c618ad066b18a41b9a18a206c7189b917f188ce574187f0fd81872a25c186c218d18586aa41849b63b18415b6a1838832f182a597f1828911a1822ebd6181d6847181423ad17d2d85017cec8da17ba68d8
  | 7, 9 => 0x1ea4330f1e8af98e1e89ae6f1e76d5dc1e73eddc1e5f9f1a1e55d3ed1e423eee1e3a53541e32f5671e314b761e2290eb1e13743e1dea50bf1de19bf01de052241db90d3c1dae04a11dac8b6e1da1f48c1d9a3d391d9823f71d6554501d5cdab81d30243e1d1d38911d0dc38c1d0b20141cd715da1cd5774a1cce0d0d1cbc6cec1cb81eae1c931dd51c90ab901c773e2a1c6edde61c67bfae1c47ce271c444fe31c2bb17b1c272aa41c1f10511c08ee991bf358491be34a5d1be02e6f1bd9ebd31bbf72901b38af7f1b29d41e1b1dbed01b0127a91af548961af28e671ae977d61ad9c0981ad72cb01acdab4a1acc5c881ab702c01ab339851ab136121a9df504
  | 7, 10 => 0x229ca67f228e9cec22769875226fe4b0222e0da8222df8592219c8812201cb9221fd9dba21fc318c21cc0ddf21c9374221c4481221b5a60721b2aabf21a645ec21a4c6a7219c0462219a7eaa218900742173b36f2164eef3215c8f722140ef16212f27ed212aee5a21239fe921227c6b20f34e9520de5b0f20d6d57620cb153b20b1875520834159207ed7402067abda205a50c1202c3b4f20172c041fe355a81fd81ff31fd5be0c1fc56f6c1fbf93d71f92d1c81f7a36b11f6840531f4ee5121f4d10341f32d7c91f1323da1f0c16781f098e7f1f05ef361f02433d1efe0bc01ef27ad01eebbccc1ee61cc01ed1c3911ecf60e01ec2e2e41ebea5dd1eb18d20
  | 7, 11 => 0x25d6a7eb25add76b25a15f722586011c2582aca32580b7822553ee15254e19a6253d2c4125338ace2517ff28251458342503da8f24f1d63924ee54d624d33af124cc1cb924c1518e24abcc2124a3b81a24a1c2b32492cc2d2486df6d246efac42459756a2456c93624536db0244ab9702447a768244295ee243134fd242d9e45241a274d2406c30a2400c3922400757423e6692b23e5475823c2653923bbeb8023b59c5f23a16e8e239e3c21239a5deb238af79523886223237ca80a2361e4f023473939233f5d2f2336da2a23317c97232d043f23140d5e2309bf8222ff0a5d22ef929922e00f9a22dada7422ba349222a302c122a0c04e229f7f13229ca812
  | 7, 12 => 0x2972b4512965411d2959eecc293228292922a0cb291e87602913744c28f6fa2c28e4761628dc24e828cee89328cc992328c7f6aa28ba2c7d28b37d2828acbeec28a41d8f2890a240287e0699285fc33e285fa44c285ab5bc2858b33528483b2228451f34281f25ba28160c69280d43a1280c78092807398727fc3a7b27f6f8da27f314dc27cd036827a8a4f327a0ef7f279af1f52792c85a278e151b278723d5275db33027538f1e27502b27274fb3372732f2a4271d1cbc26eb00f726da4a5a269ba0e4269aed712699c1fd2682138a2673da602665f7b5265414dc26539a372639988f2631767826270c9c2619c7132619423425fa8b7625dfb3b025d7d5ff
  | 7, 13 => 0x2c981e982c96fa2e2c8390072c73f4b02c7270a62c5e431c2c5c23702c24b8572c166f692c0941f22c0891012bf70fec2bca461b2bc165582bbeda2c2bb6a8c32b9828952b7c1d292b764ad52b6f77fa2b6c6a2e2b4c1d462b48ca822b3a23ed2b3451a52b2d79052b2d2b132b28f22e2b1d283f2b1cdf972b1a47b02b0914682b01c59c2affab922afb56f02aee9f342ae763372ae43e1f2ab6dc9b2aa36d592aa09c792a9e8bae2a9a1d762a98e5d42a900ce12a7d035e2a68d3392a678a5d2a64d6682a5322b22a3744eb2a245ed12a2326162a1d55952a1a794b2a0bb78c2a0a02e529fd14bc29f52f6329ecd1b829ad013629a238dd2986f531297fb225
  | 7, 14 => 0x2fcd65642fa6255b2f8124892f6eea742f694d882f56cd932f4e33a32f4ce4e72f47156b2f4659d62f3483ed2f2ffd162f2fea982f2072392f18ef432f13e79c2efb7d452eeb32c42eea91c92ec2a01a2eb60a952e92e91e2e8ee8222e7c25962e63cdd82e4bf9e02e4aa0942e42d5982e09b76c2df6655e2df267c12df1ca722dd5a4392dc787fe2db9a3e62db807f52daaae542da10ad02da0e3fc2d7e631f2d7b937c2d6b837e2d5c71e82d5a60a52d5863fa2d40bd452d3e74e32d2d08862d2c46482d297a042d287fe82d1697c92d1506012d0d46bd2cedc8f82cea84e12ce8321e2cd0bd6b2cc277712cb759942caedda32ca50fbe2c9f13472c9e6379
  | 7, 15 => 0x32f4fb6c32f3ed8f32c95c1b32c9337332adf21a32abeee732a89e8a3294008732922306327e32f93277213e324e211f3237b34b32345cc93231bc213229bb8f32258692321a5523320dc10c320bda1a320b9c59320552f431e80a8131e302aa31d45e1c31d1fb8131ce21a631c6210531babfa631b8c46931b5992331b372bd319e8ec5319d7372318c9d6731701e24316a1c8a315d932631461a10312e56823115336f310d107f310744a430f7f1eb30e846db30e71dd630d4175b30d3eb8930c69de230ae729830ae44dc30ad682830a8fd4b30937877308accb23083d803307898bc304b7899304ad190304a381d30477569300471bd2fdc50ef2fd7f855
  | 7, 16 => 0x365d9158363c0b1636149b03360dd1a135ff9d0b35fef91635ea576235e4a2ea35e115c535ca31e235b6c06835a67d4735918f133590f999358ef97e3544149235436eb035209b0834ffda5534f00cad34d76d8934d24efc34cf09bc34aa014e34a896ad349f5e16349b3bad34983fde348faff6348aa16a34871feb347f68b43479a3203468bd4e3462b20a343732043432f04a3422d848341aa604341697a53413ca8d3405e04433f7b91f33ed367a33cd81ac33b91ecf33b5ccbe33a7a59933988fc13397e36933798ac1336bb967336545d23352e38e3347cfe333398560333563a633340bbb3332c8ac3331f68333152e87330f62c03302c7a932f5620a
  | 7, 17 => 0x3a025b6239f1096239ec4b8d39cc732239c76a3239b3dc7d39a86ace398d3f37397b888e39723782396f319039513101394f75a6392223fc391fa1c6391f1e0a39109e31390f9fd5390e199739054ae738f95dcc38f82eeb38f576c638d7616b38cfba6638bfb30d38b7b45a38a7fd9a388d58c638874de5387b1cbf38677129385c00b138539174384c3fa2384a6ca138367c6d37cb860237c7ccd33799c9ca379269ca3781e8ee3781ce50377e22cb377aa12b377828a7377350a2376449123763eca23760fa853755a4c43742564437341bcb372f94f437157c6e370bea1936fade9836f42ac036b6b010369e22233695c0743689e37e3668c21936625d11
  | 7, 18 => 0x3e0a7d053dfaaf923df6c3483de785bc3db0e0ed3da088303d9591df3d7bebeb3d7a24343d5af74f3d4cc5133d442c253d2a10ae3d2023213d0993d03cffdbdd3ce8c8c83ce343e93cdacc003ccac8783cafae933ca8905b3c93b7053c7912313c532a943c47e6d73c34a86f3c241b0a3c2235d83c0343003be25dd13bb221353ba1d49e3b9974b23b8ab4653b87870d3b76d4963b6da3573b6903c93b6227fa3b5a2f653b56119b3b5023893b1af2463b10e4dc3b0010033afb8a5c3af64bbc3ae37f5e3adfe42b3ad2a2ab3acafc613ac161b83aa8fc363aa8c61c3a84a2c23a74ed063a7269563a666f843a547b843a5366c43a494ac33a2d59283a288cc9
  | 7, 19 => 0x41cbf2d741a8bbb74195586c416f5eaf41611339416052ce4150c317414f302f411c7d5c410970e940ea3f9040d08fa340bff72d40b17909409d8ea54091f8584085613f405bdded405920bf4052273f404f188c40420f274034da11402f96c64025b4343feadf753fe6b3ad3fe04d1b3fdeb2863fc903e23fc490b63fac9d623f979fd73f8096a63f7ed24b3f7bcc053f7a1f4c3f78f0903f6f3bfc3f6f1d923f5aa2133f40c27a3ee54c7f3ed0fbd93ecdbc803ecd23f23ebd7bc93e9594a23e8eac543e80c2113e7b706e3e72b1d13e6877383e66cff23e60a6713e5c52233e56c63a3e4c1b003e49595e3e3e98ce3e27e6ef3e22cbef3e229e4b3e11161f
  | 7, 20 => 0x44e497a544d36cf944bf33f644bcdad944bcd97944b0895944acea7a4491eced44838096446eb31544611d73445649464450cd1e444446cf4428c98144189b094411c3f6440ef7b243f46fa543d8584b43cdafcc43b4cf5443b2b6f3439d0f55439c62ca43979d0e43907ed6438d6fbc4375dac4435fcfa5435cf6d6433cf0e0433978234329086e4324022e43232af7431d53f8431a064b431065df430edd65430e72b4430c098543020b6042cbae0242c9f2c542b5ce4342b270d042ae1ced42a96d2342a43d2a429e351d42955698428ab5b942648ab2425f2ac44258db1942510c954244b30542426e394240db33423aa90b42196e9541f7d54641e668fd
  | 7, 21 => 0x47f4d63b47f466c247efa31d47ec77d247e2bd7147d816e747ccb80847bfdbed47b0086447ad4091478b528c478ae7ae478290474770e49f474921c14744d4f04737bddc473793704730205047256a23471883e646fb998146fb81d546f4c16a46d9ddcb46b96c4946b8578946b7a8a046b0780b469ff9944694e5894691b69f4689ca45466d2bb7466958c34668440346572a77464fb2c54645cc1f46101b4f4608bb7946068db146026c8b4601e2da45fd870645f22ffc45eee5d845e9056345e7fa2545b7ac4245b621c645ac3123459adeff457e114b457a9644456c3353456518164564f9a44563be094531778e452ac1f5451aba2544ff9d1044ed4df2
  | 7, 22 => 0x4a9daf7c4a9691444a8d71754a7583b04a73a9434a6d6b524a6d2f4d4a5887cd4a4aef8a4a4796fc4a4588904a3ef3444a2fd6ff4a2199d24a121bf349fc9cc249f7e8f749e7015949d7e21649a440f749a2b36849a277654994a441496eee08494e9c9b494c87bf494b1132493a3d1d49281c44492308b44911628248fbb06548f8bd5948f49af048f19f2148e9178448e5964248d3471448d1ef0c48d0511048d02b6748b81b5948b62dcc48b36a3148ae5d4748acd79c48a89444489f55074893f3d1489020f2488f5a084887269d48716d11486da4f448637e30484f5e0148491b2c4846332c483713174833b625481f917a48161c62480e55754803c7b6
  | 7, 23 => 0x4dea196e4de0d0164dd2686b4dc6e3b04dbd98f64db5b3dc4daa2d064d94c2104d8e30d04d84e0984d7c339b4d7b248f4d5d3ce54d5aa7734d5019044d4b567b4d483bba4d283e6f4d2465d54cdff1574cd0dbe74cc656484cc485d94ca5291d4c6024044c5134f54c50f49f4c4d00a44c4c839a4c4ba4724c4113744c31ed644c0c9b2e4bfb90ec4bd456be4bd42cc14bd18b054bc78bcd4bb9cae44bb9adf94ba0bf8a4b90a9444b8838d24b84193b4b821c734b7f2e474b770bf74b699a734b5ac0d24b57b8244b49b1164b16a4394b043d514ae061334ade19264acd67fd4ac597364ac3c76d4abda1e74ab8c9614aa97ffc4aa76ad44aa5a7154aa3620b
  | 7, 24 => 0x525a5ec65244edb15242af555228d43f522874aa521c9d07521c46cc51f9951651efcdd751d5d2d951cc898151b63576519c60c6515046e85142b6d25132a92b512b70bd512280e45120afd2511243c050feeb2550ef325250ef0f5450bd04275089445a50884891508229db5073eea7506c71885064514450383d055018e0494ff08eca4feb93b34fe7d8cc4fc1e79b4f9c3d534f8f778e4f88a04d4f71d4154f6d19024f6c65904f23baa44f1abf084f0085e74ed94bcb4ed6747a4ec41b894e9346a74e9261ab4e7430594e7408034e7341864e6ebaaf4e688a8e4e543e4a4e48c8144e45c5634e42658c4e30e39c4e2a18d74e074be44e05b19f4dec48ce
  | 7, 25 => 0x5603c3b355fe2beb55f7298f55f671ba55f00b5755d73a2755d5082055cdcf19559c8b6b557be241556b96065558ef07554c07d255479023553f26c15536dfd15533e305552f5c2e552a852754fa738154ee18d554e98f7d54d5156554d295b954c3da1e54b680ae54ae0bf154abe5525499af6954955e6a548282335460f159545df86b545781c55421ac56541207fa53dc483553d736e353c9954d53bc301e53b8936c53a6075f53a5a5455386e616538193295369d4e453520f635336fd245332fbee531decd3531c99655318b0d853156b2c530eec8352fb721752fb577952f6a76452de38c752cd34c852b91d0052a693de527390ad527261b352642fe9
  | 7, 26 => 0x5964412c5962a6fc595e8b15595078ba594ff2ea5936d2dd592b8f3c591abfc059125ffa5910135258e9538e58e62cec58e1839158c1030958b6b6f858ac4b1f5893a7fe5892feb05888279758632a03586081b1586016f65850ef325812d4b657f91db057ec495157e94cf757dbfcbc57d6275057c4bb2057bb0b3057b1a9c8579c1b51578be9365783ff5757818ed6577c768357558e4f57492d8b573dc8ce573b1c2b57344c96572c27215714e9ff570852d05707ae9956ed683756d68ed856b1d73f56afe04f5694bcc1569290b256805794567f8a46567c9b30567afa515674a436566f79305654523756418894562fad02562e68c05628f99d56124374
  | 7, 27 => 0x5c84ae085c7382965c70f4f95c67b0175c6614725c5097a85c4863c55c46bbe55c1d3ee55c11e9565bf8525d5bf468535bd0e3475bbf867e5bb688295baf00195ba454cd5b9d7d8c5b9583c35b874ab45b6466ef5b42df6f5b3c499f5b0341435afd07de5ad8324b5ac5736f5ac254715abdf96e5aa1dc3a5a9af4d95a8f37445a894a835a881ec55a85e0c55a624b4d5a5da5535a57b2e65a51f8fe5a50ebe55a496dec5a40727c5a258a485a012c3959ffc3ef59fbf21b59f9b2d559f8d3e059f76ac859f43e4259f3219559ef7d1e59db867359d4683b59c4602059b9bbd559b6410c59aa6a4a59aa3da559a30e0f599e9dcb5982d0c8598253ca596c570c
  | 7, 28 => 0x604ee815604138fa60281a45600f18ae5ff125745fe795ff5fdc60855fce92575fbc9cb25fadf6175f9bb89a5f9731c35f8ef0f35f8e25c95f87e7855f85afc65f84f7045f7dd6485f7da2e65f6722f35f39aaf85f3190d85f2462815f1a17d95f0adc7f5ef7d2fc5ed305905ecf6f955ec01ea55ebf4f8b5ebb28f25ea9b2d95ea1a85f5e8cebad5e7ef6055e6f3c055e5246255e50e6fc5e4e04b85e3fcaa65e3db2695e07bcde5e04f3625dece5a45deab0185de8e5db5dce580b5dc987855d92aea65d7c5d7e5d56f4865d4e12c75d47866a5d445fd65d313a1d5d1aa7b05d189f145d1620d95cf745165cd5855a5cd50cf95cc38d835ca72c335c8a6c6a
  | 7, 29 => 0x6574da286572ff8b6569b7c565636d606545ffd365248e64651ba7bd64eae35964e3c09c64d0687164cb94376493a7086489281d64559dca6413d3b063ed221163dd075963c30f4863ba7f1463ba23476399af826390b82e636a6b8e6354804163320dee63101bec62f01fb562eb56e962ea3dd062d6042062cc226d62bffabe62bebefb62a0ee9c62935985628b69fa6287ccdc627b4b20624c9de762432b6162303cb261f6490261c635b561beaae961ad61ea61ab4b3d6198d3ca617a25746148c044613f62666135ed8761333fd5611de51c610a44586106611b60cf035f60ca0b4360a8604c609360d06079bf6860706773605c4e3360546bb66050a65c
  | 7, 30 => 0x69cb68cc69bf3c5169bee43069b4f08e69b12081697f9875697a22cd695ed8ab693ed3e96939fdbe6935c9d0692f84ef692850b66918c7606901ef8968fbbdfd68dd9d3268c6c43268b3745868acd99b68997c316892436868912ccb6873e1ae685e3b7b684d2b106843d321682fd093681e138b6812feb86811c9d2680c6f3b6809b71d6802048267f45a5f67e0455967d17ef567b2cb1d678a59bf6770b51a6717602866ec205566c73c1266a48b2d669ea755669424ac669310b76689c51266883d55667ec5e8667d6d6d667a999a6677288c667246e6663f99376629ad3e6621781a660f863265d51a0a65d407e265d16b5a65c93723658e6083657706b0
  | 7, 31 => 0x6d98309a6d91f2d16d6b51e06d6536826d316fcc6d2517e96d1d08556d11f74e6d032a9a6d0235a36cf0f4b06cde65136cd9c3746cbdec2a6c8c83596c85067f6c7aec966c785d1b6c6f32596c67e95b6c615b416c3d26fa6c2a1b106c00a95f6bfe61526bfd1bc56bee20406be1f86c6bd179f16bb095d96b8936416b6b37b66b66b0df6b6535fe6b467a036b4110126b04926d6af29c036af1b7166af0773c6ae3e6ca6ad5cf626ad42cca6acfc5c76acc0aee6acb9f0e6ac831236abefd6f6abe90186abb37fc6ab2f57d6ab0a1126a766a736a42b6226a3497026a31b53d6a2b09cd6a0d31856a0af4906a09c91c69ff26ee69ff1d3b69e3841569e1c16b
  | 7, 32 => 0x713322df7129ab0570dd42ec70cb729070ba8e8f70ab036670a1c3947087f9587080db20706a7b097067c1dc7058a1c77050db6c702a428a701cc981701307247001cb4c6ffbde7c6ff22bad6fe073e56fd1d1596fcaeaf96fb8ea4e6faf419a6faee6616fae8cc16f7f0daa6f750cb16f711b5a6f5047ae6f4c773b6f49f38b6f256cf66f24f92b6f23afc06f1066c46f0953146eed187c6edc27ab6ed789996ecaed7c6ec3cf446ebca62c6ebb97206eb472ad6e90285f6e5e685c6e59ce936e545d4d6e54453e6e42f7886e35e4206e2c289e6e1a10b56e17dcc16e1290706e0e92cd6deae0596dcd7ad66db722376dadb1096daa9d9b6daa5cde6da4532b
  | 7, 33 => 0x753a464f75319e587522aae6751ba84475185e4375079101750072c974ff125774f28c8b74c0cfb874b81c4374a89817747bfd78747445fd74742665746d8ae9746ad682746a3c037466f54774361583742546d87416e1c1740cee6b73fa654f73f81bda73cd5bc173c797e473bd8ac473b01b407386fdf07351323f7347b91a7340c9e5732ef0cf73186c61730b142472f0b65f72b9686c72b660f572b40ba172a57a9c7298f1bc7280d97d726b909c72628c13722d520e722747fb722611b47203962c71fee1f771ce51fc71b2f20671b2dcb771a96798719b42717192213d71906ac6718a350b717b2cc8717a27af7175925c716fd06a716d14a1714c4bdb
  | 7, 34 => 0x79f8e0e979e394b879cbff7679bf7ada79b7e26f79a4cd807967266879368fd2791712e2790417ae78e9001678d4bbd878d4231e78cd75ec78a25cb2789cbeaf787e3cb87877284578517d817850f143784c39b1783d21827825559077f14b4f77d466a977d155bf77d0287b77ca71f777c71e6a77c5ad5377a708df77a167df77a0e99d778014f577719d0877636cd87760b80c773102027717acb876dff14976dde86976cc204876c67c1876a1a2cf76a17677769ea5847673d9c776679ec07644adbc763efc98762d1aea7610ee2d760bbd9175fb9ec275e4624c75d1afc275c28e5375bf3151759eab71759190217581ee76757950297560563d75587f25
  | 7, 35 => 0x7e7c16927e7017227e68f8ea7e63285f7e56e81d7e4700787e343e857e18a7857e18736b7e04413e7de483997ddef3587dda426a7dd4c12f7dcd40a07dacb9c07d9c3f537d7680037d48e7d07d457eb07d3652297d26eb137d1a24a57d0ff42b7cf781a57ce874927ccf6bce7cbfe0a57cbc9fc67cae9bf07c922b1b7c8d26e17c807ce17c7e6e507c741c8f7c512cca7c4941047c4695f57c31b8cc7bfd5fe57bc249377bbe3b2b7bb8c38d7b3c7a5e7b2747c37b2127f07b0be22c7af1f00d7ac0ca337abe34c47aab06097aa04ff67a8b70c27a75985d7a728b397a640cda7a4fd11e7a3de86d7a3067277a2ad24d7a26b72f7a2105e07a1c12fc7a1a7824
  | 7, 36 => 0x82ca16d882b653b682a99e818299d2e282654400825e11d282598afb82542d6c824873418218e4e58211c6ad81d2862981c45fc781c07a9a81ae9fed819885df8192a56a818d515c81769ddf81578cdb8156baa1812fa48b8129338e811d4496811d0d0880ebb40080e1d98080d9172a80cfc74780ccf98280cafe6e809ce411809a17cd808d520f808903a4807fb3c18066798080651623805c76db8059abcf804c5aa3804a6c0a80227b89800cf919800b8e987fe919507fe1767f7fd268037fc455087fb3b13a7fab33bc7f91988d7f8e61347f6db6bd7f4583447f3ac8317f19d5737f18aeb27f1508797f11d0187ebe417c7ea525b07e8b31077e868d77
  | 7, 37 => 0x87727a5787229a5d871fbf388715061b870f5bf586c0a5c286b58f4486acb17e86980ac2868cb1188681dc7f866e6f09864ecbce8649cb3d863d4efb8639f9e485ff435e85e90f9185bd867085a74577859ef759859094138586d0808583dd74857cbf3c857c03a7854d7fcb8544fe2485439ec2853eadd18526004e8518f4ed84f849eb84f523b184ecc10684e6681484d1534784c5da8e84b397c18480bdee842cfd81842c0f2f840de2cd840d5f3883dbfba983cea409839990c68384282483782aca83766fb7836cbc2e83579a74834abb40833a6650832aff11831e6b13831739e3830f98be8306673c82ffe14682fd898382fc85aa82d6c66d82d603f3
  | 7, 38 => 0x8b6adb628b4d6e548b4346238b072e148affb9c68af6d5918ad507e78ad2bfda8ad1caa58acde9af8ab4488a8ab28b958aa148af8a98926b8a7d19c78a7c20318a786a838a64c8898a593f2c8a5177848a49745e8a489eb78a47ac1e8a3f963e8a28b0a88a1000b38a0a240489f9d16489f01e6889d84b2289d5295489bd57ec89bcebe9897d8e7d8971bd86896da11d894c8511894b2f6889447cf78931b77f891cfb2f891a429888fd51d188fa142488afea8c8873108e886864568857cb958845580288436add8833630a8832934688228e50881db452881b414b881914088806cd1f87eaf9ac87e2d83f87e11c0387db361187ccdf0187cc1e6387ac320f
  | 7, 39 => 0x8fdd5d998fdbb3338fcd231c8fc7e6248f8677948f8620448f7e52208f6b980b8f69146a8f3af4b88f1a88988f0a06e28f00b0638ef4205a8eeae1328ee6b0a28ed9a1928ece20d58ec302978ea7b5768ea001f58e95a76a8e802aa08e7aaabd8e7933f28e68d3328e4cd1dd8e289ecd8e0b415e8de9a22b8de58acf8dd484798dc528b18dbfa26d8d7ff93d8d6947e88d65b9ac8d56a4cc8d270bf78d1c25588cdcce4b8cc7b7a88cc3a4ca8cb8dd7b8c9aebba8c9949928c818bf68c6ebefb8c660fa48c6137e28c5a88e68c0908428bfddbf18bfb7e1f8bfb2b028bf746218bec93fc8bea27a18bab853c8baa6a8c8ba71a368ba56b9d8b75944a8b743335
  | 7, 40 => 0x94187dcd93f8dfe993f12c6893f0cb6193f0135093ea2b7493d5b17c93d2f30f93ce934493b9fda593ab59f49394e77793805e7d9379d5f6936ad4789365d6dd935c78ff934a1df39348f820933fa7149339d75092e1db3492ddc33392d7701592cb7b0e92aebc0292aea16492a212779279056f925e44659245d90c921fa29c921bff309215f85b91f6adb491ebaf5d91d74c9891c6c4bb91b0e21c917bedc6917494fa9150d73591502139914196309134befa912b184f9111ecf390f2a8ea90e93cf290e6d74990de3fbb90ce9ec890cc528d90a8a02090a2a188906d45619056bf289050e587904785af903e17e3903157c7900edd67900a9ec68ff4c1ad
  | 7, 41 => 0x98dafee198cb006998c849e198ae6c5998ad5de2986f8950986ec6fd984f186698402163983eb6c598371b0c982f73d2980dd3e097ff04e097f2895297e7619897e636dd97df6cdd97cdff8a97a0c045978ff37d977e165c9762cb68975c9609972b607f9706397496f9aa6c96e4ce1b96b79d1f96b625ee96b3be43969b6ec696953ee5968d47c2967c5cde9675e229966b793696576f27964f4c09963d3be79631c30296169afd95b4af3d95b175d695a5dfdb958a83f0956162509558f1de953c90a0953c6e0f95369ce2950e306e94f3e18994d4f65d94ba3edd94ae8465949e503e94957859948e5af39484816e9458481c944c8f20944026d69428c5b5
  | 7, 42 => 0x9d3143529d15cac99d13152e9d045f129ced26d59ce12fcc9cde83579cdd59749cc820cb9cc6b84c9cb5d64c9c85dbfe9c56b9d69c4635f19c3d06f89c3a87889c395c149c35f88e9c2bdace9c0d6ac59bf277de9beb91a99beaf8609bda073f9bd088d09bbcb0f39bbbe3c29bb35fe79b89cc529b7bace89b5063f69b20fff49b1e681f9b1c791d9b197d309b0050709af61ae99ab296099aa0a3eb9a8a4ce89a8728319a805c3b9a7db0719a4e5a8c9a4d065b9a415cca9a3f9d079a2a19769a1f96d19a0e021c99da05f099cbdd3799bdee9699b37946999f5e029993a306998543e59982f2ab996be5b7995519c7994c5c9c99158c85990bd00498ea1f65
  | 7, 43 => 0xa26708c6a2396024a230d002a213d2faa1ef74b5a1eb792fa1de8c01a1cba9fea1c65315a1bde2a3a18262d4a17d0541a16dcf1da16bc44ea1672a9aa15ab737a1498f86a0f34bb8a0e64c63a0d1d342a0bc9ea1a0b3da36a0728170a05a759fa04d543ca02ea9c19fdf85be9fcedae49fb0e8959fae09439fade8e59fa497d99fa3e6ec9f8611ec9f64b9049f5ac9349f5484539f4c9b4d9f145bec9f0d84ab9ef0a6a99eea14b19ece4b7c9ec37ea39eba80ad9ead465d9e9e4f749e5260c29e50a0229e36a8579e02983c9df825e49ded93189de028d19dd985bf9dc5bf5b9dbf4f529da2193c9d97c1b39d94a5c59d722ec69d71ebdf9d579f229d3c70c9
  | 7, 44 => 0xa73e7a72a73a7872a735dd33a6ea20e5a6da72ada6c48760a6ba0801a6b8550da6a63e66a694468fa6848796a66ce533a64e3b79a64b5616a647c325a5e68165a5e12feea5d5c477a5c3b84da5b34d1ea5a88045a5a19c53a58de344a56e0c31a55e633ba526d36ea525d304a4fb54eda4efdc20a4d5ba61a4b8c763a4b453cca4a51228a4a3d592a4a21b03a48eb27aa488ed66a4552c46a454fea2a44385a7a42915b8a3f621ffa3e26fafa3d2a0b9a3d0edf7a399a250a3905144a377a8a7a368bb6ba3612c93a35a0fa6a3392d11a3320ed9a330cc03a32b927ea2fa2faaa2ee85f0a2eb78cca2e52a0ba2d626e9a2b2a860a2aa1c24a28791a2a27a472e
  | 7, 45 => 0xac564a27ac55c26bac1c9e3aac0d21a9abfcc626abcc46a4abbe6cb1abb18c12ab783897ab61788cab5d22ffab56b033ab3dca81ab34297bab295580ab21c2c4ab188ee1aaeea965aadff6d8aa86a5afaa704101aa638de2aa5f31eaaa4c7f60aa45a9d2aa3548beaa2e75ceaa0c3084a9e88ac9a9e72faba9be6924a9bcc1d5a9bc8fe7a98d55bea95faeb1a9449654a941880ba9413dbca901642fa8db958ba8c88c08a8b12c14a8ad5d86a8a10265a89ab93da87cbcf1a87a6be5a85e7e10a8515afba840b80da83b9b56a831d6c6a80e6a8aa80296f2a801cd8ea7f31241a7dd3d04a7bc392aa7944cd9a7908a27a78ba73aa785f0b9a7611a8ea755d6c8
  | 7, 46 => 0xb1abe3aeb1a90170b1555517b1423c20b13ab043b13a044eb12f2593b12f0aafb10f9724b0e8fb43b0c5e3bdb0b59a47b0a5e641b09faa1ab084fc6cb0754439b0704e66b06ac193b064fe71b02e3511b013c996b00b583fafae7f8fafa21555af5b8cc4af506991af418110af0f9397af044f63af00560baee6ef2aaee0bd9eaedf37f3aec28149aec1be13aeb8958cae9efc37ae96df06ae95c0c7ae95694eae82ad2eae38646bae2e9737ae155526ade75399adcb2a41ada2856ead974013ad9563cead91e280ad888eb6ad5cb0c8ad2cf727ad178e4dad06780eacf07eabacc8b775acc42bfaacb24501aca7e99caca0575cac9f8c0eac9e65c3ac8fa4e5
  | 7, 47 => 0xb65f2d36b6396563b6296f8bb604789ab5f24683b5e2b24cb5d626dfb5bfb02fb5b2ee96b5ad9831b5a232fdb5779c2cb571e962b56a82a8b564d31eb55e1826b5561afbb5408650b52d7ccdb50071e5b4fe48f0b4fd43a1b4dd6947b4d54b79b4c3da16b4c16f1db4c13048b49cc3fab49a0e12b47b286bb43f24a6b4286696b405500eb3da8228b3c23862b3b82146b35b1cbab34114bdb31e93e0b30b2f2bb2fa9166b2f93754b2f6e630b2d2a895b2cc7709b2caf15eb2c2ed4bb2bb1ba5b2ae3ab4b2addb3bb2a923ceb295004ab294067cb28deb04b27112c5b262fc74b25d0781b25ccfddb2211ee0b2068d18b1ffcd27b1bcbe73b1b67992b1af5a9f
  | 7, 48 => 0xbc07de1abbeab028bbd44f38bbd31adcbbc2504bbba832eabb960d54bb92832cbb8a8fd6bb8345b0bb694028bb467997bb4598aabb328e9cbb2e414dbb1d04e7baf51ca6baf01c14baec5381bad4191cba9a29b4ba6dd968ba6afcf7b9f19f52b9ed828db9e3c030b9bfcdc2b99dd1beb99d538fb9847babb9687df2b95fc4dcb94420afb941d466b92d73feb9054821b8bed246b8a4aceeb88d4f76b88c177bb8698cdcb81957dab818dad1b7ff6527b7e895cdb7dce3f7b7c296d6b7b1afe0b7966a5cb78170c0b76f9435b7314b7cb722ae07b7103214b70202f1b6dc20c1b6c342dfb6c289a5b6936693b690ff08b6851e40b6731478b6679f1db660bd7e
  | 7, 49 => 0xc09d51c4c099a1b8c09005aac07d355dc0738b2ec06e4a76c04266d1c03f72edc02fe7c4c0151dc7bfd76168bfd4ff32bfaca056bf7917ebbf69add0bf57004ebf54f993bf37995abf3167cebf132b79beefed30bee9174fbee785d4bedfce9dbedd8102bec317f3beb0ced1bea5dea3bea38046be9ea988be954b22be795123be68e953be48b3a2be410ebebe2d8987bddeb2eebdd6ad2ebdcf981abdcddb9ebd965050bd890cfabd7640ccbd73cf41bd6a0544bd44bb7ebd3c0695bd2aba2abd19dbc6bd073e8abce74427bce43796bcda34febcd29b33bccbc0cfbc9c1792bc945b81bc8a2178bc871a01bc819cbdbc76c8cdbc46ee01bc29645cbc1cb8a8
  | 7, 50 => 0xc5c4b5a1c5a6c52bc59ddfc1c5288bdbc5116e2cc4eac08fc4e814ffc4e2ebb0c4e06e33c49ac0acc49030a6c47bbf15c476ffddc46b2ddec43d00a1c41c0979c4144266c3f90ac3c3efbae0c3c999f5c3b97eadc3b673a9c3aebdd5c3806a2dc37d0038c3720fcac3460ae0c3426f22c334df98c31a2909c2d4d0bac2a6e67ec2a1d1f0c295e5f1c29458d6c267ed43c2377d54c21ceb42c20723c2c2066d61c1ed4205c1ec4978c1e40e1cc19b2b03c192edbfc1887a8ac18242e7c17eb73dc1749118c16562aac1631a9dc14e12a9c133ad19c130435bc11705a3c109348ac10848d4c10148dfc0fcb5b8c0fc5b94c0f4b4c8c0d6614dc0d63e63c0cff101
  | 7, 51 => 0xcadffd58cac5d9d8ca8d6c92ca84c866ca82cececa81c072ca5e0c43ca5da5a6ca4936c5ca1d13afc9f76f97c9eac828c9e73fb4c9e72516c9e49618c9b9d25cc98edb70c986c06fc9836eb6c97c55f5c9687916c940c14cc8ef123dc8ed8957c8ec0ac6c8d1599ec8a09995c891113ac888fc0cc878ab32c86ccedfc8587351c8462df5c839b02dc830c9f0c8266ad0c8236ac0c800414ac7e7166ec7e67733c7cc77e7c7b4a6eec781f5acc77e78e9c76c2398c75cd022c7504573c747390fc731e226c6fef2dbc6eaddb1c6d70a69c6d63d5dc6b92d9ec6b2244ec6a2074bc684f5e9c664d5a7c6527352c6480c04c61c949dc6025fccc5ce18f1c5c9921a
  | 7, 52 => 0xd08aa771d069f15fd05d6a24d0422da8d02e8abad027b8dccfde7734cfd13f01cfbf39fccfb4ea6bcf994068cf8e3f7ccf88a7bdcf6c39a3cf6a0422cf493966cf42a826cf39c17fcf389598cf186fd5ceee8233cee9adf9cedbed26cec38d22cebc2c68ceb7fa32ceb6af2fcea51317ce5aff61ce41d1c4ce3c1774ce001bc8cdb00842cda31571cd2bd7b5cce9f988ccd0a3cdccaa8410cc8562d5cc82c6c5cc6d58f0cc660edccc631b9ccc4a8bf5cc4a4b6bcc278f10cbff66e0cbe1d482cbcada2bcba44ad9cba28611cb706438cb4e0814cb412d06cb36b193cb31214ecb2bf6b4cb20c785cb1448c4cb04396fcafdf48ecaf6be9fcaf033bbcaf006d2
  | 7, 53 => 0xd67f7503d678be6bd66a029ed631f0eed62bc2ecd61ec321d61c7e10d60117c2d5ce94fdd5c7ff2dd5c67f50d5895178d55ffae3d54f5916d529f395d525e02cd510b5c5d50ab0ddd4f1d7efd4ef0683d4c363d9d4851ae1d4826c0ed46d6f1cd445b550d435f714d406ff51d3d0be22d3c76aebd3ac29d4d38a4a2fd38357acd34fce76d31e7778d31e1e63d3090c82d301ee4ad2ffbaf0d2ce0addd2b21d22d29771a9d293bb98d2894c7bd24ebdd6d23309b6d230c1a9d227d0dfd20f7563d1e93b11d1e2f630d1adaa78d1a82edbd19d980dd1991136d1576a87d14adb21d1455ef8d143eee4d1180281d10558ead0ed5cddd0e580fdd0e0afdad09e8015
  | 7, 54 => 0xde0288d2ddf97ec1ddedb790ddd3702fddbe0dabddb2754cdda82428dd963e89dd816db9dd7865abdd65a083dd5fb860dd31177ddd29f945dd197fdedcc7e529dcacd369dca44cc8dca20690dc86a5c2dc8071b1dc31bf37dc16c2a3dbf33041dbb03affdba31cbbdb8d9255db8adf7cdb4e9ebedaf70f41daf3300fdae2a5ffdac8d4f6dabc7da3daa82d77da9aa442da5dcea6da3d2b99da148e4cda095874d9fd4ee1d9c6c325d97762c0d95ca370d95092a7d90a05a5d8ddec04d8d1696fd86fa1ebd85d3f4dd7fbea29d7f6b1c1d7e2e016d782b7f3d7601a6fd73f36dcd713fd92d6e85a5bd6dc05ecd6cabd22d691229fd68fd6ffd68d43e6d6820474
  | 7, 55 => 0xe688ed43e6675ac6e644f9f0e5f39cffe565c156e563cae1e5365a34e52ba1fee51a79b8e4fb3a35e4e150cfe4ddd63ce4733651e46db414e4684281e4280ed3e3c34adbe34cdd28e33ee203e3225c11e319cbd5e2fd379ae2f96dfae2f94e9be2f3d9bce2e52d6be2d77eb4e2c48b72e2bad871e2a93b15e2a064ade28cd4f6e23385c2e230aa29e22ceff2e21bffdae21ac389e20ec390e1e5382ce1e17512e1d4a77ee1b449dbe15cbff9e0ff0504e0f51399e0c6b833e0ba37ace0b39e94e0a4b4dce05e2a2fe05d32a4e05136ebe04839b4e0027c0edfc94f45dfaef919df8a0190df7698e7df32fba2deebf533decf1f06de89844fde2f0a1ede2a66ac
  | 7, 56 => 0xeeb34a86ee75cb34ee4665d7ee2c9866ee2bfc8fee1d5a03edfa156bede984bdedde9266edc29939edbb7b01edb3a456ed2aca35ecfaf159eccb8e4becb3cc10ec6faf52ec676cd3ec3d2dbeec0ac05cebdb89acebc2d76aebb0bf2ceb8b8475eb8b7626eb4dbe4deb4d4423eb43da3feaf3c6b9eab4b24beaa5e452ea8d4603ea5e6f86ea31bb06ea0e5c00e9bd36ace9b0bea8e9793946e90926c4e8e6f3a0e8e16a42e8aa7fc6e8994b7de891d549e890b462e8905076e852f305e84c9f65e820ca2ee7e2b9b1e7ddeedee7dcf56be7c505c1e7bf4996e7bd644fe7b775d3e7a330b2e74796c4e7296a62e6f86245e6f7833ee6e7afc6e6bd0ab6e698d9d7
  | 7, 57 => 0xf684d3e0f678a2a8f6745e25f66c9399f6289dbbf61f4dd8f6192aedf615faa1f5f98e3cf5ac9330f58a4128f5840428f57b301cf5339ddbf52680b1f4e6499cf4e36825f4aab762f48fed65f4245d00f419e2d0f37e8b78f37d2702f31e86aef2e89de3f2cf95b6f2b72ee2f28ce93df2705d2af26dd267f261849ff26146faf2441d52f20d5143f209136ef1ca4bd1f19e87bdf19656d9f18fe2a0f16c8de9f1361fe8f12a5b12f1246e03f11ed15ef10f2b1ff101e99ff0fe6ae1f0a433faf082adb8f077f399f05b68bdf03eb446f03b2628f038be94f02a05a9efd5bdb5efb89d4bef8b4f4eef79cf29ef2c747bef1fc936ef0e611feef68c10eed17fab
  | 7, 58 => 0xffeea472ff9e8201ff97b5a7ff920441ff50b6a9ff3d6dcbff305467ff1f078cfea80b5dfe9cebe8fe8f7e6dfe786220fe7661defe71171cfe3fdc46fe0fddb2fddf2910fdd4482dfd6d3ae3fd3ace1efcf0ae5afce19526fcc79f3cfcc0fd93fcc05982fc8cd0d8fc7045fcfc189f7dfbf2c2c1fbea9af4fbe6f336fbe4de7dfbcb5be4fbc7dae5fba5ffd3fb8eac68fb5b7cd5fb4085f0fb30febefb0b694ffacc2ed9fabcd383fabb7b5efa9124ebfa8aa873fa40d9cef95560f3f9123a1cf8c26b80f856d317f7fb39cbf7f92512f7d0ff4bf7b2af12f7a90469f797b82df7846e2cf7629b8cf725f4c5f6e7814cf6c9c562
  | 8, 0 => 0x10f7e9f310333ffc0ff3de390fae88920fa167560f2c21390ec4e3590eb8ce0b0eaa8def0d5746d30d53246a0d50289b0d18496c0ce4034d0ccbb34a0cc835e60c144c070b6c7c7b0b0466250ab8c1990ab47d0c0a9ff33e0a8682e50a76f77f0a2ba6ea0a1b2f590982d2c6089e5611082eedda0820b1fe07fe429307c71ef9079005a10787f53e076984ea07473014072ece3307003b0506fc9d1906fb733606ea94d20697c630061ada350617a70d05a7e61404eb14c404b12887045c266a043e32af03a7202003990875038b837e02eeac4f02db0ed302cf878b025cd0870232b86101b929740197615b016e6ba10131438600b358a700aa4bb90093fbeb
  | 8, 1 => 0x262de707260e095925d2ef0025ce4ee525add76b25a15f722592e8422559cd312550a85e250e35d6246efac42448920123758aa4230a1e752295353b222df85921c55bf621a4c6a7218dadf720938af6208dd8be207ed7401f88973d1f45f88c1ecf60e01ebeac0d1e89ae6f1e52c7bc1de052241dd9d3ac1c8d9c291b4d3f551b0674a31a816d6b1a64ae881a258fe91908cf1f18eefd5018dfd7d5189f9fb91847f33d182f2deb17ff4bcf176dc61a1735a80f16e3d3db16d3935a1533ba4b152c741715131b18150ec2aa150eb8f714b69fc9147d4bac147474a81455233413a53d6b13655972136531fa131f7df112b5b6bc1259b51811e4b93411e47d9c
  | 8, 2 => 0x3c2235d83bdcb0373b0135d93adfe42b3a547b843a2aa19239d4951e39b97409392fcdfd390c5473388d7388386ffe9837c2c53c3727e7be36b51586367e2d8c35d517253597f577359595c5353c0c7f353b2792352a274334734c0033e1b7943392d31f333a65653237b34b32276d6f318c9d67316a1c8a31461a103117ffb33115336f30d3eb893083d80330833624305fae1b2fdc50ef2fafa8e02f3483ed2ee7105b2e556bec2df1ca722d33f9752d0a40cb2ce688d82cacef0c2c3eced32c3b72f42bf4ef9d2bda88122b86ab602b82c1162b777c1a2b0e83a82a8e0ef62a7b9d122a2246d828c867cf28bf1fb7285c4d582817c88727a0ef7f2732f2a4
  | 8, 3 => 0x4e9130f54e7341864e5924bd4ded082e4dd2bac44d8e30d04d5aa7734d0962354cd14fad4c84a8664bce76dc4b770bf74b7151294b6e49b24b41f4464a3775da494e9f8248ec4b3348d0511048be5f6648a7cd49488997e348491b2c4829041748097d0047e02910478c1c8246fa79ff469e2a3b4691b69f465dff814609b0a345b7ac42448962ae44894810446e740b4425a29c4398d15342c1b1d9428efe9d425f2ac441e668fd41672d164034da1140171a6d3f72752a3f57ed133f54bd343f38e3843ee7f0a23e60a6713da1af303d9591df3d8e844e3d541e1e3cfb59403cf1cf703cbb73d13cba18c73c9e07e53c93b7053c7912313c71d06c3c532a94
  | 8, 4 => 0x62bebefb62972abd61f6d27b61b53a8e615360ba61333fd56106611b6101da4460dd09a260d3977e60a332d4607177b6607067735fbc9cb25ea9b2d95e5a5d9e5e4e04b85dd0ddaa5cd50cf95c52e66b5b6fb8c25b600a505aed17a95a6b723f5a3d661c5a1ea5f45a018edd596e25185967a1315958886658e62cec589c7b3657a7e989579ddafa57558e4f573dc8ce56d8680856b75c3e567d201a5657a5ce562e68c055db874255cd868b55a9cceb559bd678557a1d6b556af7f0554c4e0755360c50552a8527551e6296550c693d54e57e9753dc483553c79de45362eec65277639751f16b0a51d5d2d951bf642851b7799451692fb450383d054ff0798d
  | 8, 5 => 0x79bb382479606c737917ed78790417ae78a82c7f77fa2e8177974a1f775d16b1766bfb7576190b7975baee187597748e755b89d574b81c43747426657415fbf573bd8ac473b39f1273b2ed3b7388183c7296cfd07216c93c7203962c70ecac9b70c7e10670855e68701cf62b7015d47b6ffe420e6eb4dbaa6eb272ec6ea6f1676deae0596db722376daa9d9b6d6b51e06d1c516d6d1b3e5a6cb26bb96bb0e3bb6b69641c6b41219c6ab2f57d6a62e1f769bd24c56937f48968fd90c16859732868581990681a276d67b89920677bd41a66dbd9206561cb0a64b5df4c64b5c4ae64af2ede646bfa526413d3b063fad21963bebf176399af826358f8d963101bec
  | 8, 6 => 0x92e6c5f892c354ad92aebc029211a0f591b0e21c9067685090604b638ff4c1ad8f9601818f4d25cb8f0269148eeb73318ee158488e68d3328dc2da5e8da911578d5d918f8d5d76f18cca7e958c8b35178c4386c88bb8986c8b6c703c8aa148af8a786a8389f2990088485bfb87fc56a687f969cd875c7131869557ec86676df98649cb3d8645446685420d498527401084f8c50f846e6adc8304681d82fd898382d603f38267cffd81f8872181c07a9a8166f3aa81442d798114682b80ca20f280a859317fe919507fe3fef07f1f868a7ded13067dd934ea7d68a89f7cf7e8ac7ce1451c7c6f50277bec75477b5d56737afb30307a97eedd7a5ce0897a306727
  | 8, 7 => 0xa840b80da7c2fbaca7167c76a70cbe18a6660099a631ece7a52541ada51f168ea4166dd1a399a250a3905144a3403dbea33fa120a3352547a2d5ce1ca140e4c9a12ea253a0b3da36a06808d4a024cf9d9fd4a8919f9b3c079f875fc69ed85f909eb21f6b9e4877dd9e40400b9e3f26d19e38bfc69e15d2e19e0b503c9dc5bf5b9d70fd509d579f229d278b3c9d2056ae9cfd7a789cc6b84c9c8c09a49c2bdace9bf98d4b9baf65979b7bace89b62afc39b20fff49ad42e429ab0d76498d2826198c4a86e986a027798147f20974650c59734b18b972b607f96c32980958a83f09559afdf94d4f65d94af5773948e5af3944278939429d14e93c8e8e992f7f384
  | 8, 8 => 0xc696104dc67d9e7dc5dade93c4e06e33c47bbf15c38b5d92c2e4561dc2d4d0bac0cff101c08e773bc0514c3bbf54f993bef2f018bd50a77dbcead9b8bbd44f38bbd1b492bb1d04e7ba03cf20b96c4a99b941d466b866e1d6b7890a8bb6e29f9bb5f24683b5a232fdb59f567bb4888f23b3f56587b39e5a20b2f008ceb2e6fa18b2d2a895b2cc7709b2caf15eb2b3fc0eb2ae3ab4b255039fb24c59d3b20dfb53b1917528b0f4c0c9b0a11c10b08b4579b048aadfb02e3511af6e2900adec450eadd2e916ad79c6ebad362381ad2cf727ad1063e5ac90fad9ac7acadcaaca7a0eaac75e20aa704101a98d55bea8db958ba8c88c08a890cb93a87a6be5a840e5b1
  | 8, 9 => 0xedfa156bed30ad92ecf4e02febc455dfebbc3caaebb0bf2ceaeeebd2ea849342e9784f08e8f8fe7ee7cd5c9de6b044dde58e05efe448ec0fe370b5f6e31f66aae2bad871e1ee423de1e5382ce19e2eb7e0027c0edf7698e7df1f6cb6dedee97add53c111dc9d17cadc7bf1c1dc1ec7f8dbd7bb68dbb03affdae2c09dda0e4098d9321f3bd83a6b14d7b780c1d67f7503d61ec321d61c7b14d5ceaf9bd5895178d584caa1d449238fd406a786d2af468dd227d0dfd1e411f9d18ecedcd12e4a90d0cd98aecf8e3f7ccf39c17fcee9adf9cedbed26cec95c87cdccf3f0cd62a01fcc20cb57cbde021acb3f2cf9cb3bfedec9e8970cc9b9d25cc9b54b85c79a7740
  | 8, 10 => 0xfe7661defe264b1efd5b111cfc026e0bfbe4de7dfa94420cf9a8d23af9123a1cf74ad286f678a2a8f60a5262f3182de6f261849ff209136ef1ca4bd1f1a5eeacf172e479f1383044f0c4d02ef09c931ef05b68bdf02feff5f0269217f01a6f86efe909f5ef579724ee4a28f1ee2bfc8f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40988408c02108080000002100c4201240044040000000d206210200000001000000049021080d00621024208420342004404c4008811080910131090204620804028410080188801023100a204620244080002840108071010000210000000000001204009007101211002020008020084340808000308010048200
  | 1 => 0x1802040004840c824210100012104002102060001840c00010810000e103000242020003040c00070808000e102429084040000840c002008080084103000042034c10481000620820001210200014202d52108082c421010000a104001a02040001840400420814048420280988408843008089820100b4084202
  | 2 => 0x861804040034441122621025448420260908404001304068262102244842020020a208c1310810000608134484202a60a2408c4314810002088231080204001202028121080800420800005110400090204002404112a621020000410000120206004204040060081800c41010b18840800200410000508180002104
  | 3 => 0x62081000c810200108208000184080007082000c81040018220800028408000308231448202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4080
  | 5, 0 => 0x1e0c40e1a1c0070e3058a140848706203870e1828306101810204101
  | 5, 1 => 0x141c387020c387284c08924485110e1c50302087810e180870e04810
  | 5, 2 => 0x185040a0204b81060cb071050080245438c10003810e2c58f0a04613
  | 5, 3 => 0xc043870248008221c7871604d01143c3080e1c0191428c991860388
  | 5, 4 => 0xe1c387381c6010604c88361c387162c60106181140e500930e1c383
  | 5, 5 => 0x181c0920c187870048f8f12783981044787061c38f0e743802e04411
  | 5, 6 => 0x22848f442040710246030e243210e046060c803870204099181ce83
  | 5, 7 => 0xe1c908021c0890e0438f0e1c6070e1c4921c3c08f021c788102c191
  | 5, 8 => 0x1e8c0810e1c087123c4830e1cd8f023860118203850c00403061c609
  | 5, 9 => 0x1c012010e040810e1c381003c08c00285070e3040718046070c24781
  | 5, 10 => 0x1
  | 6, 0 => 0x5c1c3865a7d6072e1c3891e1958154a418a0ea09074e69303065cea5
  | 6, 1 => 0xe1ceb434ac087660c388561c3b00e1d90114758b0243178b0c3c387
  | 6, 2 => 0xe0dd0a56e43080c0dc0302505071268a370e28387101c4086ed9a82
  | 6, 3 => 0x7a2839a6828387342840878043872e18387060cd060e2039d161dd9d
  | 6, 4 => 0xe1dc8a7c2140a060450a0e1d81460605010e284070e1c09a54a5c12
  | 6, 5 => 0x341c517020c540020cd011428c2c0c283a6721cc36021d83f0e20e83
  | 6, 6 => 0x101c40a0e744065021307141c3ad8304c011018c070c0d28a0204d07
  | 6, 7 => 0x2747870f0c0b00c06142065c08a30047bc061d2870e20b971005a2d
  | 6, 8 => 0xeb18c581000af883d398161a0355a281a81e056ad101d2870604507
  | 6, 9 => 0x70a31a0e945070e480bb1094b07741851a022190764040a3142a201
  | 6, 10 => 0x60408190e85283a203ac0e1c086847430762b55b50e61c070f1c1ad
  | 6, 11 => 0xe5c3834a0450814952860e1ce9d700ce9a0204506701c3071418606
  | 6, 12 => 0x3b299080e69e010300a1a14283ad2e292a8920c38706c6108760cd3f
  | 6, 13 => 0x9620408021d58870205030e04907061c417620408a14281860ec651a
  | 6, 14 => 0xe1c3881529c060e1e6070e3c4321004307102838756297401e84407
  | 6, 15 => 0x14607870f2a34b020e2390c6092f023c3188c603370e1c40b5a0c381
  | 6, 16 => 0x1e28346146040c10943872e681970e1cd2a993c39a9d340830e1a507
  | 6, 17 => 0xe1d81703100884abc1bb0c5c93a76e478c0e184070e1dc810e74086
  | 6, 18 => 0x140d410103038a0c9989830b6618501c387181d3505a283011e04387
  | 6, 19 => 0xf44b8134044010ebc3b7022009a0e041ad0e48387144cb813a1dc81
  | 6, 20 => 0x6eedd01060dd130eb4d030228bad733ce8802c0c01021e20a341daaf
  | 6, 21 => 0xe1cc0730ac52d0d001862c28381101928759044351060a014e1ddba
  | 6, 22 => 0x260c9010e60187567408107340864d49b870e1c40814c418710c4507
  | 6, 23 => 0x8020c33a420d14303ceb00e216532e6050706e20810229cbb0e19d1d
  | 6, 24 => 0x621a865a616860e1c401021c3933a05d0f0e043b10e283870ed03a5
  | 6, 25 => 0x2205010e21886100c4086861a030704406641c38c1f103860e04414
  | 6, 26 => 0x261c31410c43880e1c19d0e9438a18200811020c070e1c3880f06701
  | 6, 27 => 0x61d3303a04d030e1d7070e20c2d0e1da980c74183021d6070e043d4
  | 6, 28 => 0x101c3870e0c30330b0381024c083060cb88101c1c40ee17ab0eac38c
  | 6, 29 => 0x5060e88061c18710203be0218087101c3a6020c3875ab56d23ae67d5
  | 6, 30 => 0x26e04065edd4010e28a080e0d6ad4c0c9bf3510397641c3ab0cb4383
  | 6, 31 => 0x1e1c030b068383021c0a8304c401ae283071069e2b02c43d63a5dcad
  | 6, 32 => 0xe1c3880c1c307300620106056880d00407630819a0e1c0830eac1a8
  | 6, 33 => 0xe20401263c183301da080710383020d8871f64c1d113c4870e94c18
  | 6, 34 => 0x841c42d81053070e0d5d3101c7810e3c4989821a870e0d431021c430
  | 6, 35 => 0xf30d070e1c0983a043812405aca941c3836a040b05aa03911428387
  | 6, 36 => 0x4e1c3bb105c3080318607646839a0e243a45a19b860f283980e05187
  | 6, 37 => 0x8020387b405407540438103080982e044889c1860706c40810e94088
  | 6, 38 => 0x101c083020c1860c203b2062032302d16870e1c38f7e6c3860e04387
  | 6, 39 => 0xe613410d326467c6818a5a04e884a0e0019420087142898106056c4
  | 6, 40 => 0x3080b9630cbb10e1c39a0e1c3b106483920e1da083a1c3813495fb4
  | 6, 41 => 0xc1c387062038610203a610f84406c68bb2561d82504041830205688
  | 6, 42 => 0xe747b73a20534061c381966862d101c3818205c0856a14460631f81
  | 6, 43 => 0x5804e810e056ad31343860e2818a2e6841d02952876e61a9d3a283cc
  | 6, 44 => 0x2201c3061db080ee03a7500d28680760077e601ab020c3c60e60446
  | 6, 45 => 0x5e0cc074a0d33906060810620098882178110043870e0c317023dac8
  | 6, 46 => 0xe0c0810220e870e1da0a0e1d3031e1d597503c40806c60c44a60381
  | 6, 47 => 0x2e3cbc60e0c3985a1c0c55a20403021cb8702300810e05a343abc38a
  | 6, 48 => 0x6ae2089ebc0871e1c3881020631101ce87140da1714956b50e203b5
  | 6, 49 => 0xe200834a1e14f1020603121c407680cbc05e043880e1c3080c74983
  | 6, 50 => 0x20c08703183c510040880e1d4060c5e0280e1c0880e043860e749a6
  | 6, 51 => 0xc0440c101c3ad0e5c387070220730764285a0c387681c41a0e0c901
  | 6, 52 => 0x80600870f481a842203cd0e5c088580ed830ee03870ee43870e44388
  | 6, 53 => 0x20c08802ac0870e203ad88200ab0f10e97020c4870edd7af6a1ee07
  | 6, 54 => 0x881c3881251a075a61a010e60bc00221298021c08a612ce819904401
  | 6, 55 => 0xe0c501121cf860c040a40cb4087b669288101c3a51020788061c388
  | 6, 56 => 0xc2622d5e0c5a506680870e04b81027658702204343a48387141c383
  | 6, 57 => 0x101cc03023c18714184870262ecb0e1e6880e25a08681cc0188bcb88
  | 6, 58 => 0x120ce810c04e810e200be02c44188018e9d6a21a880ec129d2e1c187
  | 6, 59 => 0xe752810e0588102ac09d0e1db810ea0b810e1c397021c38106b4087
  | 6, 60 => 0x14ac0870ec4bbf0e05a870e05883020d3080c1cc37061c607300d687
  | 6, 61 => 0x21c3ad0e043010e2808730cc0c40ebcb81020c2a55a754010310c43
  | 6, 62 => 0x98200819604081bc1c0817c1c383021c3873adce816e1d88c0e05686
  | 6, 63 => 0xea0781500582868b43870e0ef870e04387061cba23a0d4370e04bcc
  | 6, 64 => 0x2e28a079674087021c0b4681c0870e1c3876e0439d3007032023d407
  | 6, 65 => 0x2a03812e1c0873a743873aa00870e5c0870e1d58702043870e5c087
  | 6, 66 => 0x40a51e044980e040bc020408762b63170ec43cb025d5293a1c387
  | 7, 0 => 0xe283870e74c2f785c387bd10c070eac387025c3af0e5c386c21de1a
  | 7, 1 => 0xf84d310e1d2870eac3870e1ce870eac53e10e8c1d30603a52f10b9d
  | 7, 2 => 0x84d0c170e2313e0e5c44534040ab3b040a7805c39d341e387821cc1d
  | 7, 3 => 0x21e09714692b10e75e070f44d07c61c41862743b43404e9d101c3b5
  | 7, 4 => 0x3a1c38a7c1cc4a565c530305c398c828eac0e0c3c0301cd1810e4398
  | 7, 5 => 0x5a1cc073060081305ce870e28b982e60b970f84d1a34e4c0a145c387
  | 7, 6 => 0x21dd070e1c3970e98c070e743981061897101c39a0f903a83a1c381
  | 7, 7 => 0xe0cd0770e4c07a260c17341c39d0e68d406a1c3c14cec3873aa2f28
  | 7, 8 => 0x2f08c1a0674c1a9e1c38a306141d0edcb9d0e5cc073a743ad0e1c3a6
  | 7, 9 => 0x21c39d0e203873a1d3183a1c3873a1c098301e207b45c0875e1cb97
  | 7, 10 => 0xc984010edcc073a1e0440e68e985e1c3980e60c0134743c12eb663c
  | 7, 11 => 0x801dcb70ebc3870f3038734bc39a2e7438730203b80edcc314c1c387
  | 7, 12 => 0x3110e8735883c40e1ce810e1de075e1f2870e28c3c101c5070e1e201
  | 7, 13 => 0xe603970e1da9a341c087805cb97341c39a0e1cb87341c3ca0e1c3e6
  | 7, 14 => 0xe1d307701c3873a2338710f8c1d3a5db980e743872ec4d17701c0de
  | 7, 15 => 0x30e4d070f1039dca04d610f940875e1ce872ea0c1a341c3880274b97
  | 7, 16 => 0xe1c39a6a1c43930683870f9cd1834683870e20c1a101c387141cd07
  | 7, 17 => 0xe5cd073ac4d173a68d010e5c3de30c83c230c43e70e1da97340c39d
  | 7, 18 => 0x30043b90e1cb9881003870e1c3b62e1dd8734743873a18e9d14603ab
  | 7, 19 => 0xb45cc0a3544c2b0e1c39a0e5cd6270996813a1cd2d0e68bb50e1c0e8
  | 7, 20 => 0xead898721c387941cc182e1c3b230758613060c0a0c603983474397
  | 7, 21 => 0xc85c3985060d073028c079404e83342843176043b8301dd017460c17
  | 7, 22 => 0xe1c3bc6a1c3b730b43e26428b9a70203870e1e3bc0e1cd180e68387
  | 7, 23 => 0x1060e870eddde22e6039874281870e1cbb114745183468c08601cc07
  | 7, 24 => 0xe68e9702e439a5a6931a35343870e1c3870e2a6173a1d31d0e1c39a
  | 7, 25 => 0x2e1ce9d0ee0e870e28c18841c3973020387601d8870eb0b87141c387
  | 7, 26 => 0xe1d4440ee9cb50ebc398c21c1870e1c3880e74e88141c3870e0c387
  | 7, 27 => 0x310eb483005620e28387601c3982e1ce9780f00b7773054c0e60e9a
  | 7, 28 => 0x7875d070e600813028c380e5c3a502043b9722039d021cd185a20087
  | 7, 29 => 0x501cb87061c39d0e1ce9d301c3bc0e74387c91039862043af76e4c1a
  | 7, 30 => 0x342b29a4a20bca34b4b970e68ec40e5c3870e1cc2f3a04c070edcc1a
  | 7, 31 => 0x621d5970e5e01d0e1d2980e743873061c980e7439a306b387301cb97
  | 7, 32 => 0x301c3873a1c4070e5dcb90e743880eec39a3a21d400e683a8341de07
  | 7, 33 => 0x685c0872e1c5078e1ceb00e1c38134a0387585c39d0e1f2875a1d362
  | 7, 34 => 0xf9c38756bdc970e1c387301d3180ef03cc78f00980eac38a101d59a
  | 7, 35 => 0xef8398141c3877221d9d0e203ba30a0e972e5ce87021c428021c3a8
  | 7, 36 => 0x301c39d0e6959a8a1c3872e74c611460e876074387681cb982e5cb8a
  | 7, 37 => 0xe072674a5cc070ee8c170ed1b9d0e743830e1cee53a204073154397
  | 7, 38 => 0xee8c07761c4070e1c3b53a620680e1ceb9301cbb90e1cb873020403
  | 7, 39 => 0x2618c10e605070e1c3b52e740873a603b90ebcc070ef03873060387
  | 7, 40 => 0xc61cb9a0f10d4030743985e1dc06601c3978260d179ec4b9a0e1daa5
  | 7, 41 => 0x268d280e1cc07341c3870ec5e0a0e1da3e0ec4c1d2e74e870e60c1d
  | 7, 42 => 0x30178730683984c1c39a0e1da872e1c3b60e1d2e830d43872ed4e87
  | 7, 43 => 0x301ce8702603b23475c18021cbc42e1ce87681c3af6910b81d21f097
  | 7, 44 => 0xeb4397506041dd0b438710e4e870e203c4301c3870e617870e1f198
  | 7, 45 => 0xe1c3873a043870e1c3870e2981a2ea03b60ead6810ed4387341c387
  | 7, 46 => 0x2e1c3880e1f2c4301c3883a1cd2f6a1c3872e1c3c42e69a830e5c397
  | 7, 47 => 0x5605be85eb039d301d903641ce9d3b9c3872e744080e943ad021cc1a
  | 7, 48 => 0x2c31970e60387312a0070e043873a68e873a74c5e10b4381601da07
  | 7, 49 => 0x2e740b5301c38702603b9301e0a8d21d598101ce870e1c39a0e1c39d
  | 7, 50 => 0xe98d1d0e5c3ab4c1c3e57ce00873ac5a370e1c3872e1c3870e1cb87
  | 7, 51 => 0x701c3980f00d07621c3873468c083a74c288a1c38730743a578743a5
  | 7, 52 => 0xee80870e5c3877e683a52e60e98101cd176274387141cd070e74383
  | 7, 53 => 0xe1cc1a0e68387301d41d0e604180e683980e1ce980e1cebb0e1c387
  | 7, 54 => 0x62743ab10614073460c283a1c3980e1e21a0e1c3875660c2f301d898
  | 7, 55 => 0x21c3870e743b10eacc3902683b8101c397301c3870e1c3c068d4bc1
  | 7, 56 => 0x6e1cc07305cc183a1cc1d5e6038a302161d51983a80ea21173a1dd07
  | 7, 57 => 0x3a1da010e1f3870e060402e6839d2e1c3870e5d587ca1d5b70e5d697
  | 7, 58 => 0x301c3870f00e8734dcb980e683873abd69d7274eb7033d3180e1c3e8
  | 7, 59 => 0x3a604370e984073a604300e60b870e1cb97c41dd0330615980e1ce87
  | 7, 60 => 0x10743ad2ec83c02e1c0873a758870c743875068d07021c39a50ac3ad
  | 7, 61 => 0x565c0986204d1d3ab43a83a61a870e0c387305c4300e5c3b0301c507
  | 7, 62 => 0x721c3870e60c1788743977da169dcc06208301c3877274387021c381
  | 7, 63 => 0x5a1d6875a1c3b5021e08a2e603970e20c251060088101da970f00388
  | 7, 64 => 0x2ebe2170e1ce87993193f0f003872ec03973a1da0762743980ef8387
  | 7, 65 => 0x2ec0e872e1cb9d3a1c38730043873a74c6202616980e1c3c4ca1cb87
  | 7, 66 => 0x881cc375e1c3833a1cecc30d1be42e60d286228b985a1c3980ea1307
  | 7, 67 => 0xe1c19a021c3872e603970e98c060e1c3830e743980e1c3873184397
  | 7, 68 => 0xe200873a604181460b970e1d307501c3ca0e753070e60e97341cb88
  | 7, 69 => 0xe1d7870e603bf0e1cb8788683880ec18870e603970e1c4077274d07
  | 7, 70 => 0x141cb8a301c381641c3873060387301c3b70e1c3870e1ce880e6a217
  | 7, 71 => 0x274ea50e1c387cc68ec62ed0c2d0e1cd182e1cb87965c3870260406
  | 7, 72 => 0xf2978710b5cc12e7438731943870e20387346830734043b40e1cc07
  | 7, 73 => 0x2e1da0734a14180e74e8734b43b910743e73060d070e68c440e1d807
  | 7, 74 => 0xe1de18301ce980ee5c87105ce870e7439d2e1c398581c39d2e1c417
  | 7, 75 => 0x965cc072e7558706d03870e744312e5df17061c3870e1d3070e20387
  | 7, 76 => 0xed0098341f1170e683984c1cd0730e5a9d5e1cba710203870e05308
  | 7, 77 => 0x3060e87561c3870e1c09d301c09d2ec43970e5cc070e1cc01341f138
  | 7, 78 => 0x681cc170e1c39d0e603a62ef809d2e1c4010e68d076e61687625de1a
  | 7, 79 => 0x3074d070e1c3875a5c4270e2038862680872e1c3970e5c3872e1c387
  | 7, 80 => 0xe1c3973420b870e06d072e74387681cc180e1d587025ce812e1c387
  | 7, 81 => 0x3a1cb830e5c3e50e5c3870e5cb870e1da010e1c3813ab439d3068387
  | 7, 82 => 0x1198e980e1c3870e1c3870e743870e1ceb53a5d69a2e5cc1d101c3b4
  | 7, 83 => 0x505c3b00e183876820b97561c39802603bc02283973b103e930bcc38
  | 7, 84 => 0xe770af0e043af309439a02283b470ec09d741daad021d418301c387
  | 7, 85 => 0xe5d8970e1c4180274b97341ce870e1cb87301cbc10e5c387305e21d
  | 7, 86 => 0x3060407021c4073a04387301cb9d2e1dc9d50203e614b43874ae4ead
  | 7, 87 => 0x2c83975a743970e1cc170ef8bb10f10c1d0e5cead3a1c187021da01
  | 7, 88 => 0x68743b40c0409d0e7531a345c3872e1c3c0801f4880e1dac40e20381
  | 7, 89 => 0xe1ce87600c3972e1da170e7439d74c851d5a0438730683a55060e9d
  | 7, 90 => 0x5a1ce8770a041d0e1c39d0e1cbc42f984375e1f2870e68387341f487
  | 7, 91 => 0xeb54180e1d2870e1cc030e1cc380ed4d182e1da872e612980ea0387
  | 7, 92 => 0x68044180e5c39734d12870e74b875e1c0873a2039a0e603873aa0c07
  | 7, 93 => 0xe60ea50e1c4074a1c3982e1f4182e1c398305f31a0e1c387021d581
  | 7, 94 => 0xe1c4400e1c397821c0980e5ce872e1c3b10674b970e1c3810e1c087
  | 7, 95 => 0x30943980e1c3870e1c3980e1839a50b43ad301c3870e60b9a0e04387
  | 7, 96 => 0xe753870e1c3874c752976874e970e1c4013ac03870e692e5cc74eb1
  | 7, 97 => 0xe60b9a0e1d69a4a200982e20387302200730283170e743b702b4387
  | 7, 98 => 0x3b303870e9839d0e74b874a5d8b50e60e810e1f4074c7438830d4087
  | 7, 99 => 0xe1c0a64a1ce870e1c39a0e1cb872f103977e057e60e1cc250e68397
  | 7, 100 => 0x2e5ce870e1c39d0e5c3873a945312eb43986a1cea60fa0c01501cc07
  | 7, 101 => 0x4ab56870e5c3873a1c39d30683980ec439d2e1c0810e603873a1c3cc
  | 7, 102 => 0xe5c39a0ef03870c5c3870e1da1d0e1ce980e5cc073ac43870e1d428
  | 7, 103 => 0x301ce870e622b7305c3983a1c39d0e743980e1c3b70e1c3870e68398
  | 7, 104 => 0xea25871060c2d0e1c398307439d3a1dc1d021df970e1c507021dc1d
  | 7, 105 => 0xe75a070e1ce870e28c180efce874c1e062301cd01141c3870e1c087
  | 7, 106 => 0x2e1cb870e743982e04e8702043870ea0e9d02d039d5a203980c1c39d
  | 7, 107 => 0xe60c070eb439d0e7439d061cc073068eb80ed4ec70e1cd070e1d303
  | 7, 108 => 0x3a1c3e10e1c39d4adc3870f043870ed439d0e043e30e1cc070f2ce97
  | 7, 109 => 0x2d0387060659a0e60e9d5ab59010e1c3873b000bb30e8d010e5d587
  | 7, 110 => 0xe743870e1cb983a1c3873a94d0769880872e983870e1c39d0384087
  | 7, 111 => 0xe60d1a0e1c39d0e04e874c1c387721c3980e1c5070e5cc01c21c387
  | 7, 112 => 0x681c0970e1c09d0e603870e983970e5cba8021c387681c3870e1c381
  | 7, 113 => 0xed22072e0731d0274e870e1cba5021cc070eb52970e603c45e94e88
  | 7, 114 => 0x2e1c3e25060b97341c0876a1c3b42e1c39a501d287301c3810e5ce87
  | 7, 115 => 0xe1cd074c1c3870e1ceb50e1c0870e1cb982e1cba5301c3810e1cb87
  | 7, 116 => 0xe1f09d3a1c3870e94e872e60b81cc1c3873a040e72e683873a1cc07
  | 7, 117 => 0x73a1c3872e603870e5c3e6021ce870e1c3870e04b870e1d6a5
  | 8, 0 => 0x2e68387341c3980e5cd18301c3873a60c172e1cb87301cc18301cd1d
  | 8, 1 => 0x3a1cd18341ce9d0e74e9d0e74e870e74c17341cd173a603970e5c397
  | 8, 2 => 0xe6839a34683980e1cc070e60d173a60d180e1cb872e1cd07301cb87
  | 8, 3 => 0x3a74c18301c3872e1cc07306839830683970e1cc07341cc070e1c387
  | 8, 4 => 0xe1c3872e60d1d3a1cd07341c39d2e5cc070e74b9d0e1cd180e1cb9a
  | 8, 5 => 0x301c398301c3870e743873a1cc070e74398301cc1d2e6039d0e1cd07
  | 8, 6 => 0xe1c39730603970e1cb980e74e98301cb9d301cc1d345ce9a3a1c39d
  | 8, 7 => 0xe743973a603973a60c1a3a1ce870e7439a307439d0e5c387345c39a
  | 8, 8 => 0x301cb870e60e873a1ce982e683873460e980e1ce9d0e5cc1a0e60387
  | 8, 9 => 0x3060e870e74e9d0e1c39d0e1cb98301ce870e1cb873460e97305ce9d
  | 8, 10 => 0x3a603872e74b872e1c39d3a1c387301c387301ce873a74b980e1c398
  | 8, 11 => 0xe1cc073060b970e5c39d3a1cc070e1c3870e1cb9a2e743970e1c387
  | 8, 12 => 0x3a74b970e60e972e1cd170e5c3983a1c3980e74d1a0e5cb9d2e1c39d
  | 8, 13 => 0xe5c3872e1c3872e5c3983a5c39a0e1cd1d341cb982e74b870e68b97
  | 8, 14 => 0xe743982e74d17301cb973a1c3872e1cb9d2e1c39d0e5c3980e1c398
  | 8, 15 => 0xe68b872e1c397345c3872e603870e1ce870e60e970e5c3870e5cb87
  | 8, 16 => 0x301cb9d2e60e9a2e1c39d0e603983a5c39d0e1cd070e5c39d0e5cb87
  | 8, 17 => 0x301c39d0e74d070e603870e5c3973a1cb873a1c3870e1c39d3a1c387
  | 8, 18 => 0xe1ce870e1ce872e5ce870e1ce870e68387341cb9d2e74c170e74e87
  | 8, 19 => 0xe743873a1c3870e5ce870e1ce870e1cb870e1c3980e5ce870e68387
  | 8, 20 => 0xe1c39d0e60c072e1c3982e1c398301c3870e74e9d3a1cb97
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1000003 zs symsG zs (hk 1000003 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 1000003 ys h symsG ys (hk 1000003 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 262 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 262 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1886 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1872 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1886 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928)))))) (range_split (range_split (range_split (range_split (range_split z6_944 (range_split z6_960 z6_976)) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 z6_1152)))) (range_split (range_split (range_split z6_1168 (range_split z6_1184 z6_1200)) (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 z6_1264))) (range_split (range_split (range_split z6_1280 z6_1296) (range_split z6_1312 z6_1328)) (range_split (range_split z6_1344 z6_1360) (range_split z6_1376 z6_1392))))) (range_split (range_split (range_split (range_split z6_1408 (range_split z6_1424 z6_1440)) (range_split (range_split z6_1456 z6_1472) (range_split z6_1488 z6_1504))) (range_split (range_split (range_split z6_1520 z6_1536) (range_split z6_1552 z6_1568)) (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632)))) (range_split (range_split (range_split z6_1648 (range_split z6_1664 z6_1680)) (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744))) (range_split (range_split (range_split z6_1760 z6_1776) (range_split z6_1792 z6_1808)) (range_split (range_split z6_1824 z6_1840) (range_split z6_1856 z6_1872)))))))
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
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2194 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 2192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2194 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)) (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360))))) (range_split (range_split (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488))) (range_split (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)) (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 (range_split z7_1616 z7_1632)))))) (range_split (range_split (range_split (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696)) (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760))) (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)) (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904))))) (range_split (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048)))) (range_split (range_split (range_split z7_2064 z7_2080) (range_split z7_2096 z7_2112)) (range_split (range_split z7_2128 z7_2144) (range_split z7_2160 (range_split z7_2176 z7_2192))))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 518 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 518 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 6 → Bool) : Bool := (6142932985684437504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131906__k11_aux

theorem PEqualNP.Outside.V_meta_131906__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142932985684437504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142932985684437504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131906__k11_aux.upper, PEqualNP.Outside.V_meta_131906__k11_aux.lower⟩
