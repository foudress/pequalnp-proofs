import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132871__k11_aux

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

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0x5555aa005555aa005555aa005555aa005555aa005555aa005555aa005555aa00
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x3333cc003333cc003333cc003333cc003333cc003333cc003333cc003333cc00
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x1111ee001111ee001111ee001111ee001111ee001111ee001111ee001111ee00
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf5f5aa00f5f5aa00f5f5aa00f5f5aa00f5f5aa00f5f5aa00f5f5aa00f5f5aa00
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5050000f5f5000005050000f5f5000005050000f5f5000005050000f5f50000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xc3c30000f3f30000c3c30000f3f30000c3c30000f3f30000c3c30000f3f30000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf3f3cc00f3f3cc00f3f3cc00f3f3cc00f3f3cc00f3f3cc00f3f3cc00f3f3cc00
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf1f1ee00f1f1ee00f1f1ee00f1f1ee00f1f1ee00f1f1ee00f1f1ee00f1f1ee00
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xc1c10000f1f10000c1c10000f1f10000c1c10000f1f10000c1c10000f1f10000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5050a00f5f5aa0005050a00f5f5aa0005050a00f5f5aa0005050a00f5f5aa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc3c3cc00f3f3cc00c3c3cc00f3f3cc00c3c3cc00f3f3cc00c3c3cc00f3f3cc00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xc1c1ce00f1f1ee00c1c1ce00f1f1ee00c1c1ce00f1f1ee00c1c1ce00f1f1ee00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(0, 16), (1, 9), (8, 9), (8, 24), (25, 9), (17, 16), (25, 24)]
def r1sG : List Nat := [0, 1, 8, 8, 25, 17, 25]
def r2sG : List Nat := [16, 9, 9, 24, 9, 16, 24]
def mpG : Nat := 0x7f
def pool6G : List Nat := [27595585359888]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc1720dbd
  | 3, 0 => 0xe0be1cc3da2724dfc1fdaca6c0299e3da148864587169f23
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000d010101c000c00000303808080a000200c0c0002020200
  | 0, 1 => 0x3030300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x153381331373156353431323
  | 4, 0, 0 => 0x1533
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4636e0fe543870
  | 0, 1 => 0x7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x43a6f162c5b496
  | 0, 1 => 0x7f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_26 : Lower dom_26 roots_26 goal_26 5 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_26

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 17, 21)] (by decide +kernel) (by decide +kernel) low_25

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 16), (4, 20), (5, 21), (17, 16), (17, 21), (52, 20), (53, 21), (32, 48), (49, 48), (52, 48)]
def r1sG : List Nat := [0, 4, 5, 17, 17, 52, 53, 32, 49, 52]
def r2sG : List Nat := [16, 20, 21, 16, 21, 20, 21, 48, 48, 48]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [58502639783952]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd81e049d6ebbf24d24b466ac05d790b9f0353f577ec0a57531db19e4b506e334757feec40760221
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc0000000330033c800c800c800cb0003000300030cc00cc000000033000000330000c0000000c000022002200220022
  | 0, 1 => 0x330000000000000c000c000c000e2000000220000c000c0000000011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2c404320b4324a424904324843407432404240643254432104
  | 5, 0, 0 => 0x32404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x21c1fdfa66f83789815c
  | 0, 1 => 0x36066558982a3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f1d876e03ff1d854
  | 0, 1 => 0x380e2454003ab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 16), (4, 20), (6, 22), (18, 16), (18, 22), (52, 20), (32, 48), (38, 54), (50, 48), (52, 48), (50, 54), (52, 54)]
def r1sG : List Nat := [0, 4, 6, 18, 18, 52, 32, 38, 50, 52, 50, 52]
def r2sG : List Nat := [16, 20, 22, 16, 22, 20, 48, 54, 48, 48, 54, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [55190968340496]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2f749e9e
  | 4, 0 => 0xf5222b96ee504f08d19745bbcc6fe539b2cf278f86e9c2f838366c1b359d7af42e6351430ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x220022002200235401540000000280000002800005000500050005000000000aa00ab54000001540002800280020002044004400440044
  | 0, 1 => 0x2800280028002c40000004400000000aa000000ab54000000000002800280000000055005500440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x620d4624c4640b42a404249046240482404624746250424034
  | 5, 0, 0 => 0x62404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa63fe0a20aa601ff38aa459c
  | 0, 1 => 0x5595180c7f20aa0ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36bfc0cb6cb603ffffc94c94
  | 0, 1 => 0x349c94000fc0c80fd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

def isoMv_30 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_30

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 16), (4, 20), (5, 21), (6, 22), (7, 23), (17, 16), (18, 16), (17, 21), (18, 22), (19, 23), (52, 20), (53, 21), (32, 48), (38, 54), (39, 55), (49, 48), (50, 48), (52, 48), (50, 54), (51, 55), (52, 54), (53, 55)]
def r1sG : List Nat := [0, 4, 5, 6, 7, 17, 18, 17, 18, 19, 52, 53, 32, 38, 39, 49, 50, 52, 50, 51, 52, 53]
def r2sG : List Nat := [16, 20, 21, 22, 23, 16, 16, 21, 22, 23, 20, 21, 48, 54, 55, 48, 48, 48, 54, 55, 54, 55]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [56294791712784]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 3
  | 5 => 47
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7e238d0a4cc975de14fd7865
  | 5, 0 => 0xd18f9ef8d1756b53c9741f9abfb70f65be053fada542467ea52812d9a26e0e1aa0dd3c669fcf2ae39ceb4dcc92cf3c2791a822218e6426ae8d271181879f771986d073207e2a8e3b7be66a8f5f214d135e8dfc2a595aa6a74c040eaf4605b4554578ba8f43c190a940aeeb7b40952ec23e506641367929d4291eadd5225f19f81fd54fb919b85bdb19a9975a18dae4161774382f156d8568155351c314381136130f2e17111a234f0bee6b3e09b478de099a45390965cd9b077d1a24
  | 6, 0 => 0xbef1a836ba2e045497e340d89661eed3959f1d2c8c2a344e82092a6e67d0cec255bbd1f454055a6827b801ee236d2b7b2352f7d61249c6e80893e0840322b61c
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f0cc00cc00fc00fccc00ff00cc00ffaa00aa00aa00aaff00ff00000000f0000000f00000cc00cc00cc00ccaa00ff00aa00ff
  | 0, 1 => 0xff00ff000f000f0f000f000f000fff0000000000000000ff000000fffa00aa00fa00aafa00fa00aa00aaf000f000000000ff000000ff0000
  | 0, 2 => 0xff00ff00f000f00f0000000f0000f000ff00f000ff05000500050005f000000000000000000000ff00fffa00fa00fa00faff00f000000000
  | 0, 3 => 0xfa000000fa00000000ff00ff00ff00000000f000f0ff00ff00ff00000f00ff000f00ff0f000f00ff00fffa00fa00000000ff00ff000000ff
  | 0, 4 => 0xff00f000ff00f000000000ff0000f000f000f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x20718440c214440c20404
  | 5, 0, 0 => 0xc8541114320705452111c1494320b1c152024c1114808111250c8441394344704c50c81c1014308110c54081c1114f20110e520d044394d1c110c50c82c205482872415
  | 5, 0, 1 => 0xc844205481c111d520d4470548342044570d1c1114320111b50c8287054320714452111c905481c111a520908111484591c156081c1115720904450c804459481d30445
  | 5, 0, 2 => 0x824110e51c904431431c510c50e208111581c110c520110e49470443125207044854304438c50d5044314322004450c87c705431c100c53c81c111481c111e5
  | 6, 0, 0 => 0xe220704460c834704460032111c150c81c110e6003202044500834704450c81c9044670320704460c81c111260081c904450081c1112500320110e50031c110c50c81c110c60c81c204465c32070446
  | 7, 0, 0 => 0x32070445
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc9b078d635e35cd7e8cab4fff00320c00358d628fabf
  | 0, 1 => 0xffff84d93e1fe30000701feb3ad3aeeb4c9b003f8fe0
  | 0, 2 => 0xfff078d83e0c9f07c51141c83000003ffebbafbfec00
  | 0, 3 => 0xea3a80073ff00007bfffe037cffcd93ffebb003ffc1f
  | 0, 4 => 0x3feffe000f8326c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf1be7bc6f9ef18c6284a94ffc003c6f9ef18c6284a94
  | 0, 1 => 0xffc18439061ffc00000000f1be7bc6a94f18003fffff
  | 0, 2 => 0xfffe7839061f1be7839061f1800000ffff1be7bff000
  | 0, 3 => 0xf1be7800fff003e7bfffff0e418439ffff18003ff000
  | 0, 4 => 0x3fffff003fffc6f9e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 5 => 49
  | 6 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff0a2cc1f7d9c7c4f6c914d9ec1dbcf6e7878000e2a8d418d4f725afcbb06a99c96c46edc05e1876bff75e0fbfb4eddebea43af3aa83fa32a9f6f27ea5e2e6eba3bd1d109cf67c509ab258a495618d2e936795649256e2798f1cbef18f028b4c8e0c0c068df1d8618beca45087d2842982cb60427e36a1b879ebcb4579d197a0688ac3ec5b852baf573a553c57202197567cb6dc53c7ca6a288066f32866334e277a71f02632d880232f9b7d231567d8231174ec0392d44e014eb0a201017752003dfdb7
  | 6, 0 => 0xfc6186b5fab4a6aef7570b67f150752eede69525d9b010acd8f9f269d1cd36f1bf98b147aaf62263a5e2e6eba5a556eda3f876e6963660d16e21827544608fe23ed527902932dee32659db2811927a611081c7760ed4e76f003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc8100c41000e100061000a10000001c41010e10100000061010a101c8101411018410184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2117c54ba382cba97546854765432100
  | 5, 1 => 0x83e06e721138dd96b
  | 6, 0 => 0x66696999996966696999666
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 47 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 47 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 16), (1, 9), (4, 20), (5, 13), (5, 21), (8, 9), (8, 24), (25, 9), (12, 13), (12, 28), (45, 13), (17, 16), (17, 21), (52, 20), (53, 21), (25, 24), (25, 29), (60, 28), (61, 29), (32, 48), (33, 41), (40, 41), (40, 56), (45, 41), (57, 41), (49, 48), (52, 48), (57, 56), (60, 56)]
def r1sG : List Nat := [0, 1, 4, 5, 5, 8, 8, 25, 12, 12, 45, 17, 17, 52, 53, 25, 25, 60, 61, 32, 33, 40, 40, 45, 57, 49, 52, 57, 60]
def r2sG : List Nat := [16, 9, 20, 13, 21, 9, 24, 9, 13, 28, 13, 16, 21, 20, 21, 24, 29, 28, 29, 48, 41, 41, 56, 41, 41, 48, 48, 56, 56]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [67333226762256]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 42
  | 5 => 248
  | 6 => 181
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd088466f5ea5424f478de12f3860d23f20e06ebefaaddd5ec826ed5e98767a4e418807be094b5fae040fe43e026ede5dc544328d62bf1e5ce9b7c3fc331a4ef9a5d2f9294421a0a8765459d870694e585680839747577716fae447660f1c62a604464e45fb7bd0052fc3fba50d3ebea4b38026740c54b423f3c746e2cfa236d2b812760287bc9b61d1f63661bd7dd4e1abf46eb1a60963314d777060e8318380768ac3e0564a198
  | 5, 0 => 0x3d645c853d5e5b913c9d8fd83bea28ae3bb0bb333b520a7b39e749e938e83da237259f033370a59433679f6231ed082a2f78dfcd2dd56fe22d76bf2a2d75a4bc2c89a3582b7c76642af06305288d39ef281d1a562459b3dd2175b3462117028e2080d7681d737b7d1d1fc3c61ca8e4481c8911a11b5d1a511ad106f21aa823d418ba632d18a1574217bbe0f915b64ad215369f42147a7c8012a75a5810c8f0141062ed680e47204e0e1f18990db01a610c14781e0b4521f90abb3b420aa9e3ee0a105bd40957b60107dab2010768ac3e0703d1240627e745051f61800517432f047c1ab2041d69fa02e7937f0186dbfb0182928b0180eac0015338f000262cec
  | 5, 1 => 0x870694e5849f463d8485e9ff84546dd482c46d6d810934e37f81ee867eb19c467da410c57c1b39f177f9e903776139f47746a4627664b0d17517cdda740eaaf070fddbb06fb0ef5f6f24dc006cbbb0a869c82ac3685fece3659d345964716bc86432937d63fc49d963e6aac463457478618636ce611edcc45ff5aacb5f5e0a1759fe28e9596b183d58f7494a5898989257395e095552437f531e204852949776518d6409511c208950dbf8d04d399b264d0a418b4b61ddbb4a7c39b047e740a946c7404146688f8945e2636d45a0ae9d45816c3d42cf7a7a4270c9c24265108f4243671b3fb019483fab61433f00cc063ed311113ea21b4e3e676c4a3e46fdb2
  | 5, 2 => 0xc42c1df7c3a00a98c2cce36ec26e32b6c240d00fc124a9eec087182cbfe8f0ffbf0432a7bcb4e44bb9e4b2ddb862b6a0b1fc14eeb170018fb1543cf4b153f9fcb02845a4afc994ecadf895f4ade646d5ad99e53cad783bc8ad6c8295ac870c4cab7def33a9df8752a9a98d54a71efd5ba6ef331ea6e58fe0a6597c81a5106563a4ea823fa2e52337a25464d3a144ef18a00122a09fa271e89e475f629cd1aaf79bb63dcc9ba60e37990a448f987e313097be780597b2bed293efc991909fb8be8f4b6ac38db2b16d8d84afad8d3e70638caa87f38c4c5e3a8c1e74948b6269de8ab7d4a18a88aac08a7c6c018a5923e989e1dccb89b4fda3885498738765459d
  | 5, 3 => 0xf8dbcce7f71871dff5ad639df56095eff4f0202bf4bc1a41f3bdbb75f20e06ebef2cf1daec9530f8ec78ddf4eb2972e0e87e3a1ae8755efae816ae42e6adbb8ce5b26741e55fcd53e4c2b443e4166ccce2f26a2fe24857b5e1ecd950e16258e6e0f29eb6dfa6d22cde47d385dc544328db463241d7a5745dd73bf515d7069fc8d6848165d63b217bd3d976c4d3870d95d33f8bacd2b01556d254eeccd1bc72e2d1968f89d168bb2bd0d20906d03cf29acd37041acd167fabccea6396ccbb0b7bcbce8510cba47410c9a567f0c894e535c8584c03c6caa6e2c4a64b39c4440b20
  | 6, 0 => 0x64c593d561c1332d5ee01e1c5c2c0a365b9ff6d75a03f5eb595dcf5f559928b0546d31604d41b2eb4c65983e4c0c82974c076f6a4c06e786470002204637ada745e6331445a0ae9d449839e444460e5c4441741443e2c35c43bf601d43bc545e438ca30642e5c3df428713274149bbcb390efd913848117736c3349834d6177a3370a59432624a782f78dfcd2f6d269a2f0e75e22efcc05d2eeccc6e2ec86fcd2c9b71eb2c0bb75d2baa31592957a377256e45e723b7f5d72329fa6321232dd12001ca001a7ed535193308ab15d43e8b136346e810b83c470f85a7b30e75550c0e1f18990b696a0e09c929190573aab804c36f20023e0b87018aaa500182928b
  | 6, 1 => 0xbe0ae1a1b79a6cebb70e598cb67a6c83b61bbbcbb4e69fc1b4d8ae86b0ed7073b0dc451daf7648c1aeea3562ae1a988cad8e852dac092051abd57362ab5134f3a9550c6ba3b1d4eba323d1d6a15495c9a02439fb9ed5c8239dfda2479cd1aaf79aa1fb479a15e7e89930719f9816f00697d4c16a97d046989734d2d79480bef1928b072690b5a53b8f735cf98caa87f38b84ec7a8b7f2d76857113ac84c6062c845c24257f6599de7f346c797d0dd7437c198fe07be157c17bdf91897b80e0d17b4631cd7aa3c063788d0285776139f4740eaaf0709cc63270235e056ed843656cb46a0c6c6881536b3e973e69393e0e6921a5eb6877815a674d25b664fbdfd9
  | 6, 2 => 0xff343c92fdf10938fd3c3506fc3f9204fc32b63ff71871dff6b9c127f68c5e80f66afed4f4cb49d7f4a6a8c5f3ab496ff21735f1f1258005f0f73589f09884d1efef21a6eedada71ee343dd0ed448ad2ebdda1e5eb0c2bfdeaf3f0adeaadceb4e7ad1545e72101e6e7146636e702f0b4e68852d7e4f948cde3cdf8a1e3c1d732e23bf65ce1c2782ee0d29abddda09adcdb02d8fad857ce59d7d2d833d614e71ed51ec44dd1673e23d0da2292d0ce8f14d024fb53cd133ccac5ba9f02c4440b20c3e55a68c208d707c164af82c0e48d2fc047a1b7
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2dda09adccd7c0010c7ac3e4dc50133acc2be4c71b9bca21db0ed7073a323d1d6788d0285782e51cd6921a5eb6888f6dc653667d8390efd9130ead9672f8f29321c168bed1944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c080c0c0c083333000033330000c0c0c0c0c0c0c0c1111113311111133cccccccc000000022222200222222000c0c0c0c0c0c0c0c000333300003333
  | 0, 1 => 0xc8c8c0c0c8c8c0c3030303330303033c4c4c4c4c4c4c4c70303030000000008800880088008800000000033333333cccc8800cccc8803232000032320000
  | 0, 2 => 0xcccc880000000003030200030302000c0c08080c0c0808222200002222000000000000cccccc03333332200000000c8c88800c8c88800303030003030300
  | 0, 3 => 0xcc00cc00cc00cc011112222111122224444cccc4444cccf3333333000000338888888888888888000113300001133cccccc0000000003030300030303000
  | 0, 4 => 0xcccc8888cccc888b0303030313131314444440044444403333331133333311cccc888800000002222202022222020c0c0c0cc000000ce222111122221111
  | 0, 5 => 0x880000008b333330033333300cc44cc44cc44cc47333330033223300cc008800cc0088000000033000000330088008800880089111111111111111
  | 0, 6 => 0xcccccccc8888888b3003300000033000000cc000000cc0220033002200330000000000cccc888b33333333333330000cc00cc00cc00cf322330033223300
  | 0, 7 => 0x444400004447311330033113300888888cc888888cf322332233223322cccc0000cc0000032003200320032008888888888888803030333330303333
  | 0, 8 => 0x8888888088888883232323032323230cc00cc0088008801111000011110000cccccc88cccccc8b322000033220000ccc8cc00ccc8cc02222333322223333
  | 0, 9 => 0xc8c8c800c8c8c800033003300220022cc04cc04cc04cc07333333322222200ccc00000ccc00003333303033333030c0c0c0c0c0c0cccf000330030003300
  | 0, 10 => 0xcc00cc00cc44cc473333333000003030c0c08080c0c080b333333333330000000088880000888b030313130303131ccccccc0ccccccc3333333301010101
  | 0, 11 => 0xcccccccc00004444011003300110033cccccc0088888803333333333003300c8c8c8c8c8c8c8cb333111133331111cccccccc000c000f330333033303330
  | 0, 12 => 0x8888888888008800101010101010101cc00cc44cc00cc4733300223333002200cc008800cc00880320032003200328888888888880000000220000002200
  | 0, 13 => 0x44444447333333311111111cccc000088880000000000000330033000c000c000c000c0000000000033338880888088808883333333322220000
  | 0, 14 => 0x4400440044004730033333300333300000c0c00000c0f332333233323332cccccccccccc888b333333333223322cccccccc0000cccf333323233333232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x624b1440618a824121461440c14113424182824061888540618110406247854061870240c3460b4061420040c1420a406244054061838240618284406080804
  | 4, 0, 1 => 0x6601004067c29e40c146024062429d4125c2944381871b40a0800a40614a1a4061410040c1410a406182014321410040c1460440624a0140618c0442e182824
  | 4, 0, 2 => 0x461828241214a0a43218284406242a24061810140a3010040c8429b4067c2a040618b02438182824
  | 5, 0, 0 => 0x3e1540014a7030536a941ac0c14da8006182844061840516a24b860a6d41865654da860a30daa50614da900a1829b52294305182d42a33e14d805069cf8528a0c31f4c6d41863e152a83481829b5
  | 5, 0, 1 => 0x3218f8504a0c30b5005430518a18a836c14d8050c1461b6aa9cf852829418536d002863e14db35640c30504a0c31f1c6d41865a14da830c54db15061980504a0c30536bd41ae0c1422830cb54015
  | 5, 0, 2 => 0x5c1461b00a0c30550d541863605aa85186c03556e0c30504a18f8d186d41ad0a6c02865a14d8a5321829b04a717060a6d41ae306c02830c7cd9055c6430550a0c30550a94186360552830c3c28b5
  | 5, 0, 3 => 0xc1461416a0d73b0a6d41863e6142837414d80506ac29b00a19585362957230c14da830c7c2b950c7dc0c36a0c305360941a73e202a863e14d93506b830550a0c485360144860a6c52830ca00b15
  | 5, 0, 4 => 0x614d8200a1829b042941861c6d52830cc029b5067c2947ea0d705500157060aa05285362c00a506b8d8100a0c33e0aa141863e15ea833e14100506154006aa18f85042941867814128336040355
  | 5, 0, 5 => 0x6b830e36a1828c36a541b00a6c02866014d8a50a6d88014a0cf9536014186282c0a838618282506ba10536a0c3410a6d41860b005a835c9c294506b83054aa0d7060e6d4fb8186c02834e182825
  | 5, 0, 6 => 0x618f858ea0c30550a5418636054aa30c7c2a854e7c28c28a0d70636414c9f0a6c02ae32182825061600b00a0c3460a0941861a145a830c1412a5071429b00a00c860a0901860a2e229f0a314005
  | 5, 0, 7 => 0x182821480d7060ae541863e6012830c7e49b5121828c36a0c2c8360141a73e500a8348182a855c1829b26a497060a6d41860a0802835c18282506182bd54a19685186d419f5004028006182824
  | 5, 0, 8 => 0x980c30504a0d7062a6d41ae9614da830c141045061968550a0c318360941865a6c0a835c182bd506b828200a0c4862c6d53a33e14a2ae0c1410a5321829b54a0e5090a6d41ae0c61428006141004
  | 5, 0, 9 => 0xa018f8536a18f8d18a141890a6ca2830d3c29b506b42a800a19685502941860a6e72830c14daa50c1461b04a0c34d0a6d41890c1542831218d8155c1828c50a1461b1601431f0a301286561461b5
  | 5, 0, 10 => 0x614d8054a1829b5429418516a00286601461b50c145a814a0d7065005419b16040285186d8805067c2c0a6a0c31fa46d41863e080a830ce82a85074430504a0c32b0aa14186566c0aa30c14d8b5
  | 5, 0, 11 => 0x61980550a0c3303605418550c402860aa188a5066c0b100a0c33e0a6d41863e5542860a6da8a50618f8508a0d7060b1d51860a6d8a834e14a0b5061828250a0c31b040557190a6c02a30cac29b5
  | 5, 0, 12 => 0x61ac0504a0cf9836014c863e1542835c18c025069c29462a0c3570a6d40030c6012030d142a85061829b34b5831f0a6d41863e6eaad406182825061828b3aa0c305361141a75614a2835c14d805
  | 5, 0, 13 => 0x62430504ab8305180941a73e54a2800c146024be18f8536a0c3053779570536005283ba1829b5b80c30504a0c486b61541ca0c141283121829450a6c03514a0ed1f0b116c863e14da9c0c7c29b5
  | 5, 0, 14 => 0x61ad8504a0c3650a6d41860a08a283b6145805079030536a0c29416014305282c52830c14de3506182a216a0c305378941860b845a830caed855000c4852880c29b018141a76014a2830cac2945
  | 5, 0, 15 => 0x618a9b16a0cf8550014186306d52835c1810150cb428c50a0d39f0a7541860a2f328006181014
  | 6, 0, 0 => 0x61829b16018003121829b500b8305186d41a70c7ca9b6b80d7060a6d81ae941829b60618f880a6d81ae0d6029b6000c32d0a6d431f0a30da86000d706306d6a035c1829b6069c30536c59b830d1429b6640c31f0a6d80034e7c2945
  | 6, 0, 1 => 0xc30536094186967c29b6000d7060aa140030a6c5805001829b162941ae0c7c2826000d706360541863e14de966e0cf85360181ae0d6c29b6000c31f0a0941ae0c14d946d00c31f0a6d81863e14de760618f8f0a6d81863e6d4016
  | 6, 0, 2 => 0xc7c28c365180030cc029b50618f8537ad81865a7c2a86000c29b620140060a6d88a50618f8537a981c30c7c29b6072831f0aa181bc3e14d8060cf0f8536298186b07c2a86069c31f0a6daa030c7c2a8606b8305360981860a6d8806
  | 6, 0, 3 => 0x61b69f0a6d80030c7d40150618fdb0aa181863e14a2860618f9b280581860a6c5a860618f85806d97190c7c29b60618f8536a999035c1829b6069cf85360181865a14da860018f8518a153863e14d8a60618f8537b1ae030c7c2a86
  | 6, 0, 4 => 0x6b833c0a6d819f0a6c0536000cf85360140035c18282500001860a092a030c14d8b607c031f0a6d81860a6d4316067c2c0360181863e3429b60618f8537bdb7030c7c2a860618f85360181863e14dc460618f85374d9b835c1829b6
  | 6, 0, 5 => 0x67dc05360181ca0c14db16070d7060a6d80030cb42a85007c29b002978830c7c29b6a80c30536c581ae4e1829b6001828c362d41da0c7c29b60618fb80a6d81863e14dbf60c7c29b002981ca0c14d8b606b8f85360197063e14d8a6
  | 6, 0, 6 => 0x61829b28c58186b6e829b60618f8536a193863e1461b606b830536a9b8833e14d80600b8c860a6d40030c14daa5000c30516a140030c6c5815001828c36c541d10c7c29b60cf0f85186d9b830c7c2a86061ad85362d81860a6ca0b6
  | 6, 0, 7 => 0x619805365181a70c7c2a86069c31f3605819f0a6d40060c7c29b50298186e87c29b606b8305360180035c1829b5061829b00d580030c154315000c31b02c54186787c2a860619e1f36058186b614db16e60c31f0a6db9030c7c29b6
  | 6, 0, 8 => 0x728f85360180030d6c28b50760f85360180030c14a0b50c7c28c360181863e14d9d65c18f85186d9b830c14d8b6a80cf85360181865a7c29b6000d7053601402e0c14d8a54e8c31f0a6d81ae0c7cc1b6069cf85365180030a6c0355
  | 6, 0, 9 => 0x618f85360981863e342a86dc0c31f0a6d81863e1540060618f9b020181ae0c7c2a860618f85511181ae0c7cd8166e0c30536c581d15c1829b6000c31f0aa14186767c29b60618f8537d5801f0a30d8050618f853651ae033e14d806
  | 6, 0, 10 => 0xcf85500140063e1540a5000cf9b02014186847c29b6069c31fb61581863e14df76067ed85360181a70c7c2946000c30536a5419f0a6ca0060c7c29b282981a70c14d8b606b830536a181863e14da260618f8537858186ec7c29b6
  | 6, 0, 11 => 0x1f63e14d806076831f0aa18186607c29b60618f85379981a70cac29b6
  | 7, 0, 0 => 0xb80c31f0a6d81ca0c7c29b6061ac1f0a6daa030c7c29b6000d7060a6d41863e14da86000cf85360140063e14d8a50618f85360181ae0c7c29b6000c31f0a6d41a70c7c29b6000c30536c54186787c29b6000c305362d5b830c7c29b6
  | 7, 0, 1 => 0x30c7c2a85000c31f360541863f6c29b60618f85365180063e1461b5
  | 8, 0, 0 => 0x30c7c29b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa43338c7c1fe20290cce3947a237ffff32002e1772016f331c60f8077f
  | 0, 1 => 0xfc3ffce52799c7e9dccefb48664004c2c24000066ffff0ff901f07f880
  | 0, 2 => 0xfc332005219900290cc830b05d880000cdf07fd99003f0ff900b6198e0
  | 0, 3 => 0xcf3c3f05248906a9f44effffe641f5caee4d01e00dfffccc8014866700
  | 0, 4 => 0xfcbfe4d52199df68c446c1fefffe5fcb32002e17726293cc83eb6ddbe5
  | 0, 5 => 0x8000d7f9fff83bdf4fcbfe7ffe0cc3c2400060007c420b03546a2365
  | 0, 6 => 0xffffe4d67981d801c00ec09e587e0000cc4d7fffff80c30f03fbe7dfe0
  | 0, 7 => 0x3401b2f79e9f8173bb93fbf7dffaf83f040661e1e0172bb9014fe677f
  | 0, 8 => 0x5c2ee4c7e1ffe733cf09014022000ffbfffd6c1f6203fcfffc0bfddfff
  | 0, 9 => 0xfc3ffc01861e06b3df0fc3ffffc80e83f0407e1ffe7290cceff0e60760
  | 0, 10 => 0xcf3c3f2fff9918d6233105ffffc80048020d53b99df7fcffff9ffe6461
  | 0, 11 => 0xfff33b29060807ffcff901fffe7e0fcbffcf7dbfef97ffcf807de7e7fc
  | 0, 12 => 0x5cae24001a001873df0fcbf17f89a3083c0d1841e07972bb9000800400
  | 0, 13 => 0x1b2fff99d97e0ff100000181f10c0c0180000dfd30b8931ffffc80
  | 0, 14 => 0x2041002e7fe1ffc0f000c7ff7fffeffffe4d7fffffebffccefff97ff9e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3bb8e793fe95400eee39e4aaa45ffc000006d556ebff111c61b005aa
  | 0, 1 => 0x3bb8e001ddc73c9ffeba00000000da82d5001fffffffffffe0077214
  | 0, 2 => 0xffc0000001ddc7000eee380055010003ffffffe0000036eef7dff888e3
  | 0, 3 => 0xcfbc3f57feabfbfff55fdfff800000daaadd00000003ff00000007771c
  | 0, 4 => 0xfffffff801ffd77c95548bfffffffffc00000015546000000000055010
  | 0, 5 => 0x7ffffffffff5fdffffd7facfbc3f500000000000a021e4aaa45
  | 0, 6 => 0xffeaadd67c016a83600b541b505aa003fffffffffffcc10f02b9f7d7fa
  | 0, 7 => 0x7ffebfbc36aab759f7d7faf27c12006dc1ea836aab741b777be
  | 0, 8 => 0xdaaadd06dddefb3ea0b55e4aaa45fffffffe11f49433efeffc1b555ba
  | 0, 9 => 0xdbbbdf18214043fff1fd7ffd55bac23f92a793ffd7400eef7c1b707aa
  | 0, 10 => 0xcfbd7f7ffe0028bff111c7ffffa550d802d5001ddc73fffffffff88841
  | 0, 11 => 0xffc00001820a017ffaab75fff87ea0dbbbdf793fe957ff010039f7f7fe
  | 0, 12 => 0xda82d5792221073ef0fd5e4ffa553043c0a8001c05036aa0201b005aa
  | 0, 13 => 0x15522ffeaa917c9aa02000078153040400800016a836aab75ffd5010
  | 0, 14 => 0x3041402e7de1fa836001459f7f7fefffffffffff5febff00b55fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 120 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 120 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 120 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 120 then wireAt i else 0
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
  | 4 => 39
  | 5 => 252
  | 6 => 259
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff74063bfd11f4a3e5a59539e2f26a2fdfe24d8bdf1e38bfde1a5e45d1be0649ccea6396c66b78fdb9fa956a8cd1fe61740eaaf06e5ce90d68b8bed1611edcc460df1e035f44e6585a539f235377fc8951cf4f8a508419eb4eb1d75f4c83e42742feab5442055c2b35d432af352ffbce3482114d3094dced2d91811727c2b72025b140392354a14921f34704123e0ded0803655d0505f0e002a0a5ef
  | 5, 0 => 0x3a63ed503a528a443a053c9839f0ba263957224336ff55bb36fb77fa35b56025351e4ed635133482324fbdff320fd8ac30ead96730643156301cfa452fb5a0612f7217c02f6d269a2f349eed2f298d022eeccc6e2baa31592a2f97ce29a420df285a20862657b8b62594ed48255aeae32312171622845abc2154618320e112ab1cc1130e1c2114cf1c168bed1bfcfe421af923c81a7ed535196fc93f193308ab172fcd9a1531311d11defc60113c21b710dd70ff10c09fce10a372a810542b000d64d7280ab5ce1e09c92919098448750960129e08b46d5107fcdf9a074cc75505939f65050d8bc2034a3e80025fb025025b802001904c380076dd01006bdb7e
  | 5, 1 => 0x7d3ec9447c70f6647be4e305788d0285782e51cd7737c65475a04e8d74b91d2273d30eba73388c6772b2f832720ec1517160d6d06db29a366d73a2706ce67d4d6cc520e56c63bd716c2f9d496a70469a6a32696766ad7399662b1f426621603a65aa1583653667d863fe7eae63c33ded63993af0629005bc61c1332d603366cc5ed1f6b85d9b48db5b3a4bcf5a040b8d59b4cf7157f6541e55d2342e5558c17b5507004654f392c752fa22df521705a9516e14ad51023bbc50679c775042a0434dcd8a874c076f6a477d02e94520c21944e22ae04441741443039db142f70c72426b12b741fba8d241e4b66340fdbce54018706b3e2057ad3d06ba2c3c52cbbe
  | 5, 2 => 0xca06cb65c538e03ac4ddeaebc480cbb4c4221afcc3e55a68c35220f9c32b28cbc1e21f57c047a1b7bfaef2a8bd38c873bc371069bbfaae96b9ee231ab73c29ccb5b7f731b4e9ced8b2b1d796b12a3107b0ed7073af7648c1ae95cdc0ae6eba7bad0dd1ddacf1070aac64c932ab225252aa41410aa5978454a5875ef1a519d5a0a50cae9ea4353d8fa2626c99a048092f9dfda2479dbde3869db7f1b39d44ad599c23abdb9bd7e2229af68cbc9aa1fb479a69739a98e0db98973264a696c0a4d595646c7b91581409908fbf909056c20c8fddbf328f52eadb8eae150d8d676e348b84ec7a8962a9aa86223f42841f0ebf8369f9777fdd70d77e4549697d578943
  | 5, 3 => 0xffdad9cbffaad520ff50bfabff2ffe68fde5870afdb7f518fd20e9b8fc87ad2cfb7fdd86fb19ee34f92b2245f89089aef75ea2e8f6d95aedf6b9c127f68c5e80f4ba5e77f48bc524f2b06126f15e3fc4f1258005f09bc323ee30414eede92845ed710b64ec24d236eb068c51eacac228ea6daf8eea23eccee3e339b9e3c1d732e335c3d3e28d6eb0e28a556ee0d29abddddc13acdc89f24adb91af21db76c687d9dc290dd9b23865d89cbdead86beb13d7d2d833d5996214d5323613d51ec44dd456729cd4063ec3d17c9aa3d10a0a73d045f5a7cef8129acef1bd08cdcd228ecdb92136cd7c0010cc5eff4bcaf58248
  | 6, 0 => 0x36487f01358d480d3537f899345536ba343d686b3426683c33054d3b327c7d04327939dc31a0703c30ead9672ff1d6852f8f29322e2278742d46cbe42d3836de2d299f7e2c3cc1332b03e4a92962e93a28f2ca8b28938e01285a2086270d52a326fbef9726460bbe25a9ce35241d2fd822023a5521bc99d51fa5db851f691af11eb93dff1da82f8a1c168bed1bde04401acbddc71a81b71a195f74301944d73e1886e88918558c0a16d8fd21163e719b14afa1aa145db8a3124c7d47121598db120450361135381f0ef334200e5b60260dfdc6d60b8b0e640afefb05094556be08f8b39005cb228a05304ddc052795b203b5e5e901fcf0900112603d0030e67c
  | 6, 1 => 0x79847ba0782e51cd77e3282076ade485747577fd744bcd4e7445d9ac71fd1459704f405f6e66862c6d989c7d6b5f37666a00ee966888f6dc67f910586711cf2a66c80b756685bbcb6682e662653667d8648c8d735f542ded5f3e9b105e540abd59e07bb956955d3e5684e2c654a275ab524699ac523d81b051b16e5150cbf808506ca3404e47719d4e2ffb6d4e2f9c214d74c1dd4b7b5c0b4b29f2c94a751f1f4a6a4d96499f19ae494068f648cb8ba9489a46fa473ecbde46ad70e045ab9a48449fb97144099ede437d8b7f433ec29143008fa741fba8d241b06599412fc6e540bda86c40a3b3863daba10f3bf7aa8e3b801f05399ca66b393df5b337bbfe18
  | 6, 2 => 0xc50133acc2be4c71c2a4578bc1ca31ebc13e1e8cbfd6be93bfbe005bbe12207eba1d8ec7b9bca21db750cc4db6ac893fb4d3ee5bb479dde1b2b79cd3b27f1410b1b6a2f1b12a3107b0b46aecacf1070aa7305970a6e0c42ea6821376a5e25b97a4d17b18a3491945a05639b79ff788ff9fbd8aa89f9677639e8e17399ad404d699574d219852f4fe9744333993f13410938a29819360afdc92bc0a0791ef97289132a1138f6e5e9c8ef5cb2c8e8ba3f68e72be008e58c91a8cff9f0a8cba4ab68c7e9ded8b14505d88fa7fb3856ec4e7837ea78481ff879c818a6f76817645f381357f027e8c62627dffc10e7d1812c87c5e53997a1ea62279bff56a799e7086
  | 6, 3 => 0xfbdcfa7dfbcfc1b9fb7e49c5fb534a36fb439ac1fb2e9981fa1ee6a6f908b37af62dadc8f5453742f34c98b7f34116fef2500e80f204cb47ee39b18bee30414eed28a316eb4d7ffee8865fd0e822043fe708ad03e6a9fc4be6804f56e66f4d47e5537acfe335c3d3e2065f60e054aec2e02f146adff5a6efdff51e1cdf41321cdea8d90cde61866edaa42842d8d4ca31d8b6a7a5d7f91da1d7e10fc0d6cd5221d5fe33e3d5faf238d5cb093bd5b63666d5012384d3b21256d3798aa9d210ff83d1ac01dcd1191397cf421b2dcf0da3adcd7c0010cd5fc17accb48c12cc9e836fcc3269eecc003137c99fd69fc7d0788ec7ac3e4dc7a5af52c72d62cfc57e2f84
  | 6, 4 => 0xfffcab18fe48f749fde5870a
  | 7, 0 => 0xe8865fd0d3b21256cc9e836fc57e2f84c2a4578bb479dde1938a29818cff9f0a66c80b75433ec29136487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc2020032040800208810000810100108204000084000001081000021010000c204000384040062081000c910100014204000384080040080800061000000820000028404000000080085100000000040002840000200800000000000100204103248060064900b0085200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8421080000000008000000001002100400
  | 4, 1 => 0x18001
  | 5, 0 => 0x430e881e30610ef734ec62d06524a549507298a4
  | 5, 1 => 0x799c8442aa19ac63a4f5a3df340cc13914f2224d
  | 5, 2 => 0x35892818b6313011ca29a50c083de4311172b648
  | 5, 3 => 0x56724d01649d0841d19b44881d63339c86322d0
  | 5, 4 => 0x9d8168227640d55a9100b3aa84c508941b64a0d2
  | 5, 5 => 0xb51af7407663cf5a5185812c73d46129f24242c5
  | 5, 6 => 0x61a5423072296400a8b4c97430bc24258e92a604
  | 5, 7 => 0x610e43912f2b9251a2861b58c3a523654a5
  | 6, 0 => 0x214e749ec9320843a5363c1504d67121c8773087
  | 6, 1 => 0x212843a6ac9ece93c8899a48921ce721c89490e7
  | 6, 2 => 0x21ce7392c929887211244d3692109426d314bdc4
  | 6, 3 => 0x6a5e7390e72108449e5524e0739d844c9294d671
  | 6, 4 => 0xa308421d29566113a8e3390e92a12939c8469887
  | 6, 5 => 0x21d34da48442529b1c8839d2749884a91ee3a484
  | 6, 6 => 0x3a532390e92488421ce46a5244a5293d4ef39c89
  | 6, 7 => 0x791c739da424489210892c0e77b947b112439cc8
  | 6, 8 => 0x2527
  | 7, 0 => 0x739129390e4490e9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 248 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240))))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 181 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 181 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 16), (2, 10), (4, 20), (6, 14), (6, 22), (8, 10), (8, 24), (26, 10), (12, 14), (12, 28), (18, 16), (18, 22), (52, 20), (26, 24), (26, 30), (60, 28), (32, 48), (34, 42), (38, 46), (38, 54), (40, 42), (40, 56), (58, 42), (44, 46), (50, 48), (52, 48), (50, 54), (52, 54), (58, 56), (60, 56), (58, 62), (60, 62)]
def r1sG : List Nat := [0, 2, 4, 6, 6, 8, 8, 26, 12, 12, 18, 18, 52, 26, 26, 60, 32, 34, 38, 38, 40, 40, 58, 44, 50, 52, 50, 52, 58, 60, 58, 60]
def r2sG : List Nat := [16, 10, 20, 14, 22, 10, 24, 10, 14, 28, 16, 22, 20, 24, 30, 28, 48, 42, 46, 54, 42, 56, 42, 46, 48, 48, 54, 54, 56, 56, 62, 62]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [13444255715338]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 160
  | 5 => 513
  | 6 => 244
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa0711b4d
  | 3, 0 => 0xdade0772d0bf6fe0b062e5b7866395607089ce2b61a32aaf34e8d6a22c58c6302aaa7c1924fa99e81bc3d89d
  | 4, 0 => 0x62b1989c61e2da9a61a32aaf609845505f7f57375f28f14a5a6e46f859d83f2e58e48eeb570508e05548ee7b5507d4a651e0bbf451aca17c51a307484e6892054c122d304a34575a49644a8147ff7c7a47f0bff246e9f7ea45d8de3441249968404de98637b3938536109ea535f7448f3495016a31c47d572eb8ea122e6ecaff2e42728c2d8293b32d7ecdd82d1deb212cecb86b2c18ea232af9539c28cf30ae262cadec25ae5dee24671ea823d3e16322a2242c22368bf42183dda0204957a31fb274251f2519f71483168913a12e1c0dae328c0c128cf20b2c5c050957fdac083f8bad080f4d1407a1d24506b2be1f059c730d05200e0e0336939f020816fd
  | 4, 1 => 0xd2e1e93bce7f6dbcce42b169cdc1dc0acc8f0928cb476516ca4bcd4fc97f1685c74370ecc6c692a2c3a6df78c2bcbdcfbf13baf7bec5dbd2bde0bfdcbd4e7d39bcb160fcbc316d91ba12e561b533ee3cb41c1de9b3f1a1e2b31de96dafe50574ae2484f6ab2c41e5a94863f3a8d063eba8a4eb0ca6bd7076a627952ea5a52b3d9ee93ab19b74988b97ba845c9448c87691c2260c8e66f5828bb985f287b30758878f5c2b87899d0886afb716854d69b582d9ffde82ba65c67f12fefe7ed74fd07e71edd877a76caa7357e9d1730dd28d71983c187135c289706ad5d56fa232596f7447556f2843b768bee2aa6763c58c66af718f6503a8e1640257ec62b8b8da
  | 4, 2 => 0xff43f6b6fe0b81f1fcfe096afa4b22a9f9d0f3f4f8f409e1f6396a92f52389aff4c98993ec53d145eb82e396e9a5b298e93c657de903da1fe8dd0f1ce456840ce36c3e00e3479e5de1473686e0b13a4ae09ea24fe04af426df5838e5dea343a8dd661138dc5a69b6dbec755fd8e21f00d819de68d5ad361ed460fae1d3131bf1
  | 5, 0 => 0x1e61c26b1e308fb51d9fbbf71c94e3ed1c08f5e21bd7c32c1a9d64a71a0f22771935679417e788a417b655ee179b99f9178ce15d1618205e15aac36c159e65bf1580eb561500abbb14af9c091498b7d114641e3313171e1c127826111273c544122a46ec1215a8dd113ecf0c11046b5c101bd1c90fcb7ece0ef1983b0ebca0790e9823a30df9f5cd0d76710b0d6f7dc00c3ac9f20c128cf20c0aafb90bee92b80bd6429b0ba50fe50af52b290ad02afd082b11ee07f9df38066f6f4d05e3470b05d8223b05b21455059c730d057b8d7c05699b49050115b804af4f740441893703e827aa0361708403303dce02e4069401bb2a8101b1090d00a28b76008de236
  | 5, 1 => 0x41995f00403490f93f6de0e93f5810e93f4cd95a3f1f0c693e0d16ff3d6da5493d66a3ce3c86dec53c60e1853b845ada39e4045c396924ea380ac8e03760653a362ee18935c723a53476091433ee7aea33e7fcec336fd716332ec9ce3250dcf13207aec2318fcbef316412d3310c44d930c27453300ad86e2f924b492f50e0792f385fc22e59d6842e407a452d2a22902d2758102cecb86b2c1a350c2b70de0b2ad04dbc2a38694629d40b5c29737ac12948f71f28e5b93a27cbf79727c565fb273b1bd92677870b2649f46325ae5dee255adc75251623ff24e24f502427cd1b241ccbec23e5638d2377b05b2239bbc821a71c8320c0e2121f6343821eabd030
  | 5, 2 => 0x65054b7963cf7fcc62b1989c6125490b6084dc61604ef8f25f7fcbca5f073ea55ddbe9875dcd226b5d2a45525cf2095c5ce287be5b9f5bc85ae5d16759d83f2e59a70c78597f14a5591d854159122ec158156647573749c254df598f54b5733b54a0895a53688451535a56e9533fc62e52f078bf52b1753552a861d05285f5125284e08752829f3f521dcd545189b2b2516fed0b4f76fff24f08eaa94e6373494db9b7ba4d553e544cfad8264cc9ac494af8624f4a7b72804a72b86e49d3e35749a6e911490dea6748b25dcc48590c424825ed4447f865d7472af0e9469da684466c73ce44caa21644186369438bf2e1435a0b2a42dfeea442bac4d941ef34f2
  | 5, 3 => 0x85407ee484dfeca884ccbc6e84443c8483c8d3b38331f035821d552c8165eeb18134bbfb80f6928680216ceb7faa4c107f93fcc37f5c6ceb7eecf1187e3bf27b7cd525487c09e8487abe478f7a82abed78cd74527827512877e3e08c77cb89c27716e0c77674a7c9762732c775dd766975aec861759af70e74e13409741dd7287419f1a7738d56c5738bf682722fb8357205c58971c50a9f71baf4a07183a066717943c27172edfb708851866fb5c5226e314e346d8646f96d668db76d5cf8996d5180bd6d32eef26cdb972a6c8ec4266b2d7a706b1ba7496b0fb280693b8b5b68af440a689fea54688daff46801e8186746cd82670af8a7661216ce6556dc7d
  | 5, 4 => 0xa12fe7fca105786a9fe03e8f9fc29be89f84d1269f39d4c19ef6e6be9ef3c6329ec70d259dca3c529d8772069d60c5409c8306789bd9759399dc4159993d494e98f7669798c8f24997f1a93b97947676976b6c78955d46e095129fef94f78bfa949f158894890482943b944894270f4b93a9ad0a934d38a793070d6d92ffed2f92ed61b79271099f91f17f42918893b0915672dd909a3c6790730f208fbe66258f362cbe8ede7ff18ed942828e6733d78e66f5828dd012048d9efaf68d4f61cf8d27c8cf8bee06fe8bddf62f8bbd59d68aad4ae78a8f91808a3f481f8932e37e8767aeb387535d7387530573870c605d865efe4e86318a7585f9061b85562939
  | 5, 5 => 0xbf049784bea2130abe057ed9bddc2733bc0cdae9bac2edcfbaa3090dba34fa53b9f3ed0bb93e3b06b86a2146b82c5684b828b676b81d94cfb7ddb0beb79a767ab52a8bd6b50795c9b4dbbf87b448b408b443f115b43381eeb3ef45cdb3bc4380b3662a52b1a77aeab09c4155b09b41fdb0479dbbafb7123baf9453ebaf32f2e3af25a463adb0e5d7ad52f09cad22e46daceaac26ac513268ac40acccac1077e1ab8b4328ab2c41e5aa6973faaa0f1e7ea9ded1d8a96562efa86c3fc0a8376dffa8203e1fa801a23ba786054fa755dab7a6779762a6599975a55269c5a4562765a40ca90da404b777a3a63e64a38ab6dea378ee42a283d3e2a244726fa184171c
  | 5, 6 => 0xddfa8a64ddaf1bacdd0a5c8fdc95bc5ddc7d8013dbc13b40db8037cddaf3c745d97c4b05d96a3587d94b184fd91eb87ed91d3529d8f8300ed8f7c048d88008a5d84ed5efd7ac615bd5f37fd0d5942ebed5289686d51cf2c9d43e8cedd34a8e6bd2ede19ed2e1e93bd2b9f168d23bbaead2377178d1e5c064d1d3ad1dd1b965cbd09c102fd06f141fcfffa761cf378f44cddb661dcd9d7715cc63c8deca30fd2dca25f64ac9d86331c97c06cac851ded9c7cd29c1c6bc54ebc66b8380c4d23a3cc4c41da7c4971d09c492eaf1c46aab2ec3abbc83c39ee3ccc34c0202c2dc527dc2d8b26fc2208c52c075afcbc02046c5bfda87cfbfa75091bf8a4937bf4752b5
  | 5, 7 => 0xfe9105fcfdd06afdfda5351ffd53ca9dfd2661ecfb95b9a9fb712a51fb3a006cfadf61e1fa5119bff9ab0571f9620031f9185dc8f8ced986f8cae8c6f869defff7ad9c2cf7744c6bf6c18d27f6396a92f5c6eaaef529fe3cf468c09ef42bb0f4f30b1262f261da63f2597b21f25145d9f24da5cbf21e370cf2060873f1763ba8ef620f8aef4f7b2bef20f5b5ef143065ed9cd1cced5d92dfecac4b68ec9f49eaec915183ebf8c4d8eb34814ceaf2c327eae34048eab42085ea37e12bea196850e9168eaee7df14a2e7bec0efe7ad3390e6c9518ce4fdafc1e3cc5f33e3bda764e2fed1e8e2cd1d0de25cc4b1e255a473e1dac717e1596213e070d86addfe8cb7
  | 5, 8 => 0xff34a6ef
  | 6, 0 => 0x40d4c2e940035e433f2ed2b23f087e6b3eedd9b33ea55e613c7af9c83b0dd7453a8166bd389af75a364db46035eac7a033f5626831c95a622e1ebf902deafb612bbf7ee429fd525227dd5e9b270fe1ba2687bf252649f4632646545524708675234829b52343643822a7cfb4226651e7209953102078518b1f7c0f2b1f6f4a481e308fb51d9568471ced9e7d1bd7c32c1babd2941b5608241a6ed04719f82b551964e34118c456a217b655ee168dd27e15a3a32e154376031495354112a1467010c692c6106662df0fda308c0f9f7bc20f0569e00eb8ffbf0ba50fe50b5e997d0b12039909f7137207f9df3806e690280678093605b21455039a488503303dce
  | 6, 1 => 0x8605268385d4c82285d3f3cd84de9fd18459ddcc838626308134bbfb7f573f3c7e396fa87d1800dc7b35d1fe7ac9c7137912c90878276b7b76a859d574685c7d73aa57807205c589709df2ce6e1a51bd6db4f8616bc2d2fe6a82caa1683d4382680feab66787a0be655dc8f1650554026304fc68615a996c5e5d17965a55580959fb86ad59a70c785900de27586bdc58582b078f55fcb28153910d2c52d2492151db45434ef2b27f4e0866dc4ce1e6e64cdf4d914c8498174ab7b3be4a8681084a7d49104a70dfc04a5d770a499dd5ac4968b5bc48395ed647fdffd547ea9db4466c73ce45cf3fe945631431445e367d42a4d7b0428560cf41c788de41add2ab
  | 6, 2 => 0xc2bf5e32c2a3927fc17fe893bc3c5b91baab389cb9cd01b3b89ae6efb81aee53b6cffbabb61603b6b2360148b0fd8c83afb786ceafa55062ad3caa48ac1fffb2ac1b3a35ab1d8c6baa73d0dca9ad1fc7a962e3a7a786054fa62866bfa5132564a3a24136a26d55c3a24432fda2130047a1bc92ada16944b8a0d445b49f91547c9eacabe19e7b792b9ddfdd9a9dd49b8c9d73c8759d29ebbd9cef1a329c39cbf69c0bb6759c0957f79c08994099ffdb2c988dc7ea97952215947a475e93dd575c93787a549373b4d792ffed2f91ff336591954e3a8f4fdf338ede7ff18e44d2038d99ad0a8ac78e468a2693c18a016f8989f5610b8973a60387530573862d93e3
  | 6, 3 => 0xff679edafe90acfffde8a0dbfd9eafc8fd6d7d12fc7975edfa7f51c0f8cae8c6f67be79df65de482f4d5c5ecf39835b4f33de235f1d4d5bdf115197ff000ae98ed8dceadeb5cfab4eaf8e190ea4e3e79e718df22e644ef07e5223ad3e49245a8e3fe4f6be1aaf4a4e1a99461e0d1f76bdfe2a87edf527218dc8f015fdb7a9678da2d266bd94b184fd86d9421d84ed5efd759293ad6aa553ed5289686d17d820cd153ccfdd0d7ae80d0c273b1ca8a74b7ca3b9792c974ce88c8a4289ec7e2cb09c6330426c5cda1a8c492eaf1c3c15dcb
  | 7, 0 => 0xfd6d7d12d8a06880d1229a47c872f5e8b88e7d9fb0c2758fad0b7792a92b7524a21300479e7b792b9c08994089f5610b85d3f3cd7d2307bf5f32b75e5e1e4c774a8681083ee011901a3d9d911a38d81415a3a32e0cca49c00c99170a01faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa8800aaaa88011110000111100002aaaaaaa80002aaad050555550505555aaaa0000aaaa000141414141010000028282aaaa0202aaac444440044444400
  | 0, 1 => 0xaaaaaa00aaaaaa0111111111111111128282aaa80002aaad050505050505050a0a0a0a08080808044444554444445568282828202020000000555500005555
  | 0, 2 => 0x8888808088888081555554011111100000008aa88aa88aa80000000555555550a0a0a0a0a0a0a0b5555555400000002828002aa828002ac400440055554400
  | 0, 3 => 0x222222aa000000015401540154015400888888888888888d544550055445500aaaaaaaa888888015555540155551002aaa8000222200000000005511111155
  | 0, 4 => 0x880088008800880141415555010111128282800282828005050505000000000aaaaaa00aa88aa0155555400000000028280000282800005555000000000000
  | 0, 5 => 0xaa008800aa0088014141010141410102aaa8022002200225555554400000000aaaa8800888888015445544510011002aaaaaaaa22222225050550050505500
  | 0, 6 => 0xa0a0a0aaa0a0a0ab1110444511104446aaa80222aaa802250505040505050400a0a00000a0a00000154015401100112a88aa88aa88aa88d555555500000055
  | 0, 7 => 0xaaaa8888aaaa88895401540110011000000000008888888d0505000404040000a0a0a000a0a0a000001540000015402aaaaa8000002a801111444411114444
  | 0, 8 => 0x880088008800880000000044444556aaaaaa2222222220055005500550055aaaa8888000000015151500111111000888aaaa8888aaaad050000040400000
  | 0, 9 => 0xaa00aa00aa22aa23555510000000000000000002aaaaa801111111100000000a8a8a8a0888888000000455400004556aaa802a8000002ad555440044004400
  | 0, 10 => 0xa0a0a0a08080a0a1540154015401100220022002a88aa88800000550000005500000000aaaa000155555555111000028282000282820005454545444444444
  | 0, 11 => 0xa000aa00a000aa01555555540404040488880000888800050505050515151518888aaaa8888aaaa00011110000111128282aaa800000005555444444444444
  | 0, 12 => 0xaa02aa02aa02aa035555555555540002aaaaaaaa2222aaad500551155005511aa22aa22000000015511551155115512222222aa222222ad050101050501010
  | 0, 13 => 0xa0a0a8a8a0a0a8a91111111111100002a002a002a002a004444444444444400aaaaa0a0aaaaa0a155555511555555122222220222222205400540044004400
  | 0, 14 => 0xa8a80000888800015555555555115512a802a8000002a805555555544404440aaaaaaaa0000888941414141414155568a8a8a8a8a8a8a89111110011111100
  | 0, 15 => 0xa8a8a8a0a8a8a8a00000444444444446aaaaaaa800280028505050504040404aa00aa00a800a8015555555555551112aaaaaaa800008888000111100001111
  | 1, 0 => 0x88888888aaaa88895555544555555444008802a8008802ad555000055000000a8a8a800a8a8a800000001100000011000000002aaaa2225550000055500000
  | 1, 1 => 0xaaaaaaaa8888808155544444000000000002200000022004444444444004400aaaaaaaaaaaaaa015445540154455402a82aa802a82aa805454545454545454
  | 1, 2 => 0xaa00aa00aaaaaa015555414111110102aa82aa82aa82aa8000000001111000022220000000000011001540110015402a802200220022005555555500440044
  | 1, 3 => 0xaa008800aa008955555554000014140002aaa8888aaaad554550055545500aaaa2222aaaa22235555555414140002a2a2828222200000101010111111111
  | 1, 4 => 0xaaaaaaaaaa00aa0155100001551000002828202028282025555555055555550a0a0a2a2a0a0a2a3554155411101110000000000888aaaa8054005400540054
  | 1, 5 => 0xa8a8a0a0a8a8a0a15555555444444446aaaaa2a2aaaaa2a550055555500555588808880888088815150000151500002aaaaaaaaa2a2a2a5554555455545554
  | 1, 6 => 0x2aaa8101010101010101002200220022002200001414000014140028002800280028000000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1002
  | 3, 0, 0 => 0xb000830f010e30d0c00303090a3070b063030b003030b0a30900083070206305040030302003
  | 4, 0, 0 => 0x1e0b1d0841207040e4070c06144031c0b0e4030b0e0041b030c0040f0b0e0841a190c0e4030c0e18412070c174160c0e084030c0e154030c001441207061341203110e4030c0e104
  | 4, 0, 1 => 0xb0e27084031e260e4122500084030c240a412030c0a423030b0e416030e134220c000840f030b004120321004200c000840f030b1d416030c00403190c004030c001f416030c1d4
  | 4, 0, 2 => 0xf03020e430030c004032f0b0e407030b0e41e020e084030b271d405030c00412032e0042d030c0e42c030c0042b030c0e429030c0a4120721064032a0c0e429032100412280e084
  | 4, 0, 3 => 0x29030c004121e0c36400030b003031e021d41235210e403090e0041603210e4030c2400412033400429030b004050f040e41203040041b030900412070e334030b0e32403310b0e4
  | 4, 0, 4 => 0x3200c0a40f0309004030c003d416033c0e429070c0641203003b4030b0e3a4031e010e412001308403020e274070c2406439030c0e41b03250041a030b0e4121e0c384120337004
  | 4, 0, 5 => 0x1221000840b0e44084033e0b1d443030c00403420c0e416030c0e412070c4142303400e41203003341203250a43f1e020641b0c0008422030c0a416030b0e43e0b0e0840c0008144
  | 4, 0, 6 => 0x120c064a449030c0e407200c0641203280e4030b1d44403020627400030900348030c064030b0e47403200c004030c00464031e0b0041b03001341e260e084120c0a08445030c004
  | 4, 0, 7 => 0x120c00084120351004120400084031c020e43f1e0b06403500c0042b030c00412030a134034f0b0e44e030c004032a0c1d4030c004d4050c00084030c004c4034b0c004290325004
  | 4, 0, 8 => 0xf03090e452070c064030b0e5440f0d0c0e4390c0e08403310b1d41b030c0a4030c0053412075106403020e444290c00084030c0a1441b0321004074e0c06452030c0040c2400084
  | 4, 0, 9 => 0x29030013458030c00448030c1d4031e09004030b062741203210a41203001341e570e084030c0a1f407190c0e403560b0e40b0e083a4030c0e5541603250e41e010e084480c0e084
  | 5, 0, 0 => 0x33e0b0e412030c0e00500030c001445e031e0c0e5031e0b0e06512030e133a5520f030c0e512030c275d5051e0c1d0850f0c240e085120f0c0e08512031e5c0e512032e0e445121e0c5b5a51e04590e085521e0c0e085
  | 5, 0, 1 => 0x51e0e1308512031e601d512045f0e08512032f210e5290f0c0e085001b030c004120703210e529031e5c0e5031c0c240e512031c0c0e5120321271d51e0c0e08535031e04240e512031e040e505030c0e445030c240e005
  | 5, 0, 2 => 0x1203620c00512030c2741529031c0c0e512070c0e065030c0e3a145121e041d085050c0e27085120331210e5030c0e274c5120c5f0e085030c1d4c44529031e040e5031e500c1d512031e0c6150f030c0e53529030c0e005
  | 5, 0, 3 => 0xf030c24005120f030c0050331630c1d5031e5c0e3d50f030c241d5120f030c1d5031e0b0e3d5121e0c0008552031e0c1d51e0c241d085121e0c1d08529030b0e445033e0c0e3d53f201e0c06512031e370e51203040e445
  | 5, 0, 4 => 0x290f030c0050c240e27085031e0c0e3d500120321004120c1d4408503191e400e5290f030c1d512031e0e3b51223030c0e552031e0e135031e0c1d53500030b0e44412040e27085291e0c1d085120c0e4708503500c0e275
  | 5, 0, 5 => 0x22030c0e5450f58030c0e50350680c0e51e040e081452923030c0e50012030c0a41203670c0e5291e0e1308503200c0e545581e0c0e0850320310c1d566191e0c0e565031e0c0e512032f2e0e51203640c0e552030c0e275
  | 5, 0, 6 => 0x12030c6e27552031e020e51203210e3a5030c0e443d51203250e545120c5b27085200c0e083a5126d0c0e085030c0e27535120f030c6c5126b070c0e5126a030c005120f030c695120e1344085290f030e135290c0e27085
  | 5, 0, 7 => 0x32f0c240e507030c240e50c0e440814574031e0c0e5523f1e0c065030c24271d5051e210e08503310c1d4c512031e00135731e0c0e0851b0f030c0e512031e720e5031e71241d5120f030c70512030c1d47512031e6f0e5
  | 5, 0, 8 => 0x12030c0e3252907030c0e512031d134453f191e0c0e512030e3344529030c271d576031e0b0e503310c240e51203310c0e50503750c0e529031e1d13529031e0e33503200c0627558031e0c1d512030e13475120f3f0c065
  | 5, 0, 9 => 0xf03190c0e5031e0b0e1d5030c0e4714512310c1d08558030c0e2752903310c0e52912030c005191e0c0e0857a191e0c0e579031e0c0e5121e0c06785031e0c0014512036d0c1d512030c0006529032f0c0e5031e770c0e5
  | 5, 0, 10 => 0x12030c00403201e040e50f220c0e08529031e0e7c5030c1d4414503200c0e00543030c0e4450f200c0e08505030c0e3a529037b0c0e552031e210e51b031e0c0050f16030c0e529030c0e32529030e27135120c0e08545
  | 5, 0, 11 => 0x123f0c062751203040e3a50029030c004123f1e06135120f800c0e51203250e00512210e44085290f03210e512037f0c005120f250e08503201c0c0e5031e0c0e7e57d031e0c0e522030c0e005291e210e08500030c24004
  | 5, 0, 12 => 0x121e2e0e08512030c000a512031e2100552030c0627512030c1d5450048030c0e4120c0627085201e0c1d08512030c0e825030c240e3a50012070c0642c0f030c0e5126b030c00503191e0c1d5291a030c0e5031e0c0e815
  | 5, 0, 13 => 0x12031e0c0a529031e211d5120c1d083a51203210e475051e0c0e0850f22030c1d503191e0e135120f840c0e529030c0e3a5120f032e0e53f1e0c061450f03200c0051203830c0e512030c00545051e040e0850f03200c1d5
  | 5, 0, 14 => 0x1e0c1d4c08543032f0c0e51216030c0e5300f030c0e5120f03250051203211d44512030c0e855200c0e27085123e0c0e085120f03251d5050f030c0e512030e13545031e0c0e4d503190c0e2751203311d1350f22030c005
  | 5, 0, 15 => 0x30c0e54145121c0c0e0851207030c06503310c1d1452916030c0e5291e0b0e0852903210e2751e04240e085121e040e0850f030c1d4c5293e0c0e085050c0e44085031e0d0c0e5030c0e4c445120c0e00085120e13083a5
  | 5, 1, 0 => 0x120f030c6151203880c00503500c0e4450331630c0e505031e0c1d5031e0c870e5291e040e085120f03340e5031e04590e5290f030b0e552031e0c0e51286030c1d552031c0c0e512032f0c06512031e2e1d5120f03040e5
  | 5, 1, 1 => 0x3202f0c0e58b12030c005000f030b0e40703200c0e512030c17275123f1e2106503200c271d512033e0c1d512038a0c1d5291e0c0e08512040e44085120306271350016030c0e4001e0b0e0840c0e083a1451203890e335
  | 5, 1, 2 => 0x8e031e0c1d529033e0c1d50320310c0e512030c001d5120f0c0008505031e0e135120f0c1d08552030c0e445120c0e088d512032e0e2751203045f0e512030c0e4a50c240e4408529031e0c8c5120f03370e5290f030c0e5
  | 5, 1, 3 => 0x3191e210e5031e0c2400512031c0c005120f0e130851e0c0e083d5030c0e445355803910c0e590030c0e47529031e0c6e5030c062714512031c0c1d58f031e0c0e5290c0e4408529031e0b1d512031e041d505030c0e275
  | 5, 1, 4 => 0x31e0c0e945031e71240e529031e0c1d5031e0c1d93500031e0b1d4030c240e4751203210e545120331211d5030c271d4c53f031e0b0e50f030c0e3d5120c0e9208529033e0e135651e0c0e08512030e00135120f030e3b5
  | 5, 1, 5 => 0xf0c0e0814512210e083a503970c0e535074e030c0e596031e0c0e5030c241d4451203950c005123f1e2e06503310c0e4c50003200c00429030b0e275031e0b0e08529031e0c0057a031e0b0e51203040e27512031c0e135
  | 5, 1, 6 => 0x29030c1d44500030b0e274120703510e5121e1d130850012032500412031e0c6c5031e040e145121e0e3308512031e0c695030c0e00145031e990c0e5121e6f0e085031e0c0e9851235030c0e50022030c00429030c0e475
  | 5, 1, 7 => 0x1b031e0c0e558030c0e44505750c0e0851203210627512031e0c705120f0300135122f0c0e08512030c5b27503200c0e3a512070c0e085120f031d135031e0c1d3d5120c271d0851b030c0e005120f030e335031c0c0e145
  | 5, 1, 8 => 0x3f1e0c240650f43030c0e5123f1e0c065129b1e0c5d51e0c1d08145123f1c0c06573031e0c0e5031e0e133d5120e271308529036d0c0e5431e0c0e0859a031e0e33529030e1344512310c0e085031e020e06512034f0c0e5
  | 5, 1, 9 => 0x1b0f030c00503621e0b0e512039c0c0e5120f210e085050c0e083a5293f1e0c06512031e1d3356612030c0050f030c0014530030c0e54503191e0b0e529034f0c0e50f030c1d145030c0e273d503193e0c0e505031e210e5
  | 5, 1, 10 => 0x1203310c1d512031c210e5450f030c0e516031e0c0e503191e0c0e5031e0c0e9d51207030c00512032f0c1d529033e210e500120c00084201e040e0850c0e2708145123f0c064451207030c1d512750c0e0851203210e005
  | 5, 1, 11 => 0x12032f0e13512030c0e9f512040e083a51207030e13512030c61545221e0c0e0851203271d13512030e27335030c240e5459e031e0c0e512030c0e5450f031e0b0e543031e0c1d5034f0c0e3d512030c0e0a503310c241d5
  | 5, 1, 12 => 0x123f030c005120f03211d5123f1e0c41543030c0e275031e0c0ea15200c0e4408503631e0c1d5121e211d0851203310e13503190c0e4451203370e54529030c0e5450c240e083a52903310c1d5121e250e08512030c0ea05
  | 5, 1, 13 => 0x50f0c0e0852903210e44512030c000850f030c0e4c5290f03250e5032f0c0e1452303190c0e512a4030c0052903560c0e507030c0e14512031ea30e51e0c0e4c085030c271d145290c0e083a5120f032100503a21e0c0e5
  | 5, 1, 14 => 0x3200c0e4751e500c0e08522031e0c0050012030013458031e0c0651286030c0e522031e0c1d505031e040e50f030c0e4d503310c0e14503201e0c005031e210e3d512210e2708512031e0ea55030c2406275120f030c0a5
  | 5, 1, 15 => 0x120f040e085a712030c00503200c1d44512038a0c0e530031e0c0e50f03500c0e512031e2500529033e0b0e529030c0627512030c1d3a5120fa60c0e5123f2f0c06512031e251d51e0d0c0e08505031e0c0e51b12030c005
  | 5, 2, 0 => 0x3f431e0c065
  | 6, 0, 0 => 0x12031e0c0e5a61203841e0c0e612031e0c0e5d62912030c0e4466612031e0c1d6a929031e0c0e60012031c0c0e51203a81e0c0e612030c0e064460029031e0b0e50012031e040e50029033e0c0e529031e0c0e0660012030c0e00500031e0c1d4c500120f0c0e085
  | 6, 0, 1 => 0x120f030c0056612030c0e27612a40f030c0e600120f030c1d529031e0c0e3d6129b031e0c1d600030c240e4450320621e0c0e6120f3f030c0e612031e040c0e600121e0c1d08512031e210e1d60029031e0c0e5123f1e0c0e0860000031e0b0e412031e0c0e3d6
  | 6, 0, 2 => 0x120f031e250e6a7121e0c0e086126b030c0e4460f22031e0c0e600120f030e13500031e0c0e3d500120c0e2708512031e0c0e7860029030c0e445296b031e0c0e60f03201e0c0e600121e0e1308512031e0c0e41612031e0c0e5461203311e0c1d6120f030c0e086
  | 6, 0, 3 => 0x12031eaa0c0e6001207030c0e57612031e0c0e6121e0c5b0e0860012030c271d512031e0e13086123f030c0e2760012031e1d1350012031e0e335123f031e0e13612031e0c0e8c6000f030c0e14512031e0c1d086001e0c0e08145a7120f030c0e6123f031e0c1d6
  | 6, 0, 4 => 0x12031e710c1d600031e0c1d145120f1e0c0e0860012030e271351203ac1e0c0e67629031e0c0e63f031e0c0e14629031e880c0e6001203310c0e5120f03620c0e68b12031e0c0e612031e0c0eab6a712031e0c1d612030c0e2708612031e0c0e6e612621e0c0e086
  | 6, 0, 5 => 0x12031eaf0c0e6000012030c00400030c0e27145ae12031e0c0e612030c0e1d44600120f03210e529031e0c0e1d612031c1e0c0e600121e210e08503201e0c0e066031e0c0e0814612ad031e0c0e612031e0c0e0061203880c0e446031e0c240e1d612031e0c0e1d6
  | 6, 0, 6 => 0x5212031e0c0e600051e0c0e085123f1e0c0e06612031e210e086120f031e0e1360003200c0e4450012031e211d52903951e0c0e6123f031e210e612031e0c0eb06120f031e0c0061203621e0e136120f031e0c1d6126a0f030c0e605121e0c0e0861203621e0c1d6
  | 6, 0, 7 => 0x1e0c240e08512031e0c0eb2600121e0c0e08512031e0c0eb161203310c0e1d6123f031e2e0e600121e040e08529120f030c0e600031e500c0e50f031e0c0e14629121e0c0e086120f030c0e066001203210e27552031e0c0e066121e0c0e0608603621e0c0e146
  | 6, 0, 8 => 0x120c0e44085126b1e0c0e08600290f030c0e5121e040c0e08600031e0c0e53512031e0c061d600291e0c0e08505031e0c0e0861203311e0c0e66612030c0e446000f030c240e5121e0c0e085a600120f030c0e5129b031e0c0e60052031e0c0e56629031e0c0e6
  | 6, 0, 9 => 0x31e0c241d50012031e0c1d512030c0e06276120f030c0e54612031e040e086120f031e210e612031e0c0e1763f031e0c240e603201e0c0e1d612031e0c0eb36123f031e0c0e612031e0e061361203a61e0c0e6120f6b030c0e61203621e210e62912031e0c1d6
  | 6, 0, 10 => 0x126b031e0c1d629031e0c0e0867a29031e0c0e6123f030c0e446031e0c0e061460029031e0c1d50012030c0e475293f031e0c0e612031e0c0eb462912030c0e276031e0c240e08612031e0c0e08612031e0c1d5d67a12031e0c0e60012031e0c00512a4031e0c0e6
  | 6, 0, 11 => 0x8b120f030c0e612ac1e0c0e0861203191e0c0e6120f03880c0e6126b030c0e276a729031e0c0e612031e710c0e6121e880c0e0860012030e134450029030c0e2750029031e0e1350058031e0c0e512030c0e44086031e0c0e1d4c600030c240e2750012030c1d445
  | 6, 0, 12 => 0x201e0c0e0853f43031e0c0e60003191e0c0e52903621e0c0e60f031e0c240e6123f032f0c0e612031e880c1d62903191e0c0e6120f030c0e00612031e210e06603621e0c240e6120f030c0e1d600030c0e4414512031e0c5b0e600123f1e0c065121e0c0e1d086
  | 6, 0, 13 => 0x12031e0e1d136001203210e4450512031e0c0e600120f03250e5126a031e0c0e60029031e210e500120c0e083a5123f031e0c066000f22030c0e51203880c0e276120f03950c0e6000f03200c0e5290f031e0c0e60012030c0e54512951e0c0e086001203310c1d5
  | 6, 0, 14 => 0x12031e0c0e06612031c0c0e06666120f030c0e60005031e0c0e5031e0c0e1d14666121e0c0e08612031e0c0eb5603201e0c0e0862912033e0c0e60012030c062751203951e0c1d60003201e0c1d53f03201e0c0e61203886d0c0e612030c0e271d6ae12031e0c1d6
  | 6, 0, 15 => 0x1203801e0c0e60003200c0e27512030c0e083a6031e0c240e066
  | 7, 0, 0 => 0x12031e0c0e0860012031e0c1d5123f031e0c0e600120f030c0e500121e0c0e0856612031e0c0e61203951e0c0e60003201e0c0e512031e0c0e1d612031e880c0e60012030c0e445126b031e0c0e60029031e0c0e500031e0c240e50012031e0c0e52912031e0c0e6
  | 7, 0, 1 => 0x12031e0c0e0660012031e210e5120f031e0c0e61203621e0c0e600031e0c0e145a712031e0c0e60012030c0e2750012031e0e135
  | 8, 0, 0 => 0x12031e0c0e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 20
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff40fc8055406c80ffff937faabf937fff40fc80aa8c9000aabf937f55406c80
  | 0, 1 => 0xfff0ffe0554e6c9aaabf937faa8c931caa8c9018aabf937faa8c900000bf037f
  | 0, 2 => 0x554c6c98fff0fc8000bf0f7f00006fff55736ce3ffff9000aa0f901f50406c80
  | 0, 3 => 0xaabf9000f0f0e3e0aab19365f5f0efe0fffffc80fff0fc80ff40fc80000f037f
  | 0, 4 => 0x50406080aabf901aaa809300aa8c9000fff0ffe0fff09000aa009000ff409000
  | 0, 5 => 0xf040e080aa0c9018ff4e9c1afffe9000ff40fc80faf1f080fffffc9aaab09360
  | 0, 6 => 0xaa8f931f55f16fe5ff4efc9aaa8c931855406c800f0f1c1afaf1f3e5ffff901f
  | 0, 7 => 0xff4efc9af0f0e08000000365aa80900055706ce000b00360fff09360aa0e901a
  | 0, 8 => 0x50e0c1a0000037ffffefc9a0f0f1c1fff4e9000ffc0fc80aabf937faa009000
  | 0, 9 => 0xf0f0e3e5ff40900000006fe0aab19000ffccfc8000bf037fff4f901fff40f080
  | 0, 10 => 0xaa8c931cf0f0e080504063e5000f001f00006c80fffffc80aa009000ffcefc9a
  | 0, 11 => 0xa0b08360ffff9061aa009000aa8c937d55ff6fff000e001aaabf9000ff4efc9a
  | 0, 12 => 0xf0f1e3e1fffffc80fffffffff0f1e3e5faf19000f5feeffa554f6c9faa809304
  | 0, 13 => 0xaa8e931e554e6c80f0c0e380554e6c80ffccff9cfffefffa554c6c98f0c0e080
  | 0, 14 => 0xff40fc80fffffffaf0f08360fffff098ffff901aaa8c937faabd937daab09360
  | 0, 15 => 0xffccff9c00b10365ffff9c0355736c82f0f0e380fffffc9affff936500b10365
  | 1, 0 => 0x554e6c9afff1ffe50a0f101fff40f080ffc0ff80000e001a00006c9afa40f080
  | 1, 1 => 0xfffffc98fff1900000000000554e6080ffffffe0faf0f3e0f5f0efe0ffceff9e
  | 1, 2 => 0xf0f0efe0ffccfc98fafcf3fc00000000aa00900050f063e0f040e080ffff9c1a
  | 1, 3 => 0xf0e1c1affff906300bf037ffff0ffe0fff1ffe5fffffc80ffccfc8000310365
  | 1, 4 => 0xfffff3e0f540ec8055426c82fffcfffcaabd937dfafcf0980000037f0f0e1c1e
  | 1, 5 => 0xffccff9cffff9365ffceff9ef0ffe3ff504c6098ff40fc80ffffff9efffefffe
  | 1, 6 => 0x37f003100610a0110050033006305030c0300000c1f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffcc084810ffff01aaccdedbbeff29fe55cc8c4810ccde49baccde49ba
  | 0, 1 => 0xffffffffccde49baccde01aacc8cdb1ccc8c49183321b645cc8c491800d601aa
  | 0, 2 => 0xcc8c4918ffff49ba0000be550000ffff337324e3ffff0000cc08da14c0d6ffff
  | 0, 3 => 0x33210000f0f6e3ea3321b645fcfeebfaffff49baffffffffff2948100000b645
  | 0, 4 => 0xc0d641aaccde49bacc8cdb1ccc8c0000ffffebfaffff0000cc08da14ff290000
  | 0, 5 => 0xf0f6e3eacc8cdb1cff290810ffff0000ffff49baf3f741aaffff49baccdedbbe
  | 0, 6 => 0xcc8cdb1ccc084810ff29fe55cc8cdb1c332124410f090810f3f7f7efffff0000
  | 0, 7 => 0xfffffffff0f641aa0000b645cc8c4918337324e300d601aaffff01aa33f7b7ef
  | 0, 8 => 0xc0808100000b645ffff49ba0f091c15ffff0000ccde49ba33f7b7efcc084810
  | 0, 9 => 0xf0f6f7efffff00000000ffff33210000ccde49ba00000000ff290000ffff41aa
  | 0, 10 => 0xcc8c4918f0f6e3eac0d6f7ef000000000000fe55ffff4810cc8cdb1cccde49ba
  | 0, 11 => 0xc0d6c3aaffff24413321b645cc8cff5dccde49ba00d601aaccde0000ffff49ba
  | 0, 12 => 0xf3f7e7ebfffffe55ffff49baf0f6e3eaf3f70000fcfeebfaccde49bacc08da14
  | 0, 13 => 0xccdedbbeccde4810c0d6c3aaccde49baffadff5dffffffffccde49bac0d641aa
  | 0, 14 => 0xcc084810ffffebfaf0f601aaffff49baffff01aacc8cdbbeffadff5d3321b645
  | 0, 15 => 0xccdedbbe0000b645ffff0401337300a2f0f6c3aaffffffffffff000000000000
  | 1, 0 => 0xccdeffffffffffff03011405ff29e240ccdedbbe000000000000fffffc28fa54
  | 1, 1 => 0xffff4918ff29000000d601aaccde41aafffffffff3f7f7eff3f7e7ebccdedbbe
  | 1, 2 => 0xf0f6ffffffad4918fcfefbfe0000b64533210000c0d641aaf0f641aaffff0810
  | 1, 3 => 0xf091c15ffff00a200d6b7effcfefbfeff29fe55ffff2441cc8c48103321b645
  | 1, 4 => 0xffffe3eafc28ea50337324e3ffffffffcc8cdb1cfcfe49ba0000b7ef0c081814
  | 1, 5 => 0xcc8cdb1cffffb645fffffffff0f6e3eaccde49bacc08da14ffffdbbefcfefbfe
  | 1, 6 => 0x1aa3321244103011405005200a20301040100001c15
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 182 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 182 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 182 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 182 then wireAt i else 0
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
  | 3 => 12
  | 4 => 103
  | 5 => 415
  | 6 => 316
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xff04b91af1ab8782cccb842cbd3d47e4b31de96d5af1ae0c51f6977650cbb57b447fd5172e8ee4c91e80f9b014a430ee
  | 4, 0 => 0x9835c325953ac4dd91f17f428e29dbbb8dd012048d6215458ac5949c8244ec0981f34fe3811a0a0e7fbd8ebe7f4b2caf7e9531a67dd3d8fd7be8acec7b9ba561792301317733935b7363517c726da2197154c5f4702f52766e98cf6a6db6e8f9688daff4660ff3ff65cca88161723f70603957aa5edd395c5b7f1b1f5abbcc1e59a70c78575dade1525a16645038ae8a4ecf4e434dfa7cbc4c26b205484e6b8547be9fff41f5c5503af60a823992ece33963fde13722f8bf2f5c41bf2bc6afe125df90a424c0f0b12239bbc821ff4af2202fef46170f127e149535411455bcfb119ff0df10a1b2fe1030ff310a31388807ae056305c9268204e8a2080211b497
  | 4, 1 => 0xff772620fd19d8bffa62e6e9f8f86b81f66a9d48ef2575e2ed8b9c77ebc757a5eae287c5ea7310e7e96a2f39e180ef5bdb426ef3db38bbfbd2c3dc55d1a3c483ceb5e32fce1aafaaca240c14c756e572c6d5d5b3c5572defc4d66ccac49c3fdec3e860d7c2f39025c12068e4c1121e65bf21f5fcb5bf5dbdb50795c9b47523cbb443f115af9453eba90a8122a6779762a22ed1279f753b7a9effe2c5
  | 5, 0 => 0x2a1beedf26b8f1db268fce3e2687bf252663399a26465455255facab25082f9d2446d086234829b5233f3a9822df529f2297849d226651e72234f64b200d28ae1ffccc871c25bd071b6438c51b30dc581acbcdc21abb508c1a6863c61a3d9d9119d4c67b18044fc9170f6f1a16a299a51678313616599e5716399dc715a3a32e157378961543dc1b149535411443e1c913b4ace21342247e132b623c117fa3d510b92e61107956440e910dd50e5f84000e4a447e0daa91d20cca49c00c99170a0c2b52250bd6997d0b87108e0aa9801a0a97b53a09f7137208e4fc9e085531180765a350071504760703e1fc06e690280541c348039a4885038ba2ac01f21916
  | 5, 1 => 0x4b465c2a4b06acce4ab460f14a70dfc04a40c11e49cf0862486dc309483c9053482203a647e53c9d475d6711473ad3084739a1cc46dc2fc7462f913b459bd96744a4118e444b92d3441a6d9f4392812f41682c4a4146a63c4082a45040035e433f3bd38e3f37539c3eedd9b33e46f2df3dd6c8953dbf37da3d2b0f413d13d74d3ca24cc23b3f09fb3b0dd7453a8166bd3a7f8d1b38643a2337e0ff3437ca2474373eeb683678d55836177b1536152b5635eac7a0359d0d1e33fc281d3304333232fafaa6325f277031cca9f431c95a62316304a6315415fe2fc57ab32fb6f4782f2f60832eb85ff82e9d27152e8daff32e27ac542d3fa0a92ab13b7c2a4fda1b
  | 5, 2 => 0x71b7e66471a7e4a070e6ebad709b1c94704087cb702f52766dc5faa96b5d438b6b445f156ace96a36ab3fd576a82caa16a737d9869e1417669a1123b6966f5046936b51668cfb528686eb79e67e7678967ba281567672e5d672ed5956722f1d765bfd438659130a76519b14262c562406248e5ca61d80970616ec1705fbb17f35e1e4c775d9c9fb05d3a2cd05c86a4835c1504745bfc8bb45be37f315a38622259d1da9f596cacad592a29ae5898d05a57f39736562de53755fcb28155b6a8c7550f45445423226852db913a52bb410d520c77f951e9fd1251db454351471c77502d49b84f74007f4f3542164e7273c94dc752034d8fea9d4d055b774d011b56
  | 5, 3 => 0x91f98fd691954e3a915af394908806289087ac3d9070b0a28e6c59458e5b20268e5a759c8e2ac68d8d5f502c8d22d8388d05ee7e8cf757fd8cf520958c930cb28c06e6858c069c2a8bd402898a2dd8fb8a2693c189f5610b8955d3608909356888ff49d688e1a00987ed768b8689eef68674b96e8605268385d3f3cd852b9c23851f25f682e3f261829fc5f6820105b581a2ea4d80f9c9e07fca77357fbd8ebe7f2b1afb7f0950ca7e6759967e48d14f7e396fa87d1616a67d04ddf97c7506987c1793ac7a2764117943fbbe789cc018780cf49276b2215a7665ed35754d3a2474b7cace747b52da745954d173eb875473d922c772a262bf728cdfec724419e3
  | 5, 4 => 0xb9557d63b931139bb9244aadb8be93c6b8bb3114b88e7d9fb7420eccb7012e61b700de16b61603b6b5ae107cb445d54ab36d3c1db300ffddb2360148b0fd8c83b0c478b4af998142aed0d5b3ae7e4426ae78cc3bad0b7792ac6df98dac1fffb2abe9f9f4ab7918deaaa11534a9f7b89ea97155c4a92b7524a8f82ec3a7d3ff2aa781e7eea63b73b8a62866bfa3607ab0a2bbf6aca1a31a87a15ee7d6a0d445b4a09b1c87a02ca69fa00c0a8f9f3174549ee723fd9eacabe19e9a896e9e7b792b9d40741a9beba5f89bcf4d149bb2d69f9b8b77bf9b230b199ac5b6bf99c1c5c098dacc1a978393f2973552b1964b65f1961afd1493787a5492cee96f923a559c
  | 5, 5 => 0xeb817ed4eaa59e17e89d2cade7033ddae69ed709e676cd52e67621bde4ceee6de4c3785ee4bf0263e49245a8e3cd3122e386c55fe2a82566e1aaf4a4e1a99461e180ef5bdfe2a87edf805a99de22d11edd6dd133db8d942adb7a9678da1ef274da0f3190d958d5b5d8a06880d7a5a397d759293ad6e2cd8cd5b06714d5376877d4ec4e14d47108d1d30ba934d27d25bad0c10f7acfaf82e9cfa199fbceb5e32fce67aa97ce5bb87cca97fe75c9f0259cc8c66d5fc88c9b9ec73eb3eec5e4dab7c5d20d33c5ceb85ec5891970c50e687fc22ed6d1c1fd3a84c1776d16c167ac32c00db739bf8283c6bd23431abd0b8149bc08000ebb0ebcb8bb0d353cbaf97802
  | 5, 6 => 0xff18bc97fdd0abd8fd21301efc6eec3cfc34cf05fb8c9b9bfa7260a7fa297dfcfa251de4f9c9c9aaf7a53a05f5933c41f58f8399f4e7cfe2f447d6b0f4351988f431f6e8f416a3faf383ccc7f22f7448f1f3c51af1d4d5bdf000ae98efc0882cef704a8feeed4888ede81514eddeedd5ed063c23ec5d40faebdbb3a7
  | 6, 0 => 0x326283eb2fdc2a172d8b32a72d7228432d4f1bbe2b3a08d42a259ded29e206dc29c2915f29a42bec29892a7d2957f7c729186e5428d6cd9d27a2f80726d2e27b255facab244abdba22dd9ca4224219ad218ad9fc20b8053b1e20ac6f1e19899d1dec13431bb7aea91ac18adc1a6a0aca1a3d9d911a38d81419b565d91943b97d18beb313167ceffa1580aaa81355d8d1133c174a12de553b12ad228511b6feb80fcbd32f0df60a700d603d620d4f12330cca49c00c99170a0b7b21fb0b31d8cc0b281df30ae7630609a9159e0838bf6e07ebfddd06c6225405ae739b04ef2b3004e11b64040787cf0247aafc022c27f102274ca801faf53b00ec874e0043396a
  | 6, 1 => 0x67ee39f26735fba766c729eb66a0421165eb532365007d2a643257f262a5bcad62865e7d6252b767619c0983616ad6cd5f63ea145f32b75e5e1e4c775e0f38715dce554d5d0ee82a5cb7dc245bfc8bb45a684d16581a250b5520dbb9547c4b6f5468780953802aa85134d6174eddb08a4e13c9644d8c69ec4d61069f4d54d3a94c93db9b4bd84eaf4ad47ae34a759e84492a593548e9f6c24854183d483c9053482ccf6f473ad30845bde63b4558303445093d4042aa27474236b40841782dc641682c4a40b3ea863f1144463ee011903c605f043af01557391cfd9139020ef938eb2da83752368f36fc7e4e36c831cd3484217c3430462c339225153330c951
  | 6, 2 => 0x9ec973069ec082bf9e8d53559e144f3c9dd492579ac66fc399f2e1fe99d9132e99ac43889993fc5598029d5f9560467f9409aec992550bd1915cd87790cb0ee8906546fd90096c869006b7dc8f166cc68e2ac68d8c26b56e8c218fa68be7ff488b32a04a8b03fdee8a64414d8a2be46489dd40728895658686b9d3308634cdb6861b12ef84dfda798495cf15818ae7df81791e128176b9758159b5297f8396a97db42a847d543a757d2307bf7cc9c7057b62296b7b4d420b7add2d347a48f00478007311767de5ce725c789071b7e6647194facf70ed21226d738d916cf0a1556cd73de56bbe0d816afc8f6d6ac1f46b6a7562f168e5567068cf3417686eb79e
  | 6, 3 => 0xd4191629d2deea96d1229a47cfaf19ffcea83d2cce0246b1cc39fa8bcb413f36ca011d10c9ca584fc872f5e8c7d1e885c79a7315c747c78dc62e3ea9c3b07b47c30078b2c28d1a22c0400244bea2891abe66fc16bd4a6355bcda4e93bcad567cbb9ba8cabb3a59e8ba271f44b9f5ec8eb9d7929eb9244aadb916002eb88e7d9fb6cb362eb6ae9b28b3c83959b39f199ab2f00c3ab2b87f38b29a675cb28a5633b26930b2b0f3a845b0c2758fb0b7eccbaf9bf0daaf93ea70af538abaadf05bd0ad54f17bad39bea2ad0b7792ac7f6df1ab745361a97ff0a3a95ca7daa92b7524a6b441c8a4e5cfaca48f84a6a41346b2a403bdbda299ad30a292d48aa02e1763
  | 6, 4 => 0xffa517e6feb5ff2afdfd34e7fddc0404fd4f6edffd433cf2fd38dddbfbc51578fb7cee0bfb407617fafa2682fab0aa91fa9491ecf9219bcdf89ee378f70f6671f64e657ff60067abf55cbd12f5584717f4d7710ff469e384f438b0cef416a3faf34d38eef2da33f1f2756c0eeff19a92ef945754eeda13fdede81514ed2bffb1ecbf56b1ec84f775eae7ff0cead57825e99c12a0e96adfeae7de3c41e7c8fadae707fc9ee640298ae36f554fe276f2b0e171decde12916b5df9bec01dec720cedeb8ba73dc5800a5db726faadacb947adaa5b390d8d19b36d8a06880d88a11b3d7c1ea25d70f1a9dd6177c6fd54d5e5c
  | 7, 0 => 0xf9219bcdf438b0ceef945754e96adfeab9f5ec8ea4e5cfac8159b529616ad6cd4a759e842957f7c720b8053b12ad228502274ca8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3080800c410100100202003104080007081000081010000c2040032440400010810000e101001082040000000800640810000a102000142020000000400608810000210108192402002004080002080410c12020010a200000284000003080400c92010008020000000000000108030085200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x21928380040008020cc4000a41804008c2018041
  | 4, 1 => 0x400e33150719c401944020020008095080901ce6
  | 4, 2 => 0x2810610009008040016818088190030008408000
  | 4, 3 => 0x10e0300a7
  | 5, 0 => 0x738537084c908b1109d2088f1809e53380d33027
  | 5, 1 => 0xa1cc72c043136a23184111e4710e92118c90b44e
  | 5, 2 => 0x204223c685700f0b1a25bc21408ac128862138f2
  | 5, 3 => 0x1d58c10f52cb0ee508823b1ae928d2186a3c09d3
  | 5, 4 => 0x70982b382f1dc32a1cf73db71338cd5640a18902
  | 5, 5 => 0x7220c10942b082119de89664e1885430b2571a4a
  | 5, 6 => 0x142b560982ddc2773847118763a802a52a610847
  | 5, 7 => 0x33a423d722d898c50d41709a2b490e84cb08d293
  | 5, 8 => 0x3de4639c6ad04553b0cc190bba8cd1910423c025
  | 5, 9 => 0xd0e42138251364209c4e81cd3548b53942eb0b62
  | 5, 10 => 0x2c84780822518769188d1d0e068e067b85a0b845
  | 5, 11 => 0x6b841108b7388e2968501584299ad50d845a0a74
  | 5, 12 => 0x8c2da1f62b827189c20e4464914c7584e66de0
  | 6, 0 => 0x17052aea422cb327484210a5913c42149ce73852
  | 6, 1 => 0x14bb3c884e6c8427424214a5614a92bb4429084e
  | 6, 2 => 0x7044e119d273a3b9385d96842709ca71cac709c6
  | 6, 3 => 0x708e213a2670b52149ce709ce1bc5293a4e6ce62
  | 6, 4 => 0xa885a93247939c23044215a8e972169084e6ca92
  | 6, 5 => 0x1385270a0e76dc20ca5714b62175d0131ae1caae
  | 6, 6 => 0x14a5c8caaf73a42909ce70a4e108423bab110cd9
  | 6, 7 => 0xc64270ace10e562885414a7995e4ee044274a4e
  | 6, 8 => 0x739d298b621084ee8a5295052730428085275e42
  | 6, 9 => 0x94af2135e273a42839c5148e296a42a884c
  | 7, 0 => 0xe9384274a4e14a42
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 160 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144))))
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
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 513 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 512 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 513 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))))))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 244 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 244 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
def pairsG : List (Nat × Nat) := [(0, 16), (1, 9), (2, 10), (3, 11), (4, 20), (5, 13), (5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (8, 9), (8, 10), (8, 24), (25, 9), (26, 10), (27, 11), (12, 13), (12, 14), (12, 28), (45, 13), (17, 16), (18, 16), (17, 21), (18, 22), (19, 23), (52, 20), (53, 21), (25, 24), (26, 24), (25, 29), (26, 30), (27, 31), (60, 28), (61, 29), (32, 48), (33, 41), (34, 42), (35, 43), (38, 46), (38, 54), (39, 47), (39, 55), (40, 41), (40, 42), (40, 56), (45, 41), (57, 41), (58, 42), (59, 43), (44, 46), (45, 47), (49, 48), (50, 48), (52, 48), (50, 54), (51, 55), (52, 54), (53, 55), (57, 56), (58, 56), (60, 56), (58, 62), (59, 63), (60, 62), (61, 63)]
def r1sG : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 25, 26, 27, 12, 12, 12, 45, 17, 18, 17, 18, 19, 52, 53, 25, 26, 25, 26, 27, 60, 61, 32, 33, 34, 35, 38, 38, 39, 39, 40, 40, 40, 45, 57, 58, 59, 44, 45, 49, 50, 52, 50, 51, 52, 53, 57, 58, 60, 58, 59, 60, 61]
def r2sG : List Nat := [16, 9, 10, 11, 20, 13, 21, 14, 22, 15, 23, 9, 10, 24, 9, 10, 11, 13, 14, 28, 13, 16, 16, 21, 22, 23, 20, 21, 24, 24, 29, 30, 31, 28, 29, 48, 41, 42, 43, 46, 54, 47, 55, 41, 42, 56, 41, 41, 42, 43, 46, 47, 48, 48, 48, 54, 55, 54, 55, 56, 56, 56, 62, 63, 62, 63]
def mpG : Nat := 0x3ffffffffffffffff
def pool6G : List Nat := [65125580017680]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 14
  | 6 => 455
  | 7 => 609
  | 8 => 174
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe92a7b0d2866842c83077619a6233ea8639619979d9e020332f128a2f85125b2ca953e22bcfef96224fab7c1ddb5e571bc771ce0e920aef
  | 6, 0 => 0x1eb85ef21e3308ee1e06cafd1daafb391d7e52911d6f86841d663d851c4f8d901bf8eeb21b9c1f8c1b7cda0c1b663ed11ab81e671aac41ab1a89bcee19ab60f219982c9a189320e518683401177170ee16ec6eb01600d54315b5bcbb15993f9114d2f7b214a4234014905b42136a42dd1344df791318e4bc11aac5771196a7b010d1641e0f40cd210e8e8c840df5ffbc0de2688f0d4a52f90cdeca3b0cc241c30c281c140bd6e29c0b6b7ff10a7c9b2c0a40b3cd09e179f209be47100942b701086919d6081d241a07c56c0e07294c5e06851333061ec7a906071a8103f05f1f03c1d79e03c04f7503770d5302a700e902927b0502774ee2018e002300540ce0
  | 6, 1 => 0x3bbb4e7c3abc37383aa359a63a501e9d3a4e4c7c391b1aca38c2953d3859f73137d16f1937b8307437b41bbd377081623747c532369ca721362f163d35b0560934f13ce533ac974e3281e039316ef668308d3318305a772d2ef225952eab36602dbca05a2d460b572ccb18a02c9eb2712c2846602bedc5d12bc353b02ad7ba432ad5aff62ab3b9702a702491296740422934981227799bb726f7d5d42660145e25ff640125feb06e25c887c425af214a259d9ae02577677c24d29f6723b4798b22e14b7422dd36bd228c747b228236272272e82421655f7e2158bfdf2152bd8920f6f86a209891c820250929201a57e51ef948cd1edf0d3b1ed5b24e1ec782ee
  | 6, 2 => 0x6574d1d765725084641a541a62fa5b2662a3bc48627a765762252c8961f467ed60fbb5445fbc9f0d5f7bf6625e9f01365e4db6bc5e3ae0fd5e1c50525dfe18655d8f83415cdf2a1c5b323b1e59803ff85938e1b8578309e056f5055d56a687fd5576cfb754efc5aa538997d152cae1005274964b51bb20f64fc9927b4f2f90114ec7f1b04dcce9ac4da391574cc9953f4ca854194af740144a6ca5344968147649221c7848b89e4148b27bdd4808451c4707790445f7fc1c453303df450f70e444ed9753439f6ebc436a90464262fcbd425f016e4226a3c4416bc0e2407601a94018e0aa3fc9e8523fb747183f1e3b8f3ec4cd0e3e962a593daacb323c359400
  | 6, 3 => 0x8aa13e2d898f74268874d7d587347efa86da308b8679e09785cfc3af856f9aa4856f5be2855f036e8557aeba84487ee1838f098c8158428080de945c803b570e7fc5e8607f6098547f41ecc07e8f34fa7e4df9707df292c87def174f7d74637f7d60864e7c6c15fd7c54fd4d7b8c8bd77b348e857b0506d37a11878579b133277776d014774973877704037875350f91747f50dc7452eaad73f0d8ed7397e2387273e3b771ea66dc7025245c70214ac56f36af1e6e5724f86e097c966cb379da6caa31976c77423c6c2407336c2235126bcbea5d6b6806736a99a63b6a89b3546a471a20699afc9e67fd8b1f67fc82d3673b858c669d2d48667ebd3865a41663
  | 6, 4 => 0xabef46aaab87260aab4dc883ab4d7e06ab1f9058ab0573a0aac31880a94ab8aaa91d5c1da6ff52c9a6ca2ff0a6676ca3a65e8d11a6533972a5b84c07a5820b2ea4af4d8ea2ff1743a2082ba6a1dd08b4a1d2ca60a1a664319f8e79029f759d629f6cd22d9f37421c9f140f3a9e5ac0399e1817279dbee2009d9fd2f39d839d279d72ec449d5369cd9b5bad729ab6d30a9a7b1ac29a35e86e99da512799d20484998d9f9899179fc898e8c0d396c205279577921092a4c2c1925a313e92376b4e91f34af091dea85b91b4079990219f528f4176b68eb312b28ea56b838e91d4568e8da95f8d0623b48c95ff338c864e638c1aebb88bddd1758b2c06f38b0cfe3f
  | 6, 5 => 0xd37e4266d375c818d3240212d3225edfd300935cd26a8cbdd1b7cbd5d14c0bc3ce80244acddf4c90cd57bfe0cccf645fcc8abba0cc09d104cbae39bdcabca969c8a4a4d4c7f0896dc7e3beeec78015b0c707c38dc6e624a4c648db87c42926f2c41f3115c3e3198ec316e393c3126884c1afd469c19f3d33c10820e4bf99fd80be9ee318be9668eebdaed10ebbf2f7e6bb5823ffbb52c56dbb2a1e72b8953472b8638784b7a3ac45b6f3c013b6da4b92b5e17cb4b57faa76b45c0315b42b7a78b40e271cb3aa4332b2cdc14fb2c6ee1cb2b27cf2b1d25d17b115d556b0f1e7b6b0bf8aa1afab0b66aea75069ade65322ad7a8467ad0d3493ac72bf77ac18c3e5
  | 6, 6 => 0xfc1d887dfbe3fa4cfb8679fcfad6480ef9973a58f9701c44f901c760f7f8df4ef79d8584f6949af1f641a674f5851674f52ebca3f3a37ee6f2b1ebd0f1f84b9cf0c5b3ccef75b895ef71defeef058873ee2a5d94ecfe0708ec040e13eb5a1b24ea4a6865e9a8f176e7d7785ce753930ce74c990fe6f3b19ae668f9a1e5e20fb2e57d78cae5058dcfe4c2e4bde469af96e42cecade41db9dae3ab8912e3a645ade329e21ee2d03aaae2937337e1ce3c1de17ef3fce16ac174e144fc26e0ab2ef7e04d083edfed5a42dfc26d5edefd2283de77e4a2ddc32f40dd6ce48bdbfca872daba91e8da9af9fed8e66236d82c9285d72d2913d6762233d40d50d1d3a6b2f6
  | 6, 7 => 0xfff15887ff52a557ff3ea0c1fe64a34efd851928fd046914fc88e031
  | 7, 0 => 0x1a0a201f197544f71974ebbe18d128cc1855a923181b6ec817803e9d16e4b5ab1682538b16749e4c16345c8615e5311a159e41e51585bdc91551c7dd14a500091329c81612e6d715128e14221237688b1231c29f1194d57e1150714011466a2f106c5f9a105a4bc7103915950f20ffba0e44f8140dcf7c3c0daeef0b0d938ac30d42f2870d2e7db60d15a31b0cf20c9c0cdf0e9d0cd4b9400c7d955a0c2d1daa0a49c2db0a35091a0a08f3f708fc7605082d6e1307637d58075c90200728868106d33f7406cf00e6061ec7a905fd868305ab6a7704b9ec7204715e1603ab0414034aa84a0303aeb602c7e1c60263fddc0207ae4700983ee90079882c0010041b
  | 7, 1 => 0x395f96ae393fefff391f6c3e38b5cabe3872f20837a32bda3749f8bd3729f27336f250493690e87b34e1be41345e2b7a3431931833e1110033a0e941337098c0335c9f803344a17a333fecef31f3ad76318e383a308a8d7e2fc1b40a2f8bb0982f45ff362f27ccae2cc1cb2b2c2a2fcf2bc22bc02b6d142c297400f82963dc9e2920d6ee28f04e5127d5907a27ac576227872db9270e4d8b263b31e1260f3a9b25897d4e2577677c2520386424fe88972497a92924236ae322a39c5a21dc168d21c8f19c1fb5a0c21ec782ee1eab3bf91e85d81f1de93ccb1dd180501c3e9a191bff6b811be4486a1bcfa8c11b7a5ef31b61c5881ab4cb981aa51f3a1a51c6da
  | 7, 2 => 0x58c2049758ab8d1057258dfa56f5055d55f4ccc555a9739755784b9c5557dfda554a307d549473ae542533df53c070b153642033532862f0528cf084525b11f8524b30b652131f6c52084b2c51fb152a5170136450b3c18d4e2b846c4e089b954de64c624d3751584d194e6b4c6a110a4b8c9db84b86d5504b5a26174b550f714b0db7cb49ffafd249b1cb3f4910e1cf480d5db04808451c46f8474e46bb5e88467542df45eb319d452dec8244d2e44d44bb846044828ec6433c1b4c4313793942f9159c411de7c540d334b640a1669c40496947400269673f081b8b3e6fe7d73dc733513d9365f43c7bdb083be2d12f3b9f59253b1c19073a2919be39f7320a
  | 7, 3 => 0x736a2c38717d774a714ceead70827fab6fc2e55f6f9816ec6f6ddda66f508a4a6eec8df16ebe587b6e805e106e7408676d72199c6d4190ff6d1b550a6cba08316bcbea5d6ad9b6196ad93c0c6abaf32d6a471a2069b06abd697efa2a691de15366606e586653a3d9662141df65e93dc065c7f1e165725084655c4e5a652bc5bd64e783b4647c4de664097496632a33a462626a1b6241b5f761c69d9161959ca0615f992e613ec25c613d7e4b609ba3ab603fd012601f625a60140768600a5ee35fb3bc025f165cf25e81d00c5e2b0c335dfc82eb5da44f3a5cc5a5c95c6f0df45b60eb4b5b323b1e5a79a54a5a06035559d397da59c808ea599d236758eb4196
  | 7, 4 => 0x8e7c98558e42f68a8ccafa828bd8ba188b55b5f888eea6bb8813295a87954936874a584a87347efa862496c98623d3ad85695839855f036e84e3490d8444c2a6841371a882fb984d829b3c83821875ff81704eb8816e26478147aab080e3c6c680d3e75480c510098080ab1d805cf5f7800315897fca39d47f348d087f1dbf9e7eed37017ed849657e3df9a07df4c6537de629e77d384bf87bb93fdc7b9edc3f7ac25a5c7a02aabd79ef6f1079c81d30799ec6d37941415e792a76d37901513c78ef2fea789e7b0c77d8b58c77b386e277ade22e778e151276f1123b76dd16df766953837665cece759c7fcf75482a5074963ae5747f50dc7452eaad738a3282
  | 7, 5 => 0xa1f43093a12caac6a0ba2447a0b0d0eba07e6570a05ae9489fa3366c9fa0f45f9f6f4fdb9f67cab99f37421c9f07ba299e77f35f9e5ac0399e2dbe589e0214fd9dfed5da9d39d1049d00bb7c9cd4d4749cd488399caed7489c8009d79c7f14889c02ad709bf290959bd8f2ff9ae77c9a9a9d4eb79a35e86e9a24b0be9a00616199e488ff99428cac9937be1a99179fc898f5fe4c98b9ce0b97bc239597173fd796e3c84d96d0bc3e964f907695cf5056957001b3956b6c6c95302760948a0f56941f45fe93d933dd93c41c0193593a8c934ff48a926dcf8d9231a2e691ffdd079187fcc49180cfe59093149b9033b5248fcb549d8fa77c5c8f4ddcde8ea38c20
  | 7, 6 => 0xb979adf7b9720104b9238bb6b8908438b8679c3bb8644295b7da53abb758a4ccb7283773b6fdd1c8b66db2f5b5ff4747b5a0a8acb5692611b53d2ecbb44f10f7b42b7a78b40e271cb34d471eb331a539b3314c00b320141eb2d6c33fb2a312aab2908128b2466a4caff56afdafbb9781af96d8deaf5a27acaee5e214ae732135ad7136f2ad5c62cbad3be70cac4fc60cac4bb155ac2a5629ac0816faabee24d7aadb85f3aa28bfdcaa233dedaa16ac09a988d27da97fbb0aa8c71168a8442ce6a76b4f4da719efdea71975d1a6ff52c9a6ea9da8a68d0905a6533972a617e03fa559407da54714f0a4f18a74a4d35194a406231da2785d63a23614c8a224c0cd
  | 7, 7 => 0xd7120befd59f3171d588a78ad54e59b6d52765ebd51d6919d4f171c4d4f151f6d4e45749d4138bfad300935cd20f8a1bd1c7e360d1aadb8dd18f4277d176bfb4d130e37ad0c0a79dcfd785f5cf91bb8acea6fa47ce95b829ce4016cccd5c0526cd2585cccd197cd1ccce8c07cbe8bc9bcbb5f042caea07e8caa5a3aaca9b9c99ca7b84e0c9875b42c9025f78c818f3ddc7d4609cc7a338ecc76aca4fc6af14d6c4c0b25bc4aa4648c4927c81c46e9559c3fb7c9bc395e637c31efab8c1d9b175c1438dfbc13fe9b1bff1fad5bff01eedbf1f9e0abf1f539ebf139d0abeab9042be42d1bbbe38e2a8bd692db8bccc3fbdbbcc6f41baefed5eba68d39db9ed7153
  | 7, 8 => 0xf0c5b3ccf0ba83bff0b6b375eff1d98befdaafc1efafc2ddef0690bfeee34c6feebe71dfee466f4fee2cc9b6ed01c9b8ecc5cb2aec87d0bfec7a71c1ebd712a3ebc159e9eb7e1f2aeae36aa4eab35afaea4e9f6fe9b170b7e985868ae818f2fae76c92fde6f3b19ae5fd372de542f83be522c0f5e518861ae4c24696e42cecade3c556fbe398d376e3814c96e32ad76de2eeba90e2d452cfe2bc72ace2b90f08e283c095e0e630d9e0b9caaadffb111edf90644bdf5269e0df44f0fade91cd35de77e4a2de3eef08dd4d1724dd34b1f9dbff3966db34dcecdadbdb6bd9edc432d9ca3983d9a4f755d95feaead8efb4f7d8edb7a0d80d915cd7db0a89d7c698f7
  | 7, 9 => 0xfea4321afe42c9bdfd145bfcfcaa14ddfc914db6fbe7fc61fbc60337fb7bd62efaf9de8dfac0f34cfab6d8ddfa5d4e62f9701c44f918b169f90c7982f7fdd440f7c46fa3f760af7cf7153a95f67e2edef62dab18f545a6acf52ebca3f4714b71f4399e49f41c0488f3f82decf3e6b4a2f3a37ee6f2f55546f1de31ecf10d62def1094e27
  | 8, 0 => 0x5547c2ff53e9ff7853ad13b6538b1ad852bef5e25111b3844cae6cf64b550f7148a30f484541e84844aae862409f8ab43f7906173d99f5103ce7d84a3cc117773b6da8693a9cdd1a3a2919be392a12193889bf723749f8bd34bd92e33357dd27325683a6304644a52f8bb0982c9d909e2ad2a9b428a5bcb427c93ad126c74c0625211cc724fd448624ba3ed622d42c942085ba6f1eb180c41c7f660e1c1a73291b96e8611ae554351ab4cb981a93f4c6196939d2186b8f5c180f157b17802805161ad833147387c8131d3b5412b53745108a262d107ac0640f49ff2f0ecd7e060e9187990d7a66490d2e3d660a9f6c0306d33f7406940e550306fda902c7e1c6
  | 8, 1 => 0xb7f96484b40c0b47ad7136f2acd99b96ab858806a85bc329a6ea9da8a5dd0329a5cfa42ba38fee89a304b735a048e4049f574e1a9cee05e09b0132a198a79c4a979421729660873495cf505695546bd092e1305c91ffdd07911bcb6190c13cd3909701198ef463db8d8425078d29a2818b1d15ca8ae474e18513d73f83b31a7d825791e2816c4ed88128f3f37de7aeeb7dc3c7c37ab727867a98c065779b444e752fd4817278be2071bccea56ef5db166d6359866d16df326c86d7a36c867e6a690b8184684ad96a654357416430b85d63e033f7636bde7360f5b64260c081b76091d25860548533603fd0126001d5a75b8b47325a0f56b158bcfd2355fdc57d
  | 8, 2 => 0xfffdfc59fc68aba3fc4e4806fabb6945fab21684f99e9bb1f85d4df5f8437cc5f71c65bbf6b00b97f3c7c4c5f28c5bebf04782b3ed6973f8ed36436aec7b5624eace13c6e9f6ba3be2760958e0637ff5dfcb65f5de53bb01db1e2406d6a4388cd5f72ec6d5549debd35f5289cedaf033ce63f497cdc8ba32cc3c097fca8c625dca5896e9c98e47ffc724aea6c6457565c634e73dc629ebaac5825014c182a07dbeb9a4c8be769f18bc58e120bc41653bb9ed7153b9653685
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de8e0e302e5f2c308d43a869fc02871debc1d1430b40748eeb03b1c5fa5d0888ea42346308ff96af677cbd18246d957713d084ce719570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeee00eeeeee00ccccccffccccccff00ff00ff00ff00ffffffff00ffffff00ffff00000000fffff0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0ff00f0f0ff00f0f0f0f000000000ffffff00000000ffff00ff00ff00ff00f0f0f0f0f0f0fffff0f00f0ff0f00f0fffffffff00000000ffff0000ffff0000
  | 0, 2 => 0xff000000fff0f0f0ff000000fff0f0f000f0f0f000ffffffff00000f0ff0f0f00ff0f0f00fffffff00cccccc00f0f000fff0f000ff0000ffff0000ffff
  | 0, 3 => 0xfafafafaaaaaaaaaf0f0fffff0f0fffff000ff00f000ff000000f0f00000f0f0ffff0000fff00000ff00ff000000ff000f0f0f0f0f0f0f0faaaaaaffaaaaaaff
  | 0, 4 => 0xffffffff0f0f0f0f0000ff000000ff00f0f0f0f0f0f0f0ff00000000ffffff00ffffffff000f000fccccccccccccccff0000fff00000fff0fff00000ff000000
  | 0, 5 => 0xffff00ffffff0000ffff00ff000000fffffffff0000000000f0f0f000f0f0f00000000ff00ff00ff00000000ffffffffffffffff0f0f000000f000ff00f000ff
  | 0, 6 => 0xf0f00000f0ffffffffff0f0f0f0ffffff0000000000f0f0f0fff0f0f0ffffffffff0f0f0f00f0f0f0ff00000000ffffffff0000fffff0f0f0f0f0f00000
  | 0, 7 => 0xf0f0f00000000000fff00000fff00000ccccccffccccccccffff0000ffff00ffff0fff00ff0fff00eeeeeeffeeeeeefff0f0f0f0000000f0f0f00000f0f00000
  | 0, 8 => 0xf0f0ffff00000f0f00000000f0f0f0f0ccccccfcccccccfccccccccfcccccccf00000000fffff0f000000000fffffff0000000ffffffffff000000f0000000f0
  | 0, 9 => 0xfffff0f0000000000f0f0f0fffffffffffffffff000000ff000f00ff000f00ffaaaaaaafaaaaaaaf0f0f0f0f0f0f0f00ffff000000000000000000000000ffff
  | 0, 10 => 0xfffff0f0ffff000000000000f0f0fffffffffffff0f0fffffffff0f0fffff0f0ff00ff00ffffff00fafaaaaafafaaaaa0f0f0fff0f0f0fff000f000f000f000f
  | 0, 11 => 0xffff00f0ffff00f0ffffffff000f00ffaaaaaafaaaaaaafaf0f0ffff000000000f0f00000f0f00000000ffff0000ff0000000f0f0000ffffffffff000f0f0f00
  | 0, 12 => 0xffffffffccccccfffffff0f00f0f00000000000f0000000fffffffffffff0000fff0fff0000000000f0f0f0f0f0f000000000000fff0fff0ffffff00ff00ff00
  | 0, 13 => 0xf0f0f00ffffff00f0f0f0f0f0f0f000fff0ff00fff0ff00aaaaaaaaaaaaaaffffff0000ff000000ffffffffffffff00f0f0ffff0000ffff0000ffff00000000
  | 0, 14 => 0xff00ff00f000ff00f000ff000000ff00ffff000fffff000ffff0fff0fff0fff0aaaaaaffaaaaaaaaffffffff0000000ff0f0f0fff0f0f0f000ff00ff000000ff
  | 0, 15 => 0xffffffffff00ff00fffffff0fffffff0f0fff0ff000f000fffffffff000000f0000000ff00000000ffffff000000ff00fff0ffff00000000000fffff000fffff
  | 1, 0 => 0xfff0fff0ff00ff00ff00ffffff00fffffffff000fffff000fffffff0ffffff00ffffffff000f000000000000000000ff0000000000ff00ff0000ffff00ffffff
  | 1, 1 => 0xfffffffffff0000000000000000f000f000f000f00ff00fffffffffffffffff0fffffffffff0fff000000000ffff0000fff0fffffff0fffffffffffffffff0f0
  | 1, 2 => 0xf0f0f0f0f0fff0ff0000000000000f0f0000000000ff0000ffffffffff00ffff000f0000000f0000fffff0f0fff0f0f0ff00ffffff00ff00fffff0f0ff00f000
  | 1, 3 => 0xfff0fff0fff00000ff00ffff00000000ff00ff0fff00ff0fff00ff00ff00ffffff00fff0ff00fff0ffffff00ffff0000f000f0f0f000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8161501005140c0a010050908130100512080206005080e11010050f0e0100105080f0e01005090a01000550d080201005030c0b0100509040a01005090802070650302010005504030201005
  | 6, 0, 0 => 0x90801001928627080100192660904082501006080c010019246230408020100609080c0b0100609080c0222006090402010021614080c01001960420020e01006091f020105106091e1d01001c609041b020100609081a010019609080c01181960908020618176
  | 6, 0, 1 => 0x90438010037608020e0600176360e010010266043508340100633040801002c6040832020100631080c300100609042f0201006092e08020100609040806001962d0402010010627040801002c609020100102b608010019172a6290801001905609080c0a01006
  | 6, 0, 2 => 0x80c34320100604080201004361404080201006080c020100426090801002c1760802010041176090834010040608153f010017609043e01001960908023d00176080e38010017609043c020100629083b02010060908023a0617633040802010060408023901006
  | 6, 0, 3 => 0x4010019102a609080c01004a60938010005376081f020e01176044902010048609081d0100196080c470201006081a0201002a60802010026466093b0100191060908024500176080c0201182a61a020e0100106090408024400609080c15011860902060010176
  | 6, 0, 4 => 0x90852020117608150100172a6090c01005110609080c340118609081501005064f0201001026604080e01002c6080c1e01004e64d04080201186090201004c106080c1501002460908300100176080e01001926609040802014b63508010019176080c1e0e01006
  | 6, 0, 5 => 0x8340100172a6490201000548604153f0100106040e38010010609570201001760c023f01001060c02010010566090834150100655080c0e010060954380100266080201000543604080206002a614080201000564d0802010017609040815060060853020100246
  | 6, 0, 6 => 0x9043001001060435010019106041f020e01106080c340e0100609040201005a635080c020118604020e0100596043e0201002a658080c0100196081e0e010026609040834060064d080c02060060c1f1e0e0110601001905102a6090401002c1060402010010416
  | 6, 0, 7 => 0x5e080c0201006490c0b0100486043508020600609040802015d64d04020100106085c021d0100609041e01001c6083b0e01005b63508150100176090452020110604150100102a6095302010010608021d01002a60e38010005106080c160201006020e1d0100106
  | 6, 0, 8 => 0x95202010510604353e020100608023901001760458080201006080c0b0e0100609300100051060c020100106166035020100106270802010017635083401001761f020e0105106083202010017609081f0201266092f020100176090806001917609045f0201006
  | 6, 0, 9 => 0x270100191026609081501006560802010017246090c0b01001060435150100106080c010019566140c01001910664490c0b01006091a0100191060863020100176090c010062106090802011817614540c3801006091e0100051c64f080c1e010065c02010010266
  | 6, 0, 10 => 0x46302010010609040201181060904080100516080201004e176290c02010010608020600172a608020e0100176090815060017631020100682662704020100106310c3001001064d080201181760408020e01186670408020600666080c01005b609080c0206186
  | 6, 0, 11 => 0x57020e01001760c1e0e0100106091d0100191061a020100102a602010010264660402010010246270201000510609080c023a066096b02010017609080f02010066a3502010010609083406001764d040801001960904690201006080c020e060066449020100176
  | 6, 0, 12 => 0x550c0e01001063508020600176090802015d1764d0201001017604020e0100106046b020e01006096d15010010636080e010017609083b0201006040801002c2a60c1e01004e106081e0e1d0100608010019262a609040802016c609083b01002c60e01001910266
  | 6, 0, 13 => 0x9040871010064d040815010060908020100706311a02010068609040834010064d080c02010061e0e010010266090c0a01003765e086d0201006080e380100266080c0201006f60c0e15010010604085c0201006040201004e106095f020100176090c6e0100106
  | 6, 0, 14 => 0x5c021d010010636040e01001064d0408340100604350801002c60c0e01005b106021d0100102a629083b010019609083001002664f08020100176085c02010005633040801001960201004e051067204080201006081f020e012660408020100616080c3401002a6
  | 6, 0, 15 => 0x80c0b01002a6090475020100609080c250100623080c0201006097415010010604080100192460904080201736091f0201102660904080b010060908010019176090408022200608020e01181766708020600176090408010062609040801181960908520201266
  | 6, 1, 0 => 0x8023f0100176290408020100609770201001064d0801001917600030c0201005090201181017635080c340100633080c01002c609080100620560908010051176360e01000510609080c06001962d0c0201001064f0c1e010010627080c01002c608020e7601006
  | 6, 1, 1 => 0x2708020100266790c02010010609080c024400604080201182a60469020e010060904010019106090408150118609046b0100196090402010078614080c020100604083432010060408020100426090276010010609080b010005633080c0201006044f020100106
  | 6, 1, 2 => 0x97a08020100600090c0a01005080c0e01002c6090401005110609040834011864d080c020118609080c02014b604081501002464f0201000510608020100172a62908020100056090815010017604081e0e010060908020100286020e01001017609040801004a6
  | 6, 1, 3 => 0x4d040802060060c020100104164d35080201006081e0e01000560c153f010010629080c0100626270801001917609087101001764d08150100176096002010010604023f0100106090f020100106080c0206002a609083401001764d080201007b609080c1506006
  | 6, 1, 4 => 0x4020100102a6046b0201002a609046b1501006090802110100609080118191767c040802010064d08340100176093b0201001060408340e0100604350802011861e0e1d010010601001910262a609080c34060060458080100196090c01002c1065e080201004c6
  | 6, 1, 5 => 0x802010017466080c7d0201006090201007010653020100102a6644902010026635080c020600609043401001060e380100102660c150100102a6090802017317604080e01005b6080201004e266045c0201001060408160201006350c0100191063508020100176
  | 6, 1, 6 => 0x954380100176091e0100261c636080e01002660904200201006097e15010010609520201102663104020100686080e01005b0560930010010266290c0100191065c0201000510658080c02010061f020e0110266080e010019176140c3801003762704010019106
  | 6, 1, 7 => 0x31020100056860402010010466080c020e01186030c020100486090802060017667080c0206006020e7601001060c0b0100102a60904080206186230c020100106350c150100106270100190510608020118172a6090100191017609081501181760834320100176
  | 6, 1, 8 => 0x80c0201005660c02010010436140c0201001064d080c0100196091a0201001064d080206001760408020e06006093e0201001764f08020100266080e1501001767f3502010010604633e020100609086e0100176040e010019106081a020e010060908340118176
  | 6, 1, 9 => 0x80c1f1e0e0160915010010176041e0e01001060902010028106040802010041627020100102660e010019051067c080201001760c02010010246090408023d00608340e010017664030c0201006350802011817609081f0201176090408023a0660201000510466
  | 6, 1, 10 => 0x90853020100604080201006f6040e15010010608020e1d010060904020100806093401001017609046e0100106097a020100106080c01002c2a609040802450060904020600106081602010017609080c02016c6096d020100106043e020e0100602010010172a6
  | 6, 1, 11 => 0x350802010082672080c020100608020100702a6350201001017609540c0a0100609021d010010604083401002a64d080c150100635080201008162d0802010017609041f020110608030c020100609080c34010064d0408020100609040201005961e0e010005106
  | 6, 1, 12 => 0x4d080c340100683080c020100635080c01002c6085c0201002660201004e1026633080c01001962904080100196
  | 7, 0, 0 => 0x9540c020100107044f080c02010070009080c0b01006000435081501006080c010019102a709040802010065708490c02010048784080c020e0100709080c02011817709040201001910764090c02010010764096b0c02010070009080c01006266a090402010010709040801001910700360c0e0100106
  | 7, 0, 1 => 0x9600802010010729080c0201005b70908020e01002670935080201001770960086b02010070904020100102a70908890c020100788090c02010010709540838010005709040887020100708860c020e0100708740c02010061764090c3001001070904850815010070908020100177b7090802150100177
  | 7, 0, 2 => 0x7e2d04080201007004f0c0201001060029080c0201006080c020e010017764080c0201008a731090c01001910709041e0201001076409020100102670904083e0201007080c0e380100107090201001905107090834020100177002704080201006870c020e0100107090801001905107090408020600177
  | 7, 0, 3 => 0x902010005102a7090408150100107080c1f020e01107006a350802010060c1e5c02010010709080c01001948709080c0201005a70004086302010060c1e020100102a70904080c0100517000904080201186080c020e0100597083e0c0201002a7090c0100195b1070954020100102678b0904080201007
  | 7, 0, 4 => 0x9043502010010709080c1e01001c700080c1e0e0100609080c520201107091e0201000510709080c02010082709080201006826704080201002a8a709040215010010709080c30010010700040802010024600270802010005604080c023f010070009080201001767e4f080c02010070408020100102a7
  | 7, 0, 5 => 0x9740c0100191070908740201001770908490201002670004080201004e60802010005102a7040c020e01001073109040201001070904080201001c709083b0c0201007004d0802010017604087463020100709570c0201001076a090408010019708530201002a8a7097e080c01001970009080c0206006
  | 7, 0, 6 => 0x40874020e010070908020100051c78c09080c0201007080c0201002a487090c0201001021708530c0201002a70904080c34010070009040201001060435080201001070009046b0201006090408020100487006404490201006640904540201007310c020100102a708020100052a8a7000901001910266
  | 7, 0, 7 => 0x644902010005609080c0100192c70954080c1e01007003604080e010060908860c010019700080c0e01005b6097e0408020100709080c0201008d77f0c020e0100107000c5c02010010600080201004e0560460350802010072704080c010019700090c150100106000457020e01006310902010005107
  | 7, 0, 8 => 0x740c020100102a709080238010017764090408300100709080c01001917700270c0100191066a09080c3001007640c020e01001076a04080201002a70904740201001076a09040815010077e080c0201002a727080c020100107097e080c150100736090201001026709080c020100377090802010005487
  | 7, 0, 9 => 0x4080c0e010019709080c0b010048700350c02010010609080c0201008e704080c02010046700090802011817600310c020100686098404080201007040887020e010070036080e010005609080c69020100788090408020100709081a02010010708630c0201001070002010010262a6540c020e0100107
  | 7, 0, 10 => 0x8860c0201002a70904540c38010078809080201000570954080c01005b77e35080c0201007860c020e01001070904080100195b76409083001000570904080201002c709086d0201001070904088602010074d090408020100700044f08020100609080201001926731080c02010048709080c1e0201007
  | 7, 0, 11 => 0x4f080201000566409080c0b01007000c0e0100191060008020e0100176090402380100107080c020e010081709040c0100191070908020100262a7080c0201004e1076409080c0100627000c0201001046609020e0100102676a043508020100709890c0201001075509080c0201007086b0c020e01007
  | 7, 0, 12 => 0x908021d0100107090c020100108a70904086d1501007090c020100105a709080c340201007090457080201007096b0c0201001070904080c020600709080100195b057000904080100516080c020100172a76431080c020100709081e02010026764490c02010010709080c1501001778f09080c0201007
  | 7, 0, 13 => 0x9083b0201005b709020100106826704080c0e15010070902380100051070990080c020100709600c02010010709040874010019709080c340100177000902010010176570c020e010010708020e0100102670904080c6e010073109080c0201007000408023f01006090c020100108174d0408020100177
  | 7, 0, 14 => 0x4020e01001060957080201000570904080c1f020170992080c02010070009083b020100614080c020100377544f0c020100107097e08020100177090c1e0100101c736080c0e010010709910c020100107097e540c38010070009080c01002c6000c1e0e01001067f090c0100191077f0908020100177
  | 7, 0, 15 => 0x80c020e01008d709540c0100191070954080201001770975080c02010079409080c02010077f0408020e0100735080c020100177040c020100102a709080c0b020100731090802010026709490201001026709040c15010010764090c01001910764090802010017709080c0201009370904020100101c7
  | 7, 1, 0 => 0x27040801001960c020100102a48729080c0100195b723080c020100507640408020e0100709080c1e0e0100700090c1f02011066a080c020e01007080c020e01003776a0904086e010070960080201002b70008530201002a6090408020100247000904083401006004d080c02010067e0408020e01007
  | 7, 1, 1 => 0x9088602010017709080c0201002b74d0908020100177097e040201001076a64490c02010070029080c0100196045408020e010070408740201002a70904087415010077f09040201001070902010005101c7080c0201002a2477f09046b0201007097e3e0c02010074f080c02010010700020e010005106
  | 7, 1, 2 => 0x9080c010019817840408020e0100709040802011817764090402010010709543e0c0201007080c69020e010076a090c0201001076a096b0c0201007090c0201001037709086b0c010019709080c02010078700097e0815010062d04080c020100709540c1e01001077f0c020100102a709860c010019107
  | 7, 1, 3 => 0x3109081a020100709080c020600177000408020100466090c69020100107540c020100102a75408020e010005708630c020100507080c1e020e01007640c020100102a70023080c020100600270801001905609045402010010709080c0201006570009080100191766408020e010005704350c020100107
  | 7, 1, 4 => 0x9080c0201009577e2d080c020100709048602010010709540201000510704080c0100192a7640408490201007090201001910267090c1e0201001070408020e010017700090c38010037604350874020100709083b0c01001970004080e0100196090801001910267640902010005107090408020100687
  | 7, 1, 5 => 0x45708020e0100700080c02010043655090c0201001070014080c0201006860c020100102a70904080201008170904080201008a73609080201001770009080c0201186000904543801006080c020e01005070904080201001072308740c02010070904086b020100709080c0201004c709081e021d01007
  | 7, 1, 6 => 0x4080c0e380100709040802010082700080e0100190564f080c020100377080c5c020100107090c0215010010731080c020e0100700080c0201002460902010010262a7090402010010177090802010005687090460080201007086b0c0201002a700090401001910609080c150100107000802010005466
  | 7, 1, 7 => 0x97e04080100197000904080206006090c0201005010764310c020100107091e020100102670904080c01002c76408490201000570908530201008a704080c020100417000c010019102a60008020100172a604080c153f0100709080238010026700090815010017600490c0201004867f0904080100197
  | 7, 1, 8 => 0x9010019051065708020e010005704080c1f020e01700096002010010631090c02010010727080c010019107000908340100176640904080100197000904086e010066a09080c01001970908020100058a709080c01001937700095438010005609350c020100107096d0c02010010704544f080201007
  | 7, 1, 9 => 0x9080c02010048709080c97020100731080c0201006870904080c520201704080c1501002a709080c0201009670908530c0201007360904020100107090c0201005b1070009043e0201006090454080100197000c0e3801001060904080c30010070802010010262a70004080e15010060435080c0100197
  | 7, 1, 10 => 0x35080201001760004020100102a6640908010019057000904150100106000c1f020e0110609080c1e010037709080c3001004870904570c02010078c0904080201007090c0298010010735080c0201001070908020e0100177000904081f02016544f080201000574d04080c02010070908200c0201007
  | 7, 1, 11 => 0x9040802010037700090c1e01001c63609020100051070904080100192c700090c5202011060904743e02010077f04080201002a70954080100190570499350802010077f090408150100794090c02010010709080c1e010019700090c3001001063109020100102670908020100261c70008020e0100266
  | 7, 1, 12 => 0x2010005102a60435080c15010070904080100191776404080201002a708633e0c02010076a080c0201002a7640904081501007080c020100372a76a09080c1501007090c1e0e0100107080c0e0100191070009081f02010567e04080201002a7097e04081501007080c020100104676a0904080201007
  | 7, 1, 13 => 0x908490201001772704080c02010070004350201001060c69020e010010709086d3e02010070908020100101770984080c0201007090802010005377002d040802010060904080201004070904020e010010709540c3801001070454080201002a70009080201002b6090454081501007099a0c020100107
  | 7, 1, 14 => 0x5408020100052a77e0435080201007080c1e0201002a709083b0100195b709540802010026709080c0201002c70c1e020e0100107083e0c020e010076408020100052a74d09080c02010077f043508020100709086d0201004c7080c1e0e01001073109080c01001970904081e0201007640908020100267
  | 7, 1, 15 => 0x4080c02010024700270c0201001060904080201007b709040201001068731091a02010010709080c02010080709089b0c02010070009083b01001966404350802010076a35080c02010070009080206001760408020e010010709020e010005107080c1e5c020100709870c0201001070904080c0201187
  | 7, 2, 0 => 0x91a02010010600630c02010010609040834020100709080c1f02011078b090c020100107091e021d01001070904086d02010070009080201004c60408020100172a709080c0201005970904080201005070435540802010070904081501001770004080100192a609081e020100057093e0c020100107
  | 7, 2, 1 => 0x408153f010060c020100102a8a70904080201005b7310c020e010010704080c0201004e709089c0c02010070004080e38010060009080100192660902010005106870904083401001774d080c0201001772309080c020100731090408020100709044902010010708020e010005107080c020100502a7
  | 7, 2, 2 => 0x6a0908020100177090c0100191037709080c02010021708200c020e01007099d0c020100107080c020e010048709081b0c020100709540c3801003776404490c020100700096d0201001067e08630c02010070008010019052a60902380100102670009040801002c631080c0201002a7000408020100416
  | 7, 2, 3 => 0x90853020100664490c02010048709080201005b05700080e38010005654080c0201004371454080c0201007000c0201004e10604570c020e0100704350802010017700090408300100609080201001917700043508010019631090802010005709490201000510774630c0201001070004081f020e016
  | 7, 2, 4 => 0x9045702010066a09080c6e010070908020100174076a0408020e0100709080c0201002470009080c34010063609080201002677e080c020e01007090c020100104873604080c0e01007310c02010010687004d0408020100609089e0c02010071409080c02010070009040852020160004081501002a6
  | 7, 2, 5 => 0x908520201056090454083801007090c1e0100191070008020100262a60902010010261c709083e0c010019700090830010005600020e01001026600080c020100616740c020e0100107093c080c02010070009021d010010604080201002a24700081f020e010560908020100172a709080c380100377
  | 7, 2, 6 => 0x97e0c020100107
  | 8, 0, 0 => 0x9086b0c02010070009860c020100107006408490c0201007640954080c02010080904080c0201001780000080c0e010019600090408023801007000904080c0100197097e54080c02010080000080c0201004663109080c0201001087f0954080c02010080009540c020100107647f09080c0201008000035080c02010060064090c020100107
  | 8, 0, 1 => 0x408020e01006000908020100102670908740c02010010800544f080c0201007360904080c0201008007f09080c010019700090802380100057880954080c0201008000960080c02010070000090c010019106000009080201001760057080c020e010070009080c0201008170009080c0201008a7886409080c0201008000009540c3801006
  | 8, 0, 2 => 0x640904080201007006a09080c02010070009080c0201003770904080c020e01008007f080c0201002a700097e0408020100700000c020100102a6007f0904080201007000008020e0100056000009080c1f02016000009040201001060036090c020100107000954080c01001970004080c0201002a7000904080c1501007006409080c0100197
  | 8, 0, 3 => 0x90408020100177090408490c020100809080c020100101c80000090408010019600080c020e01001070904080c020100108000954080201000570009080c1e02010070064090802010005700090c020e01001070054080c0201002a70064080c0201002a700090454080201007000435080c020100709080c0238010010800000902010005106
  | 8, 0, 4 => 0x6409080c0201001080908740c020100508003609040802010070009080c0201005b77f09080c0201008180000080c0e38010067f09080c020100108000009080100190567f09086b0c020100800000960080201006003109080c02010070009490c0201001070009086d0c02010070009080c0201005070000080c0100192a600090c02010010687
  | 8, 0, 5 => 0x4350802010060904080c0201002a80009080c01001910700090408020e01007000954080c38010070908860c020100108000008020100052a60904080c0201001986a0904080c020100800360908020100057000009080c5202016000009080c3001006000004080201002a60954080c020100108000009040815010060000080c1f020e016
  | 8, 0, 6 => 0x8630c0201006090435080c020100800090408020100107008b09080c02010073609080c02010010800090c1e0201001070009083e0c02010070954080c0201003780904080c021501008000027080c020100600090c020100102a76a6409080c0201008000908020e0100057000908870c02010076a7f09080c020100800090c02010019107
  | 8, 0, 7 => 0x97e080c02010070008740c020e010070009080c020100487000064490c020100609080c020e01001080000080c0201004e60031090c02010010700090849020100057000874630c02010078b0908740c020100800090802010005107000009086d02010060908743e0c020100800080c0201002a8a700080c020100102a700090408490201007
  | 8, 0, 8 => 0x4f080c02010060904080c023801008640908740c0201008000908020100190570008870c020e010070908490c020100108097e08740c0201008000904080201002a7008809080c0201007006409080c3001007000009020100102660009740c0201001070009040802010019709080c02010010688006a0904080201007000036080c0e01006
  | 8, 0, 9 => 0x9080c150100600000c020e01001060009040c02010010709080c02010019108000908740c01001970004080c020e010078b7f09080c0201008000957080c02010070009043508020100700090c023801001070009080c02010017700090408021501007000908020100052a70009080c0100195b7095408740c0201008000908860c0201007
  | 8, 0, 10 => 0x6409080c0201004880054080c020e010070008740c0201002a7090454080c0201008007f090c020100107000027080c01001960064080c020e0100709080c1e02010010800090408740201007640904080c020100809080c020100102a8097e04080c0201008007f080c020e0100700090c020100101c7
  | 9, 0, 0 => 0x80c0201002a60009040802010063609080c02010070009080c01001960954080c02010076409080c02010077f09080c020100700090c02010010600080c020e010060904080c020100709080c0238010070908740c020100709080c0201002a709080c0201001970908490c020100709080c020100107
  | 9, 0, 1 => 0x9080c020e01007000908020100056
  | 10, 0, 0 => 0x9080c0201006
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xb76ef0017efc70000d1a307f9a34187ff01fc01fe03f801ffffffff807fffff800fffce00183038ffff264c47860c1e07f03468c1f868d061e328d1ac6555ab1466a
  | 0, 1 => 0xc9931e0183078e003264c47860c100000fffffe01830401ffff80ff807f01ff800c99311e183078ffff2640387e0c00380fffffffff830400003fff38007ffe1c000
  | 0, 2 => 0x1fe000001fff264c47fe0c1007ffc9931001830780003fffffffe0c10380fc993101f83078003ffffff807af518000c99001ff830001ffc000c7ff8001e3fff
  | 0, 3 => 0xebd7b1f5d7ac519ab264c7ffe0c1e3fffc8031e0180078e000000c4780001e07f0fffce001ff0070003f80ff806001e3800366cee1e7cf87e03e8d1ac7fd5ab147ff
  | 0, 4 => 0xfffffffffffc7e03c000c7800001e3800c99311e1830781ffc00000001f3eff800ffffffff83fc0003cd1a307e1a34187ff00031fe000078ffc3fe438007fc01c000
  | 0, 5 => 0xfffce1fffff870003fff387fe0c0007ffffffffe1830400000d9b3b801f3e1f800000001fe00f801ffc00000001f3effffffffffffffffc70000064007f80c0007ff
  | 0, 6 => 0xe1e00000e03ffffffffe0c1e07f0fffffe01830400003264c47fe0c1e07fffffffffffffc7e003264c47fe0c100000ffffffff83078ffff264c47860c100000
  | 0, 7 => 0xc9931001830400003fe438007fc01c0003468c1fe68d061e33fff38007ffe1c7fffe6ffe01fcfffe002ddbbc7fdfbf1c7ffc99311e1830401fc3264000060c000000
  | 0, 8 => 0xc9931fff83040e03c00000000000e07f03468c1f868d061ff0d1a307f9a341878f000000007cfbf1fc000000001f3effff0000001fe7cfbffffc00000780000007f0
  | 0, 9 => 0xfffff1e1830400000d9b3b879f3efffffffffffff830401ffc01b007f803e007ffa346b19f56ac519bcd9b3b879f3e1f800fffce00183000000000000000000e3fff
  | 0, 10 => 0xfffff1e1fffc7000000000000000e3fffffffffff83078ffffffffc787ffffc7f0fe03fe01fcfffe003af5ac6575eb1466a366ceffe7cf87fffc01b0007803e0000f
  | 0, 11 => 0xfffce1e1fff871fc3fffffffe0ff007ffa346b1f556ac51feb264c7ffe0c100000366ce0007cf870000000c7ff8001e380000000e1e00038fffffffff807fff1f800
  | 0, 12 => 0xffffffffebd461fffffffc787fff1c0000000001e00000003ffffffffffff1c000ff93ffe1830400000d9b3b879f3e1c000000000007c03fffc3fffff807fc1ff800
  | 0, 13 => 0x366cee007cfbfe003264c47860c1e0000ff93fe01ff07fe0028d1ac6555ab147fffffce001ff0070003fffffffffffff800c9931fff83078fffc000c7ff800100000
  | 0, 14 => 0xfe03fe0180078e003200c7806001e3800fffce01ffff87003ffe4fff87fc1ffff0a346b1ff56ac519abfffffffe0c10000fc99311ff830781fc007f007f80c0007ff
  | 0, 15 => 0xffffffffff07fe003ffffff87fffffff0c9ff11ff83fc0003ffffffffe0c1007f0000001fe000000003fffff8060c1e3800ff93ffff83040000001bc7ff803fe3fff
  | 1, 0 => 0xff93ffe1ff07fe003f80ffffff01ffffffffff001fffff0003ffffff87fffff800ffffffff83fc0000000000000000007ff0000000000f801ffc000c7ff803fe3fff
  | 1, 1 => 0xffffffffff04700000000000003e0000f006c001e00f801ffffffffffffffffff0ffffffffff07fffc000000001f3e1c000ff93ffffff07fffffffffffffffffc7f0
  | 1, 2 => 0xc99311e183ff81ffc000000000000380f0000000000f800003fffffffffc1fffff006c000000f800003ffffc787fc1fc7f0fe03fffffc07fe003ffffc787fc1fc000
  | 1, 3 => 0x3fe4fff87fc11c000fe03ffff800400003f80ff87ff01ff80ffe03fe01fc07ffffff80fff87f01ffff0fffffe01fffc70003200c4786001e07f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf1e3f7fd72e5f7fbbc78f17e18305978c01fc014203f801547fffffffffffffffffffc09420005f6abbc78c0787cf9e07f0f1e3c5f860c165e32850ace554a934e6a
  | 0, 1 => 0xf1e3f7fdf3e7f7ffbc78c078000000000fffffffe000000003f80ffaf7f01ffaaef1e301e1f3e7f7ffbc783dd77cf89dd5efffffffe000000003fff0250fffe82551
  | 0, 2 => 0x3c78c078000000000f1e301e1f3e781fc3fffffff80001d80ef1e301e1f3e781fc3fffffff98305978cf1e00141f3e201540000fdaf00017daae
  | 0, 3 => 0xf1e3b3f552a4d39abc78fdff7cf9fdffef003f6bdf007f6ab8000c0280001602a0fffc0943ffe209543f80ffaf00017daae0e1cfe1e0c187e03e850ace554a934e6a
  | 0, 4 => 0xfffffffe0c187e03c000fdaf00017daaef1e301e1f3e781fc000000007fffffffffffffffe001800007c78f17e18305978c0003f6bc0005f6abbff802507f0082000
  | 0, 5 => 0xfffc0943fffa09547fff0250800000000fffffffe0000000003873f8783061f80f0000000003f80154400000007fffffffffffffffe0c1808004078005000f800550
  | 0, 6 => 0xf61c00007603bffffffffcf9e07f0fffffffe000000003c78c0787cf9e07f0fffffffe0c187e03fc78c078000000000fffffffe0005f6abbc78c0787cf880550
  | 0, 7 => 0xf1e301e0000000003ff802507ff882550f1e3c5f860c165e33fff0250fffe82551fe1ffebffc1ffeabfc78fdff5cb97dfeef1e301e0000000003c7800507cf880550
  | 0, 8 => 0xf1e3f7fc00007603800000007cf9e07f0f1e3c5f860c165e33c78f17e18305978c00000001ffff89fc400000007ffffffff00000001ffffffffc0000000000000000
  | 0, 9 => 0xffff09e20000000003873f87ffffffffffffffffe0000000000070000800600001a142b39552a4d39a83873f8783061f80ffffc0942000000000000000000017daae
  | 0, 10 => 0xffff09e3fffa0954400000007cf9fdffefffffffff3e7f7ffbfffc278ffffe27f1fe03febdfffffffffc78acf57cf9b4f7a0e1cfe1e0c187e03c0070000800600001
  | 0, 11 => 0xfffc0943fffa09547fffffff800600001a142b39552a4d39abc78fdff0000000000e1c08020c1808004000fdaf00017daae0000f61c0005f6abbfffffff83061f80f
  | 0, 12 => 0xfffffffe60c165e33fffc27883060200100000000000000003ffffffffffe82551ffe3fffc0000000003873f8783060200100000001ffe7ffffbfffffffff01ffaae
  | 0, 13 => 0xe1cfe1ffffffffffc78c0787cf9e07f0ffe3fffdffe7ffffa850ace554a934e6afffc0943fc0208003fffffffffffffffff1e3f7fc0005f6ab8000fdaf000000000
  | 0, 14 => 0xfe03febdf007f6abbc00fdaf00017daaefffc0943fffa09547ff8ffff7ff9ffffea142b39552a4d39abfffffff800000000f1e301e1f3e781fc007f0050800000000
  | 0, 15 => 0xfffffffffc07feabbfffffffffffffffff1ff01e2001800007fffffff80000000000000000000000003fffffff80017daaeffe3fffc000000000007fdaf80077daaf
  | 1, 0 => 0xffe3fffdfc07feabbf80ffaf7f01ffaaeffff09e3ffff89fc7fffffffffffffffffffffffe00180000400000000000000000000000003f801544000fdaf00ff7dfff
  | 1, 1 => 0xffffffffffe2095400000000000600001001c000203f801547ffffffffffffffffffffffffffe7ffff800000007ffe82551ffe3fffdffe7ffffbfffffffffffe27f1
  | 1, 2 => 0xf1e301e1f3ff81fc4000000000001d80e0000000003f801547fffffffff01ffaae001c0002001800007fffc278fff9e27f0fe03febdfc07feabbfffc278ff01e22a0
  | 1, 3 => 0x3ff8ffff7ff882550fe03febc000000003f80ffaf7f01ffaaefe03febdfc07feabbf80ffaf7f01ffaaefffffffffffa09547c00c0287c01e02a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 66 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 66 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 159 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 159 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 159 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 159 then wireAt i else 0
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
  | 5 => 20
  | 6 => 1442
  | 7 => 2997
  | 8 => 799
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa7c9933f9ebae8cf0b89d84dcfafcf7a61a800994a703038b75f9f777c0c6b56f844af36c2471ea640326283da9b5a73cf59fa73888b5cf35e6b43432dec13327818dc7189f412e05aad1f904e1a0a1
  | 6, 0 => 0xc849f6b0c70e6290c64db4c0c1d13100bec8a730b7341c40b5297ed0b337d850b021d720af31bda0a85c5fe0a6d860c0a08e7a709db244609a36db30927f39d090dcbaa08d7f62e08b7e6e008a2c0720880e9b9086c89f6086298b3082ea353081c7486080051cd0796529907800fba076d84b0076c1b61072b87450720f9d006b1ddd30621227c056b7e8804f1b88404df6c7b04aa9937044d600a0427265103ecc48203e97c2003e0701903bea4b0035a2eed03303d270306fda9029b3eb6026b246d020897380207ae4701e77d7b01e500b901d8371201c7ad5d01b27f3f00ebdf4100eb2b7a00ead24100d8e5c500bf18a700729045003c7bce003609f0
  | 6, 1 => 0x17fdcabe17a2eceb17802805177c24c617406b1f170b83b116e4b5ab16ca84e716bbe5b916af265716890e5c165d5a7c16345c86162dfdf71603466915e1894115b6509815438beb1530b42a152a424c15269780150b18b91507f4a414d76c0713fb2ae613faea2413cde84313ba7a121336183f12e6d71512a0e567129a587c128e1422127a389c121f3e7311a98a9f119bb09f1186ca2311858612114f6c7810a22f6b107ac0641070ef230fd612590fa08b4c0f29ef400f256db20efd143c0ef5b8600ee2b6970eb7c9b30e6e0ff90e500cd00e44f8140e2146200df1ad9e0d7a66490d777a300d07679c0cef827d0ca127790ca0cfd00c95a8230c914974
  | 6, 2 => 0x2416786f23eed8a523973fb92369c3652358b7b22333eb5f232adf022311d41122c3495022c3483722aad83721ba6501217e03802169ea1f20c36f73205f8b89204e4d2a2009a1d21fde28751fc8e9c71fb6d5f41fae1fbc1f2b41941eaa0c361ea30bc11e737ab11e6de8e81e673b531e3c64b31de8d7301ddb83d61dbab83f1d61eeaa1d1ec2da1d0b79381cdb1b0c1c9f7cb41c1be8951bfba5c81bf3635d1bef35ea1bcfa8c11bb9f6c01b9e927d1b7a5ef31b6e09e01b5332c21b07945b1afed4021af96a681ae554351ad12a751ab4cb981aae3c0a1aace10f1a46ab791a4110b41a1ec4f919d3a4d719a64d081980c1ac18e4163d18d128cc187cdb7c
  | 6, 3 => 0x2ed25dfe2ec7a5e72e401e0d2dd0920e2dceb47d2da362162d83b4092d4d9ca32d4461a42d19c6b72d05ed912cfafc682ce91d332cd8103b2c316ae32c2b6e492c2a2fcf2c01b7ca2bffbc0d2bfd83c62bf875492be73d6c2be663be2bb6b4cf2b95ee142b95bcd92b81c94d2b40d2972af46d6f2af1bccb2aa0a0fc2a8d09c52a86a9142a6d43ba2a3408d92a1a70eb29ef3ae229ed899929dbb70129cba46329ae51072963dc9e29249cc929050fa028f9346228e6e35128d1cf24288899a127ded55727c4ac2d27a74a732776779326d5583626714db92608ac44260386a625f551be25c7179d2564c95225211cc72518cfdb24d8a81c24ce7c8c24cb5a88
  | 6, 4 => 0x37bc0ff337a32bda3744616a373db67836e3b7e636b72ec836a7dcfd3690e87b364de20e363807c6362c23dc362148a0361706683615f00f35b458af355e0dfa354f4d2934e111cc34e086d234d260d134bd92e334ad37db34194f6233e1110033a7a9bc33a1306e33a0e941339dfd38333ccd7f32fc7e7c32d20c5b32cdd76a32a1713b329e645e325683a632271c4d31e672ee318fbc1c318e66b1317edd3c317b5aa2316721d030fcad7c30e0691530d6a99130bd26de30b17a1b30a7f79e3099eaf0307f90373075f8ed3072954930476b1e3046e4f1304644a53044eee03007407c2ff3ea902f9118702f8bb0982f6aea312f27ccae2f122aef2ee03a6b
  | 6, 5 => 0x41e6cd9641aef53b41a9f12d415d0527414eb64140fdd7d640d4a719408d99cf40496947403c193c4003dee13fc7cd203f313b653f08c9923f082ffe3ecfef5d3ec719c33ec6e91f3ec522fb3ec2d4683eb538373eb0c1813eab7c853ea289633e7f3a0d3e15cff43df477883dab5fcc3d7a55bf3d08f82f3cea12bf3cc45c933cc117773cc017003c07c4dd3bfff5903bd98a393b889c7f3b7415ff3b4105593ae98a1a3abb4ff93a89a1533a8303823a7dfdb53a60dc463a33fff63a2e66753a231f3039bf92e439a7776639a05fc1399098e4394003f7393610223906758e39055e9d38ddf9f738d9e54038a9aad6382bf0e737f649a937d5c36137d3579a
  | 6, 6 => 0x4eccc47a4e60d6a04e19db2b4ddc439d4dce1d9c4dc98a5c4dc300ae4db0df5c4dadbb474d42ea694c69f9f94c5e2edb4bfc4ffe4bfbcd8a4ba074fe4b8c9db84b7905f74b3f5b5c4b1981104b093a034a917be14a4ad3f74a4177424a32919e4a09d9c249f4bbfe49b1cb3f4998cfca4941004e49355c6f49149a1f490d87be48e926de48b364ce487a798d48766c384866a6fc482cc43848185cbb47b3649447359738473265e84729a28546f8474e46e0910b46c5ffc345968d3145701e22456dfb874550fb1445469673453cbf03451a35bd44fb78d844d35e404497fc08449179a443ad89fc439e8ae7433c1b4c43143ea742e842e4425f99694215edb1
  | 6, 7 => 0x5b963d7f5b6feba25ae6463b5ae322265acd9b165acd1cf85ac80da45ab8b0055a9052bb5a6233e35a20b2e05a0c6a3259cd169859b0c8955973c87a596580e658c2049758bcfd2358846efc585c9c97585938f35845364f583053a857f0747f5799d4a35776de2156ffb0bc56e22b5656a89c375686e53e56814a7956158f2d5614174f55ac819d551f42cc551ea5695511616d54a39d4e54445920542533df541c9f6854180e8d53df18f353d84dea53b70cc4538b1ad85348065453123a9f5302a98252a05ea852975809527bfd525221f61051f9fb6a51f2b8f6519de970518c440e51572135508a1b2e504b47104fe1fe204fc134884f8dee1d4ed72483
  | 6, 8 => 0x65c7f1e165b70fb765ae5f7b65920376658aa988656b2b2264dc587464a6baaa64a1c000649e3bec648d040f6474c2c26417923563ede2c763e6993a63c80c0b63b6b15863a95ab563a7c70b63a03fda6399f0ec636bde7362f48d8062f078c962a1f3a3628562b16248e609620ae752618ca9f46179bfff615f992e610eb6516108626f60c081b760a1bfe560a05d566054853360479a63602d99f15feb75805f7f1e8f5f7b31545f152bc75f0e1b485ee8f45a5ec3f6585e976a925e73d4df5e703ab65e40849b5e0eaccb5e04f39f5dbe3d455d93b8d35d85c8aa5d0c95175d03a9385ca946c75c93db855c3cc5505bfe7e555bf62e6c5bc4aaa55bb79ab4
  | 6, 9 => 0x709ee668709a087870611d376fe6d7376f9bf05a6f7d07446f7cee7b6f10462f6f0859726ef797e06ef5db166ef3a8b16edb5e3f6ec210d36ebbb6b26e9f2ed46e33359e6e043c1e6dd94f3a6d6359866d47fe956d4015eb6d3ce7416d16e3566d00d9676ce831636c91b61f6c86d7a36c867e6a6c81092f6b926bb06b794a226b76281e6b2822246acee68e6ac4ea206a26eec569b22b1c69904ec969892f026951f9116947da1e6943a8d16933e534691b31ea6918c09368ed019368eaa94d6886e4236877466a686e51d96817c95967d2e14e679df5276786010e67801ac86731f690671597f66713a8e766aa49b766a97812668aaf0d6665ddb766427f57
  | 6, 10 => 0x7bc1023b7bbef1947bba054a7b9db06e7b14e8e47b06a41d7ae0a11d7aa683977a98c0657a48cace7a1aefef7a041f3a79e3b610792283067922097d78ef2fea78c8157a78c7d28f780ed73277e4b12577b3bd1377a7d8327767f47477332a68771d62df7696c2497603a2dd75ee5a3875b02e0675aebed2758fd9627565dda3755855c575482a507507143174bb67ed74b3577f74a3644874986296742e632274297a2b73f8f18e73dab3c973b410517378f9e773706ce47330edbd731c6fab72ef6dca72c8e5d372a88faf727a0106725cadaa723177a1721001d271c26aee71bccea57194b4d271802bc7715349d87140c3fa711c001970dec19470cca1e5
  | 6, 11 => 0x8750e6068746ee6487191cef86e6e6d2868a24cb866f50ff862496c986074d9285a4ad178567d709855cb21b84bc420f844a6ebc84198e5483e521ff837b60a28373537b8366e679830f38e982e9741b82c54041829b4482825791e281b4b7bb819e4ffe819a9741818eed818163ca01815a6f8281191fb98103137880ebe7958099b1f2809983fe808661d7805cf5f7802c22b6800f65b27ffe4cb27fc3247e7f869e297eea6f4e7ed85b7b7eaa1c467e3217717e02b95d7dd44d477dc18e4d7da04ab97d910eeb7d88c0da7d7128b47d63ad6c7d4536d97d384bf87ce152ef7cc3c8d67c7c53017c6f9cba7c5e16cc7c2cfebf7c290f907be36d2d7be32600
  | 6, 12 => 0x93a4b7de939ae951935d34d1933cb47192b7719f92a69b209294831592568f3892461377920b4de091f6017191eaecb59180cfe59180a2df916fd2ac91519b32914f19ea91205aea911a88de90f5a18d90d75e5c906f00f79054f5838fd95b078fd8dc358fd4d9798fce5bc28f927f148f8840198f78b4628f1d7bc08eff78978ef463db8e7152b78e33b0768e02ef888df9bec08dc925058db6d3638ccafa828c84df968bb801428b7052308b6da7498b1cf1d38af6f52c8a8a900d8a8411be8a6938248a67a43c8a62581e8910c06988f10db388ed29ea88cfd68e889e68a088870100882e3e0d881b872888087b1987f354ab87bd1e2f877f378c877a3742
  | 6, 13 => 0xa048e404a025e16b9f8bf6179f1d54af9f0406899efd3c1a9ec59c769e6a24069e4b21179e48350e9e2dbe589e115a719dc40eea9d4c814d9ccb545c9cb24cab9c94bef89c7f14889c771d6d9c2baf459bcb48929b607eb79b1791679a8aaa4c9a302d739a00616199fed04399ad4fc199938204998ac335998261cd996f5932994623f999428cac98ed6821989c4c56985795a99824e53297cd170c97942172978af84d9779f0ae977274e3976b51809769bcfb96f9499c96e6da7c96d467a596d0bc3e9690ff58965c17ea9626749296053d6d95fadab595e01ff195c1cb5d959bf4a19506ccfa94f1f4c294b1cd8f94afcb4c947ad6859467acd9941abaa8
  | 6, 14 => 0xabb14782ab524c03ab505046ab500cc3aae65112aac9dcb2aa9cf560aa8b22c8aa81e82caa60e0e3aa594a4daa28bfdcaa16ac09a9b30168a9a8a029a98398f3a9813aeba9726888a950f310a941132ca8ebc15fa874712da85bc329a7eff973a7c242cea7b983e7a784c3fda782a768a72f6990a68753e5a67b8ad8a612a9dba5d0888ea59f1601a59f049ca58813e3a5633953a55a4c11a559407da545e5f7a52bda83a50fdec0a4df143ba4c7f699a4ae8b9ea49f23daa46b4488a4696414a409ce84a3934aa5a3670ca8a302d237a27b733ba213dd89a1deba20a1ca59baa1c0f88da18ecbd1a13b2051a12caac6a10af93aa0f819e4a0ce97b9a0c9660d
  | 6, 15 => 0xb6902aa5b636d58eb5f87136b5e99332b5bc869bb5af360ab5a0a8acb57c3375b55f69fcb4fc0561b4dcc974b44f10f7b3ec3946b3b24457b3817822b37d4331b3399414b331a539b3314c00b32bd6c5b3009e7ab2e22b80b2d68814b2c54eaeb243dca2b2432be5b22b98efb1f20574b1eef897b1c7d020b1a27f24b1699bf9b0f6d6e5b0defaeab09dde73b06cea66b03b1c5fb0273dcab01a55f8aff88bd7afd02470afb47eb2af74334faf57d4b5af191f6faeffc099aef65f6caecbdfe5aeaf73a4ae97b16cae6211a5ae55f4a9add8e89bad8dede0ad5b484aad4355c5acf3f64facd99b96accf40ceaca1e6a4ac94f5ddac32a2f9ac311266ac1ec08a
  | 6, 16 => 0xc2c225a2c26f8ee1c264d2e0c25e6102c238d71dc2316c40c21d2835c20c70eec1d10ac8c1c3792ac18412e0c12cc7a3c0fd80ebc0d9d08ec0bfc703c0670c18bfc66a37bf7f5b24bf72e310bf51f52abefd36ffbefce039becf6bb5beb9a4c8be81cf9ebe452b6cbdb2a608bd73c85abd658785bc9d2fbcbc987139bc598c68bc4fe7f5bc0c4ff9bbb5610cbb8f3abebb8b5b88bafdb843bae3eb25babcb558ba3a1e53ba04a7adb9da358cb985709eb9720104b9653685b9542769b931e345b8ee9c1fb8dc4537b887066db819baa1b800a061b7fe176eb7fa3f0fb7f3cd31b7ed223fb77e221eb77c8520b77abe7ab746dde2b71a3c49b70866b1b6a7cf67
  | 6, 17 => 0xcd2f9a87cd291fc4cd1965c0ccc5b7e5cc952f48cc937ea2cc5c51cdcc40aff4cc3c097fcc225eeecc0e9587cbc8ecd7cbb8ee27cbb7367dcb4c61c3cb4341c8cafebd09caf1d239cac99a30cac45beaca617ebbca535851ca364efcc9f06c15c9d26b12c9c55dcac9bcf385c9683370c9455037c91612c3c90cda42c9025f78c8c4a19dc8b8940cc89e7b8ec8652e58c847daf0c8396520c82d8d10c6c5f9f7c6bad77dc6a971e9c6a8b62bc644b4e7c5cafd99c587633ec526eff0c50a8985c4c0b25bc4be8fc0c4b388fdc4b1d979c4aa987cc4686babc44df6aec44c0d11c40e7b02c3e20dddc3c84031c36c3c6dc3265a38c30efec7c3081ec1c301b091
  | 6, 18 => 0xd97616d3d933dac3d9035226d8c5dc6ed881c8a2d849406ad7b82c31d79bebb6d71faf5ad6ffc319d6c95db9d65044f5d637c657d62381f8d5ceae93d5bf8c45d5ace93ed59f3171d564ab88d5498647d5333c39d4fd15d6d4f151f6d4ee053bd4d1b38dd49b919bd4710f35d461f5a6d44a7fded3f43187d3de1d0ad379f25ed31889afd310f603d2be55c8d2a224bdd270ba76d2533dbbd24da9f0d2068cfcd1c7bf69d152fd28d0e0a55fd0d26509d0822cfad04465a6d03d85a0d004237ccfdb2316cfbb8dffcf82a2becf46699fcf39e807cf329259cec946f2ce8baf64ce622e82ce5a5944ce4cb6adce31cbb6ce1a7ef1ce167c38cdc109aacd830333
  | 6, 19 => 0xe518861ae4db3dc1e4d6fbb7e49d4e8ee48a427fe458c67ce45732d2e3fa79d4e3c5ee0ae3c556fbe3496f47e33f8c8ee33d848fe306a786e2bc72ace2b90f08e2b2e380e24521b9e2410d02e23d5f33e1a67614e19b4a11e1997a42e16c1448e161e635e0cf4144e0addab3e09ae147e058f6a8e0465ce2e02a9d1bdff26226dfe7440bdfbd870fdfb4b1a2df7e2e2adf4719ecdf3a5626deecff5dde9af2a6de3eef08de398893ddb314ffdd8e95e3dd84dadedd1a4450dd0ed17edc891dc9dbe1a6e5db681bccdb5a3008db206c59db153ededb127a6fdae0771bdabf35f5daaa5aadda8480c3da1e2f4fda18a1ddd9b2c81cd9a611d5d9a47bd8d99de087
  | 6, 20 => 0xeffbc0a6efe61ae5ef767b0aef6b2279ef4e9a9beeef57aceec990a4eec4ae44eea17b27ee8f59d5ee807901ee624d3eee466f4fee23d08beddb106dedda3726ed92d83eed76533ced36436aed29d796ed2150faecf0c85decbd7771ec9f8e83ec7b5624ec67778fec38c59cec14467aebe74499ebd712a3eba6651deb847268eb02f2eeeae8f288eae8543bead65a8ceaba41bdea78b65dea389ac9ea2ff4d0ea1f7ac7e9f31498e8fd41dfe8e0e302e8986e57e8824d15e7ef6eafe7c503bde7b9e7a2e7a88687e74fc394e707d935e6fc12ede6d34766e6d12609e6667b7ee6643d20e65dcb42e62b5752e5faddf0e5d4ddbbe57faec1e547ad47e543108d
  | 6, 21 => 0xfaf9de8dfac2eed8fac0f34cfa861961fa56df1dfa556708fa3916eefa313556f9cb3413f99e9bb1f97c76f4f954b373f90c7982f884ca28f83aa272f81e5967f7e2461df7d0324af79b754ff7753258f7676ff7f760af7cf7560a7bf735455ef704514cf69dc5fff68097a9f5fd1fe2f5dcd982f5b23ac9f577a885f562c346f524d58ef513ca2cf4b8d90af4b2169cf4a8e9fef4a7d600f4637c18f44b60f3f42c8a9bf40cbfb3f389b1c8f3893260f35ff75ef35a760ef312c6bef30c1971f2d875e3f2c1011df27d1426f24decf9f22f978ef1ef6fcff1e0e271f1deb6d0f1bfa95ef17ef214f13c3f26f0a3de11f097a881f0915833f03c0e65f02c730b
  | 6, 22 => 0xffd61ffcff7cb6efff6bc09aff5ff9ebff59880dff4f388cff240698feb22524fe7de983fe71a605fe5921b6fe258c10fdd944f0fdccb693fd6025fcfd505f1ffd2bbec8fd1a0a53fce5cc76fcd4a8e5fcc63bc9fc914db6fc6e06d4fc0a3792fbfc1191fbc4c0b4fbc3b6e6fbb60fe4fbb4cbd3fb97b41dfb7bd62efb7388bffb0427a5faff2d59
  | 7, 0 => 0x55644300538fcd30533fba60527ddff0512277904fa6d9d04ee2aff04d064d104948dc6046cf47e045b4cb6044d600a04297839042355ae0418f592041884ee03fca6ff03f28e3f03e0152903ddb4b703d6b1e303d42f3f03be42c3037b834d0376b9ee0371beab0363f2ce0351d4200342ee7a03244ef2030734c50306fda902e65fec02dd3e2d026a256f026a010402463e47023e5948023d26a3023cbf6c021a30de0217853401c5918801c289d901be086c019fb52f019f51af018da38c0181c74d015f4010015a5175013e29d3012d94cb00bd3fb500bcc88900849ecc0081be0a00807cf4003aa60a00252651001c45a1001c264000053ce10002195b
  | 7, 1 => 0xa200d4a0a1e717b0a1c88f40a12676109f9e34e09e171be09d41c9d09c1d21c09baeccb09a0797a09931192097f4255097b206e095537f909309eed091d616b08da97c208cb9ce108c04d1d08a584ed0895d519088ec9d5084aa3980835910108198c9908028ac807da1e6a07d513eb07c6446507b8fe0d07b67af807a6f79407a0920907a006f207983db607850d32076e1a64074e4c28074e33b20748e964073f35800735b008073325e007317607071ebcc60718331806d1977a06d133fa06c9089806c39a8e06bbf54c06b6b95906a947f106a8a87706a471e50692b777065b88aa05edbb3105ec86b505d69ebf05ce81c405b8ad5a05b2eac505a8bf0c
  | 7, 2 => 0xfb89c5c0f9f8c4e0f70f7370f66eb650f5e8c8c0f549abe0f52f7e70f49ff2f0f3c26be0f2e5edc0f27162b0f250b2c0f07ff480eedf3a90eeac9300e7cc7290e68bc0a0e5e4f930e5684bd0e47c6350e4303120e2706c50e25fc200e2540ef0dfa82c30dde4b6f0db5e3d30db338d30d8f4d4d0d7a66490d5ccdc70d518d1f0d4b6ee40d37803a0d344b5d0d2e0ffc0d235c840cfdf2310cd494d50cd3e9650c732b090c676d090c36437c0c3025590c0ba82f0bf7de240bec8a730ba5a4d20b7a8be00b6f7a410b1b29f80b05ba070af495bb0af31bda0af1588d0aeb10c50aa4f3ca0a8ec6ec0a86ba110a684e4c0a61674a0a5db90d0a52f1e50a364335
  | 7, 3 => 0x16a0d74d167ebc1d1674e95d1658dba21656f99b161ad83315e90def15c5698315c20c211599514b15613a26155737d0154f4c5414de34e714c37831147387c814529040143ab589142c65ed1410a821140467c51403db2313fda56313e371eb13cd1cc6139f5f971396498d1382ee431357233a13549aa81345c7c51344b669133bd6551332ca01131100be1305faff12e47251128e2fcb12766d09125ba482122391de121c8a8a11f514b211d9a1661194d7b01182c6e91180154a1168de381158bc8d11428062113fcc3810a15c8c109959ad1098793310873aff107e292e1079dc01102f57db102d5d29101cf310101b3e7b10185546100c90470fe4caca
  | 7, 4 => 0x1c7962b61c5faf991c4d90eb1c0377111c02e4e51bf4b44a1bd392571bbd40f41bb5e9021b96e8611b8240731b7d2d141b77905d1b6fce161b5ad0d91b5aa7ce1b50f3c41b0cee2b1aeeab4a1adb9ef91accccec1a9b0e7a1a9ab5411a93f4c61a7cfb221a5f09bd1a1c165b1a0397ba19f58fc019dd7b8f19d6e25419729319196c97d419651664195e4838195708111924cda4191c88071900f9ac18d450f918b812dd18b26e2218ad96e318ac6e2518a4e12018924d4f1882c7a1186e6627186b8f5c182077a4181928c217bee38a17bc20f017a485a01783d36c1783a81817767f0b176a6ff9175e5dcb1747ce401737fa6517221cf716f738fb16b303a4
  | 7, 5 => 0x21da66e821d2836121cbc2b3218387ed21701c68216cd56f21677a512161cccc214d52b8213b82992118d8ca210d89bf210940e420fb4f1320d54d3220c36f7320af84dd208cb3242051b98a2048dd1a20173e4b2016bee31ff981131fd1057c1faca7e11f90ec081f8a507e1eee1baa1eceb30c1ec8cee61ebc945e1eb95c831eb6431d1ea89fbe1e91e6ab1e6e6ef41e6839451e5db8e11e396df51e1b2e8b1e0c97d61e06048a1e0058df1dfbed141df5c4f81dc7c5df1db188931da1c6791d9ee7401d87447f1d64beba1d3c317c1d3526381d2a12ce1d2535041d1f2f611d1d84151d1a31a91d0a11ed1cf35bee1cab58431ca1fc5c1c9476741c8ac793
  | 7, 6 => 0x282e0aca2825cebd27fd7f9d27d9266427d6d48b27c93ad12780a5542779c11827591a1a2737a5c42731a4422720fdba26eccb5626e77b1b26bb045c26b85e48263d6bf32609b8e82608ac4425c7b42e25bbaabe25acd12e259f1f6f258f134525271dcb25029ba324fd448624ce7c8c24cb5a8824c4815c24abe5ea24950ab9248f9c0224877c362481bf7b245dbecd245634cc241a1c8a23fb2fc423f8e39523eed8a523cc8ef023b7752d23b0b5072391ddcf2363757d2354fc28231f6da0231160dd230e242c22fce12022f2103122eebb1f22d42c94228c773d228611c72284b3332279c5812272c85322706454226708832254b62c224a0743223fc74c
  | 7, 7 => 0x2d58ca852d4ca52a2d1a98902d1928f62d0b08af2ce31b062cce2c512cbfb75d2cbf26472caa7b6b2ca567442c9c92ba2c9aed5b2c8998b62c5a83292c56f4bc2c53bad92c3db6e22c0d41422bd49bf52bc669c52bb7e6892bb1e0142b6ed4d42b411ce62b3290202b2a190d2afd73e02af828982af1bccb2ad55e312ad101ba2abf74ef2a7f6c962a71ab6e2a71985b2a5f79ad2a335b0a2a21d44f2a1e5c842a09727129ed257129ac353229a9adbd2990012d297fb49429767d2f297019d6295e95d3293af78029368a862902148e28ed953f28e07b2128d7aa4728d581f528a401c6289b7f93288b1e252885da4d2881b798284cca4a2834170e282ec36b
  | 7, 8 => 0x33cc835133b8069c33ae2858339a4d6d33757d2e33523aae33513a6032f5b1f632ce840232c4c0d932a6b54232a1c46d328aacd032773be7326f2842326889ca32559f43323069d8321e4b2a31f90b0b31cee67c31b7265a316e3c873146060b30f28d1230f1220030eebde530d4238030d3ff1530b0c4f230a9a39f309c69a1307c57413079eeba306bc8b9306461c7304cf6a4303247ff302f8f99302c87ea300ddcac2fff0a342fe666d42f8d9b3e2f81fb5c2f3410e02f0560702eea7b052ed1b3eb2ed106232ec3c8822ea15e5e2e8624512e65c3952e400bc22e28a2bd2e1f778a2e1d06362e176a562dfd8d012dd5e4112dadc47c2d998e6f2d7eac95
  | 7, 9 => 0x3a6372fa3a34dc653a0506b33995604539628f2c38f267cf38e99df938ce58da38879a0738860d49382d8f77382d8de5382bd02d38212d1c3820bbd13811164c37f945f937d7a33a37c08b4037ad3d8f374cd3033722ca68371be0213716c0b73705812c36fc687836fb128f36e6415536c9e02f3627adec362670f83622fc1e3620a03036202af73619bbb735db239335d968a535ccf2f835b6ff9a35ac22d835ab712835823129357fe30a3570a783355b4b1c3553e225354fafed353a35b935389f973532e67c353190af351634a535017f8434fea1b034c730bd34c3851934b3dda73459ceb33457b9423443b46a3430a835342730a53416c90333e38276
  | 7, 10 => 0x3f9fabee3f81ca303f775e1d3f5076ed3f3637a03f313b653f2e71ea3f014f4d3ecd8fea3ecd3bd13e9adc3a3e9381d43e8b477a3e81c75e3e66e7ec3e4cdb073e294fff3e2424c43e098a5f3e066e433e0108f43ded95d93daf55993d9d8ddb3d99f5103d71fd593d628f123d32a8933d1bf2473d089ab23d084ce73cf37ed13cf1b7f93cc4d8913cb7623b3cad01233c9e943e3c8be91f3c771e663c6977bf3c625be53c4b2c0a3c3ea6853c3635793c1fe1e43c05e1c63bed95723bca15953bc01a9d3bbb8b303bb3e5603b8304d03b72e60c3b4f8eac3b22fa393b2279ff3b1437703afb8d633af510bc3af382683aefc9ab3aa0418d3a9cdd1a3a8927f0
  | 7, 11 => 0x44d5ebfc44c2d9b3449da4c7447f5f9c447b1a1e4458557d444f3613444c27964442105b4430796e4421a80f441595d644154db043ff470e43f9671443ce667f43be6a8e43b78a88439448cd437f917b437daa7a4368e41d43504a83434f229642fd434042c5d3ed42a809fe426712564266f78e4260b36e424b72b2422508f84224a1e641e9520a41e8f8d141dc336a41d3439141be98b941953c0c4166f9f741553246414e7062414887154109dfad40ff75b740e06b1a40db57a440d524be40afe27d40a618704092065f4087a18d406c0b0840424a12403c193c402f62f53ffed5c13ffe7c883fe4fc233fdb76ab3fd8ec833fc6f07c3fc308d13faa646c
  | 7, 12 => 0x49e592db49cfe04b49a0cb71498e89f24975d72b492a2f2d48ff7c7448fe15a548fdf2d748eaf00048c2b9b348b86baf48acad09486b9cc5485e935b485e62ff483be767481bd55647e637d047e5de9747e1b50647cd22e347ccdcce47a5f6074787c2044781e11c476cf968475821f2473bc88d473a6d92473088694726c7c0471f490c471e576f470414ce46fc4b6046d9577146beed8546bb4d2346af86d34697f60b467f81da465ec409465969df4616d43646090c544605170145db640945c85bdc45a85849459ded53458c1b08457ce102457a5b7845701e224566e491456621344561370c455b926b4559b20f4534ccc3451ad1874500b9cc44f53a88
  | 7, 13 => 0x4f469df04f26c42a4f05d74d4ed160d14ec5bd954e7e9d704e5d1adb4e5727984e56c7884e47f1844e42b01a4e3c11704e38bd404e2ff7f04e10be834df19fb44ddc293e4da171e74d5ffaea4d5415874d1c2ed24d1a63024d121f5c4d10dd8a4d054ea84cf01bbb4cefaf374cd1a6274cc021bd4ca9aba14ca36c064c931d434c8b75b34c881c164c87034d4c7de44c4c5e2edb4c4462774c3ee3be4c36b62c4c2b61184bfbcd8a4b9758b14b9331ac4b8a38f44b3798b94b1c33ac4afc9a304af4c7d64ad286cc4acf5bef4aaeca474aacdde34aac3dc34a9c663a4a55ee204a30c4714a2231e44a07ce474a058ddf4a04c69849f6e82849f3dd0149f0e48f
  | 7, 14 => 0x544a0d4d5431b23f541dd6e4540efd8e53f8e5f453f3e4ec53dc75bd53d8dd9253c5b5bb53c061ca53be501853bbb74d53aba0db53aaa9be5396906b535d66b7535619125350cf73530f7a3a5301942652bef5e252bc8da352b1d9c252afc25752a95e5d52a402e85291c63752857735525ca35e52368d01522e4789521859bc52083abf5206046452040edb51d54e5151d30ba651c24eaa513f899f51278cf850f73d0950f4e59f50d632f750c083ea50be4df150b78e5a509c9525508168075073a02550628ac05046459e5036bec65021bbfa5013ea85500f9d4c50039fe04ffb3acc4fe884164fc7e39a4fbcef414fb801f14fb750c94f961a4d4f5a6fd7
  | 7, 15 => 0x58871ddb5874c9ef585d731c58519a8b58431eaa58349b1f581633435813abce57f1606e57d7222657ba0c495791f1ed574e6661574a3c0757378c38572e2d7f571a964857199978571941545714359757037f8456fb2fd856f622d856f51c3656d12dce56cdee4256cabbf056c60c1156af60d2569e151f56853fd1567b161c566ffa005664f51c5662f99456415b8a563e867f56381351560409b25603a9e055fdc57d55f8209255eaa36555cf900055c4292055ba4f7555a8bdee5593c9de5593c3105586c77d5566d6dc5547c2ff5542c48f5529dc4955207afc550243ad54efd2d154abc92154980fb754913b5b548cc5b55478803b546b967954617bf9
  | 7, 16 => 0x5e9b18615e8a41085e4f53365e3446a55e31b8b85dcce46e5dbe967e5db6f20f5db26f455da496675d529b5b5d497aa95d2b433d5d1815015d068fe35d0385705cfd4a795cb2738c5c8c99095c8704475c842fa15c7c04cf5c7255935c4617e25c2d3ee15c0102275bd98c4f5bcd8fcd5bb9c0fe5b96d7675b8b47325b33ec8a5b3254e55b26af105b04eb6c5af1ba895aedd26d5ae30a1b5ab8a9c85a9fbe915a784a045a4eb54a5a4d4c4e5a32776b5a1ff0525a1effc55a0d40f459ff683e59d8d2e559d7146f59b1825d59af0787599f20be596cd6615964432c594c9aea5945333959213d7c58f9f4ac58d6963f58c7bcce58c7437a58bf9fd358a7d399
  | 7, 17 => 0x6430b85d641f0f1c6412895e63d45e7463b72ebb63b6134d639a5bfb63178ea263099de3630785cb62fb3e2162f5e94062d8cb5d62d66d5562d6318562bc2e5c62adb27b628562b1627d29de626c61f962670b9e6245d479622d0e0962266e7c621b800f61f7222a61eea8e661e25cc56142d568613212d3610eb6516108687260fd5a8260e5b79460d6c19560d48a0e60d3573560c8f9b360973217607f8486606e3db16061a65e605a53ac60548533602ebcf1602cee7860072bb06001d5a760017eb05ff8082b5fdec53c5fa624535fa09a8a5f6459b65f6173f35f48864b5f3975ba5f13a1b05f0fe0325f00935f5ee0352e5edb65df5ed1d7c75ec418a7
  | 7, 18 => 0x693e0e7b693497686930df5d68ff83c268ddca6368dccc7f68a3fc9b689eda7668735896686e51d9684d7b0768377a746825d7e56821124f680e2c44680c1f1067fdd7ab67adb0e367977d716793b30d67796d5c6773c1ad676cef0a6767de4a6742a7d36722c0136712e379670b8a3866f87fdc66f8473766e46e6666dce96466c18c7966adcb03667baab466531f0b6625159d65f7190e65e7ac9e65df9c0165dd7ad3659f28d1659ecf98659a5792659781606584b432656b230a6539ae46652dff2d650679ec64f1c4cb64ec927f64dc587464b7656c64b499d264b3ca60649358f26474c2c26472a5f8646591ce6459fc476456de4264499c766438e663
  | 7, 19 => 0x6e89a2ed6e5a34d56e09f0ed6e07b1dc6dfd77e06de2735a6dcdbbae6db1357f6da035b16d9f478f6d6cbf2a6d694bbc6cfd7fe56cfa59176cf69bd96cf1b3e06ce97b0d6cbc8fa66c86d7a36c867e6a6c6b07056c55d0e46c4a4ff06c4819aa6c375dea6c0ecbaf6be971366bad69396b9d21576b9ca6a46b9b9cb66b985e4f6b79782d6b794a226b744aa56b6c1e076b54a6466b3602b36b2632006b0c1f906ad51fd36ac4e77d6a90ffc86a74e7506a5991c56a55e1356a53c4086a3a5f1d6a38ec4f6a161b426a14032a6a0ced6c69ef6d5469dd4e6969d0757469a8260969a7bc726998b7a969904ec9698f8f7769858e9769658b746954d60169506ea2
  | 7, 20 => 0x74391d8f7419a07b7412504373ff5c9c73c0e22273b1119373944620738f50bd738d0cc87372295072f3819f72daa30872b6cac772a6222272a1f8ea728f2aeb72826111725ce89b722f6230722b99a17224cbf97208d58e71fe46de71faf0d171ee71f171ebea7c71ebaaed71cdbe4171b8b9ee71afb55271a7612c7197baf071565cc4715349d8714ed6f07111fbdf70e551cc70d1106770cd5ae470a1cd2a708db2d5707fa669707653cd7060cb4f7052406f704a65906fff3c4f6ff0d9016fe06a1c6fc2e2136fc1a6c46fab47cf6f99d1ea6f9174256f3ec59c6f1f6dc66f11b9056efc04706ef5db166ecb4ccb6eac48236e991aae6e927cbe6e9007ec
  | 7, 21 => 0x7a6fc7c07a6bf5b27a6b9abe7a63319d7a5716df7a5040567a451b037a2be2bb79fd2fbd79fc07f679f4370579c6ea4079bc3e82798631bd7953cadf794886ac78fe596578ebe05e78a9b18478a72794789571ab788c2ff578850fca7881ab0478680bb17860e639785ddb12783bf7e1782d527578249e1f780ed732780ea2eb780521f67800546277dfd53c77cbd18277c666a777af4c9f776cef35775b41f377540ede77496a0976ac34e6768b955476883f0f765f42f57647eb12763587467603a2dd75d86f3675d59a0a75c8c26a75aebed275ab5e6b7590c5d17582c1127561826375603d34750a937674f8aee274935c157480d24774730a657440f117
  | 7, 22 => 0x8084d4d28072e986806c43f7805199b480430307801b2c61801009e77ffea4537ff8515e7fcc8e637fb81bdb7f6971e87f1a8fd67f048aac7eeda02d7ee843c37ede64a67e7c225a7e76f86c7e64dbab7e5f5e497e31e1ab7e0be7d77dffcae67de5e2f37dc7732a7dbe3d907da329187d91ecac7d6b8e997d4536d97d315dcf7d20a7bc7d1d729b7d0c8cbb7cfb3c127cf70da37cde43807ccd7dcb7c85f1297c73695f7c404ecc7c3a0f707c25581e7c18d8f47c14e1757c02c2c77bd6da417bd3c1477bba054a7bb3936c7bac4d1a7ba844317b725a9f7b6fe3107b669fa17b43ed7d7af139557ac28d1c7ac201237abd3eca7aa767ae7a9eb29b7a91539d
  | 7, 23 => 0x869ca762869bf27c86551e18864f9c18864a59eb864345b386412037862c97c6861aea4f860171a285f93cb085f0479f85dd836685c193408578b22a8574e552856a8c29855114c485488620853e2c9c85037efe84f0c1f384ea291a84e9995984cdc56e84c0048b84aa34ef84787238846da7f1842aef148428386084259bdc840d5ca883e19bc583bd88b783bb235683b31a7d8356cca28352a486833e3f82833dca22831a90348315c732830ea443830dd61582d30a0c82b0af5c8299a3a482771924825791e2823fe56f823d0f53823c15fd8232e664821db3a2821b9dce82122766819b4b08816d22cc8148e4e9813129d18128f3f38111636880e6ef0a
  | 7, 24 => 0x8b3dce0b8b1cf1d38b0074e58afb4c068addff2e8adc53a48ab8da6e8aae01628aa94f158a7a9db88a3722348a1c63038a13b1b389fb181989df5b2589dd480289d75f6489cccd3289addd58899aac428983c006896394598952d7948930558089272eaa891b32c9891966c88912711b8901afb588ea7e1b88d4431e88cdbab988cc643e88bd653f888e4ab9888486d18869664f886840238856635b8838fbc38826a0348814125c8812e91f880cb50987ef3f0887e29fff87e0e1ce87d4a50f87b698fb87a82a1f8778745f875f374e874f8de987499d308738119c87299de487070f3186de67ba86d62f9686d5be9386bda16086bb989c86acf24a86a4a341
  | 7, 25 => 0x8facd3798f96699a8f8cf8c18f78b4628f6f7fe28f69047f8f583d648f577a9f8f42b40b8f215ec08f0963bd8ef463db8ef26ed98ef213878ee6b5b58ed6728c8ec7b0ec8ec451bd8eaf20c58ea5679a8ea52ef78e9e57b48e902fad8e5910f58e4b49138e4874848e3d634f8e26e5f78e0bb9478ddaa4828dbecb828da850658d9ebf6c8d92d7898d915f9c8d8425078d7e646a8d7869e68d40c5ac8d3aeff68d328c588d2051f08d0a84aa8d0437758d01f5428ce0caf98ccad26d8cbc9eed8cbb13f68c86319f8c823c608c7cbb378c6c29718c677b658c39f18b8bfbe3e68bd6858c8bbb021e8ba50d7f8b793b1c8b69ff958b67488a8b6254468b537b51
  | 7, 26 => 0x955cb4e894b701b2949a118394759ec394603ffe9451aaaf9445b554941f7fc4941c1f2f941590a793d56e6b93d352ba93cfe37993cf8c7093cc75b393ba148c93a98caf93a32479937ec4bf937b543a9377c5fd935e706b935a14d493384e8a92fb6e8992f9ae4292eff3d092ef9a9792cbf65192a4807992890d2d9281ee889281954f92646ea392444377923dff42923d794b923b94a0923924e7923619c0922628d2921f8ff991e1923691c7041f91b813ea919eb1cf917c5ce2915a2b249137124c91355c89911bcb61911a909290ac72a090933b6090857e20906c05739069bdfe905709049054f58390341eb18ffbf1128ff96af68ff3586c8fdd52db
  | 7, 27 => 0x9bd8bd039bd4a9df9bc9f6ef9b5bb1f19b543ad39b53791e9b4a7a419b0132a19af07c7b9aeb9b1c9ace43989ac146b29a9d6e719a8f8cfb9a67f3379a43ff869a2473ae9a1904f599fc5eea99ba47d099b7a33f99b4ae4199a0f40099791dd8996caa94996b7d0299675f0f99613532995d02aa990ffb6b990e95b298a79c4a98a419709897bb25987d39179874567f9825ead29811ba83980dc992980a205997fd6b5a97e3684197cd170c97cb80f797b7e58a97a5bdff979e9579979421729781008d976c8913975799e59747c874972d9e769728c2da971329b99708476996dff85696d01321965c9589964ecda796444fef95ef414c95c3b198955ef743
  | 7, 28 => 0xa0787c23a072d39fa070f222a048e404a03fb90ca0195ee5a006866a9fbed9729fb4079d9f9d87719f813a2d9f7bf9f09f31eb719eb206839eb1c3c19e9842f79e7937709e60f45a9e58602e9e500e169e4ff7719e4e53079e45e69f9e36b0469e0d47ce9e0665df9dfb72369debb0569daa7bcd9d8276e99d72802a9d6f612f9d6964bc9d5991039d50ed189d4e037f9d3f5ef19d2fe6949d1c0c8f9d185a189d17e9199d12b9ba9d0fc2b29d0f1b609cfcfcb29cee05e09ce83a339ce503cd9c9eb18e9c9ea1b19c94bef89c6f3efa9c6cacbb9c6775f19c5cf55e9c542e1a9c420f6c9c2d39779c0a3ca09c0945a09c0841379c029e899bef10e69be65e18
  | 7, 29 => 0xa5447680a53f8738a52bda83a50c6ccda4dc8478a4d4300ea4b49252a4900469a47fda1ca4532fdca445b28da4426d47a4414996a4255465a4234630a403f25ca3d8106fa3b74bbea3a7b9afa3a3d1d9a39dd200a39c9fa5a361e8daa35a5a1da3569a00a34a1e4ca33be304a333f748a324a82ba304b735a3014940a2a0d34ba293f09fa28a69a4a26fa34ca26ac316a248fdd8a241a4fda23dba89a219d787a1c22db6a1bcf586a19e83e6a18ed7a9a1839106a17dddd8a17d8c32a1741457a172db3aa1607947a14a8c27a144a119a13530fba130f0cba10e7670a10bf6fba101dc92a0fdb8f1a0f982e0a0ef1618a0d0a45ea093d74aa08c16d2a0855b69
  | 7, 30 => 0xaa5dbcceaa524e68aa452991aa36d687aa164d5daa0163e3a9faaec3a9f49d93a9c2e99ca9bf0c51a9925c3da9907e58a9781c6aa97773a7a9744f92a95eb75da950f310a944cd73a931235fa930a090a927f774a91c9a54a9172f8fa90e0771a8fd293da8f80712a8d71497a8d53a84a8cd2faea8c0ae0fa89c906ba866c8e8a852a8c7a838c606a82101fba81ce379a80cc6e8a7f6ad91a7ec13cca7dbb25ea7d06981a7c8dcf2a7b2d288a79b69aca75ec7e1a74520ada73b78c7a73712f8a7157c3ba6bea662a6ae84b7a699bdbfa697cd48a6768364a64713e2a6450e32a5f1ecc4a5ef34eaa5d0888ea5cfa42ba5c6d352a596fabaa574db23a54b46fe
  | 7, 31 => 0xb0c57697b0afa203b0859bdfb044ba39b03d0705b03b1c5fb012b5d8afec201eafdfd378afdf64feafd5efccafc943a9afb5dacfaf81c9c5af552038af1e262caedd696eaec114e0aeb8f7e5ae97e0c0ae8466bdae7a07f8ae448bcfae407e80ae368c74ae29e95dae0e0b74adfd086aadf95653ade70d20ade2d898adbb5be8ad909ffbad54d30bad4fc582ad483ea5ad13ee5aad09eef0acfe58b5acfdeca1acebc603acea22a8acb391a9aca8b8e4ac614bdbac44f1dcabf9e0bdab9c9261ab84c9f8ab65e7feab49c28aab377bdcab3614dbab343cb9ab25302eab04c9ddaacb7f58aab955c8aab8de38aaaa4cddaaa40d81aa82d705aa79c440aa6547cd
  | 7, 32 => 0xb46b6fb3b4603763b4576ebcb44f35e9b44edcb0b438c1c8b42330e2b4225653b41a7aaab413d836b40c0b47b40748eeb3aebd22b3a7d289b3686ebfb3562109b341a868b33a1efbb3162dc0b3156a73b3116d36b2fcdd82b2e61f3db2e14a9ab2dfd59fb2cdb6f1b2c54eaeb2a8bfa1b2a359d7b2a1ce99b299699db28f99edb27d87b3b2614162b247dec4b246462fb2457902b23f27e3b23ccd8fb22ad550b22ac669b1f1e989b1ea3e9eb1e9f931b1a60c98b18fd4dcb18896bbb1860e00b1838f47b177d426b176d427b16a3610b165918ab16030b9b12564b4b1200722b11b3480b10dd254b10bd7a2b106867fb103a1b5b0f45aa7b0edcb97b0e9a2f8
  | 7, 33 => 0xba606b29ba4b124dba405de4ba4004abba040188b9d54875b9bb4911b9a8caaeb99b2aaeb985498cb9852cebb98369edb97a58bbb96cd53bb95c1f28b954389eb9357910b8e8478ab8e5f47eb8cf998fb87a8bcab836207fb80431b8b7f96484b7d3b0e4b7d1f5f6b7bcc975b7aa7e56b7a8f6efb7901f62b777303db76d77dcb761aa85b74b5560b737b8cab72a0472b6fd788fb6eca848b6be395cb69745e2b6468ad3b64186c5b63fb49fb63c41bbb5f8a3dab5e1844eb5b2535eb58ff299b581834bb56aec49b55f69fcb55d8008b533f09fb52bb7ccb5252f67b5193002b50d9741b4ef7ac0b4e6156fb4c8bb29b4c08736b4be9f97b4b27f72b47c5cfe
  | 7, 34 => 0xc0ae4188c0a7fd53c053985ac04df0c2c0324461c02871dec00b3d4dbff35442bfe3c775bfb0bb14bfad2d85bfa7e2eabf8fc338bf7654e6bf50a940bf4a4801bf293368bf1343d1beb9a4c8beafef8cbe8f5abbbe8ef73bbe86cbd9be801f34be433933be1aabf5be17500fbdfd3d9fbdcd0c10bda123c0bd8f3857bd738c11bd5c6ceabd533e3fbd4f063abd481cb7bd3e2a12bd3b54e6bcf1bee7bce5a140bcd65278bcb830debcb3234bbcaf6157bc8e2812bc58e120bc55a6dcbc3b9256bc33c8cabc1d1430bbfcd59abbf07120bb9f5d81bb8e9d20bb6bf353bb5675ffbb2d697cbb1cdfc7bb151e4fbafff6cfbae5ac12bae435a9bae21233ba84d11c
  | 7, 35 => 0xc644860fc643fae9c6357f08c62a8d91c629ebaac60ecdbfc601af37c5f6023ac5eada8dc5c197f6c5b84604c5945edcc58dfe2bc5825014c57d4818c572457ac5545aadc54d108ec52281dac50fba8ac5093225c4f17c22c4cca2acc4b98e87c4828b8bc47c4c2fc46ba281c45b15b3c449940cc4000166c3e00f3fc3c143e6c39fca4cc39f7113c383c5d1c3583e79c31ea17fc2bf3383c2a56e5cc298bdd1c285d157c273d935c24e96e1c23ae845c22b236ac21b7c4ec1f89e37c1f7f2dcc1f40676c1ddd08bc1ce2836c1b7a68fc19d6632c18ac36bc182a07dc171ea6ac157bd32c1558437c13d0596c112fb3ac0f5395cc0eb8503c0e7a473c0e1b026
  | 7, 36 => 0xcafc3a61caf0e309caefaad7cae7eceacae7dc61cadbe063cad0f34bcabe2c2bcaac0d7dca8da38eca8758d9ca7f4c12ca5dda8dca546425ca364efcca2828fbca231b05ca1ff028c9ff5e80c9e88a2ac9c45eccc9c03996c9afe941c9a14cb2c98e47ffc98158aac980ff71c92b44c3c92104bec911cc16c8f98b0cc8f15faac8d5c14ec8c9026fc85f1fcdc85561cec854f1bac85246a6c83c1dabc8314ce3c81b12f1c8148c60c80ecb22c7dab651c7765f9dc76e594cc76ab8eac75c52b8c758fffbc7482f02c746e14dc732493fc72fa268c72eeda1c72a8082c724aea6c722d832c722c4afc6ee3b27c6e329f2c6b20031c68c5cc6c677c7a3c64c00a3
  | 7, 37 => 0xd12a5b15d122ffbad11c0b79d10ff778d0cd3286d0b92cb0d0b2fbe9d026c730d01ff44ad0111823cff4f76dcfed8f17cfaf809ccf96d9d7cf73c5f6cf355582cf2707bccf104267cf011618cee27a34cedaf033cec4df56ceb74facce8368cace604b23ce5d270ece56da0ece43ae61ce4058d3ce027b8bcdefb0f9cdc8ba32cd9885bdcd8357a1cd3fd826cd3ae17acd3787ddcd1efd67cd1c0494ccf52781cc86101fcc79195dcc6e61f3cc67d89bcc5e9a47cc55e2e1cc4f5352cc3c097fcc248b62cc223a60cc1d8ca0cc10b5f6cbde152dcbb2a048cba1352ccb9def68cb82edd0cb7d8f0bcb7d4e04cb7c3922cb5012d4cb3a78bdcb14e67bcafebd09
  | 7, 38 => 0xd61846cdd5fede1cd5f4af1ed5dff9fdd5d51448d5c1d332d5a576d8d5a1ff92d58aca70d57fac65d57f7a4cd558a97bd550d832d54ef1afd5477b7ed5443201d51b0240d4f9f4bdd4f3c4e7d4e7d60fd4d3b822d4cd42abd4af0c43d499a52ad49535d4d454066cd43a869fd43a02f8d430d163d423a206d41e742ed41890d1d3ff0dd7d3c51035d3b5450fd37f1829d379eceed35f5289d342b7c3d335539ed30ee451d30c0f25d30289fcd2f274dfd2d79b92d2d4b27bd2cfffd5d271ba71d257e8b9d23c8d64d22718d9d21a4e1cd1f49721d1e29601d1d6f8bfd1bce9e0d1b5c20ed1a0f434d19f3108d19b3ed0d194a595d17225bbd16ca0bed12b711d
  | 7, 39 => 0xda50817dda4f6143da4d8193da2eb777da24cbc4da23a47bda063fead9e0ee8ed9d0e248d9bffc62d9ae803cd984ba31d970848bd95bb36bd959f241d952f37fd94804e8d91a5296d90c085ed9035226d8d69c0bd8d386a4d8c69522d8ac4d0dd89dfb22d895c772d877f384d8697810d857dfdfd84a88e5d84a7665d841a5abd82f4aabd809fbf4d7dd9946d7c8ad1bd7c3a15ed7bcbfb8d7a58e9fd79a1cd0d791971dd7899138d7809995d7806269d7781e3dd76bb5dbd74eaf49d74112a8d73f0427d734ab98d730b640d72a81e3d7023ebed6bcc221d6a4388cd68c64d4d67efbc7d66a2db1d660aba2d65829b5d64732f5d645b06fd61b5029d61a4d78
  | 7, 40 => 0xe0500651e010dfbae00dbdb6e00cfdeddfec86acdfd018bfdfbb42dedfb96348dfabb64adf99d6a4df96d3c5df954e93df8e6ae0df869c6ddf73846edf64888edf5c7fb8df5212e9df4a8428df3d93ebdf313bd3deeb28edded551a2ded0b868deb9fbbcdeb1fadbde6e0245de665dd6de5a7b7cde586699de53bb01de49630fde3cc15dde020722dd9fe76fdd8ac5ecdd5c2e0fdd54a2efdd22f5f6dd03037edcd300c9dcb6f972dcadea1cdca985b1dc891dc9dc7a461adc67067bdc47429bdc05d2a1dbe1a6e5db94eee6db61cf48db451188db3dab48db27b5cbdaed2074dae3812cdab97135dab95c9dda868036da803c01da7ab10fda778c38da67f459
  | 7, 41 => 0xe593a752e592e94ce5918ca6e58c86f0e58b88eee57251bae54da7b3e53c6fd6e529538ce4d6fbb7e4c8cbf0e4b4bbade4a63fcce4966ad9e4960501e4927b7fe48fcfdee48f5f95e4844c2be46f7636e46f4b18e458c67ce43d26b8e41b85bfe40baea1e3b9474ee38f2d78e388d697e37f5dabe36fa355e35d3fd8e3501380e34dadace3289da8e30df211e3038371e2fee027e2f9a903e2f73a11e2dce0b0e2d1c9bae2c0314fe2b50a36e29df188e28ec4fbe27f8974e23c15bbe22f5b9ce227018ee21d3ceee1e4d452e1d7347fe1bcf632e1b9431ae178769ee173acfee149eaa2e12ddecce0f26467e0dc51f5e0cece21e0a773f2e0783363e06f8279
  | 7, 42 => 0xeb75c9ddeb5bbcf8eb3f3040eb222eefeb0226c4eadc87a5eabfde29eaa78c21ea8b3a97ea6a2fdcea4bd33bea487011ea25d6afea20e6d9ea181b8be9c5cdc5e9a376e3e99fd577e99a214ae9942c9ce984f115e9606b9be935373ae92abc3fe8e94be2e8e0e302e8d9c676e8d72dc6e8bab8e2e8b32ee1e891e6c1e881f5cbe8756fc2e8542496e84b73e1e843e245e8356cd5e8336057e818e80be811424ae7deeac6e7b8a9d0e77177a8e7590b5ae75621b1e73ba6c9e6f44342e6e489dbe6bd8343e6b4013ee69551c9e67f8be1e661228be64e9498e6341ff9e62b425de626c786e617c15fe60d5684e5ffadd5e5f2c308e5e1b3ece5dd3acbe5ae6e8c
  | 7, 43 => 0xf05897d3f04f03a7f047ce9cf038ea50f024216ff021a4a0f01def1df019cc81f0197ddbf01745ffeff26163eff20803efe61ae5efced98defa703a7efa31478ef7db586ef7ab892ef767b0aef6b2279ef57b8faef55a438ef416d3aef335fc1ef30fe55ef015542eef25d11eebd3a1beead141bee874af1ee35b93cee2c4487ee2ae944ee1f42e4ee12c54dee091011ee026a45edde6371edda3726edaac90eedaa6fd5ed98e6d4ed8d83bded8ab639ed6973f8ed36436aed2d3eceed26731fecf958ccecf662d8ecf0c9eaecf0a9bdece2a26cecc8d02fec99ef6dec71a0e8ec53f6baec41d777ec28e3f4ec19f343ebeee4e2ebdbf8d8eb9ae429eb944ea9
  | 7, 44 => 0xf635e596f61649e1f615496af6142bc5f60f6f16f60c94a5f60add94f5e05daef5d8d348f5c74da0f5afd511f5987f4bf58eacb7f57c34c6f55b511cf542c7dcf5262e43f50ca84ff4e4b923f4ddcee9f4c930adf4b9f515f4b303e2f4a423e9f4a1f9dcf48ea279f43f0545f43ebc84f396896af3892a6cf387d8d6f378519af3733036f363f1aef330d71bf2efbf72f2e0c010f2d5a96bf2d2bd4ef2c6f385f2b6ecdff2a525acf27b317ef25923e5f25261f5f23f930ef2372064f221363bf205c88bf1bbfcddf1a663b5f14e522ff14b850af1411580f120526df1195156f1003673f0be3d76f0a863e1f09b91cef0857a5ff07b02c5f05e0487f05ab396
  | 7, 45 => 0xfb8ae63efb88fb78fb7e7c6afb6b201bfb56d375fb3e6e67fb2abd33fb185e60fb0427a5faff2397fafde4f7faf455a0faea6e76fae88890facd23e9fac3d065faac740bfa9321d7fa83972efa4e962df9e2cc39f9cb3413f9bef3f8f9bc2ef7f99e9bb1f97a29b6f9534468f94c9c2ff91dd435f91c22e6f9131598f8eb63a8f8991ae5f874971ff848f742f8467aaaf82e5cddf821a1bdf8037aa5f7f7bbcdf7f54a0af795dc06f7813a1af761d6adf760f6a9f75ed51bf75b3d8ef751e86df75095bbf735215ef725e5d7f7239106f6fb34a4f6f4507cf6e510b7f6e2d052f6e10719f6cf8829f6c91ddef68e4a3df65e2a99f64f4555f644b462f63f4529
  | 7, 46 => 0xffff0634fffea3a6ffedf5a5ffc88b52ffb86463ff9e8286ff945926ff86098aff74b5d2ff640b3dff5580edff1f3ecefef3e63efedb56c1febfc87dfebad3befeba0621fe971ab2fe7e7e7afe70fa14fe55b94cfe554becfe24198cfdc78ca5fdc2da42fdc16ae1fda6a532fd90ee05fd73f514fd676c26fd5bb094fd43650bfd28522efd00dc56fcf3bd51fc8bca0cfc8aea43fc697111fc68aba3fc4bd04bfc4b7712fc457a4bfc2978a8fc245a73fc24013afc20dd5afc1f4ed7fc17f959fc0462fafbfc5270fbe87b9efbc7748afb9c1d90
  | 8, 0 => 0x126f593f126ac74e122bc8a911c9fc5911b6e00f117fcfcb111d5c611101c9f510dfc44d109989db108cbea2101b3e7b0f970d4b0f52f7e70f1c517e0edbf9e70eb2ba8a0de1f81f0db6ae630db3a33c0d359d660d31a8270cf6d6570cd4669f0cd29d6b0cc838990c5bdf350c11c00d0bedd9ed0b8bbf6b0b5d6d290b203b970ae68dfb0a4a180909efeca509d69a7109c8d28f093db6800907828d07f0d0240790ca2a07852a5a0769545207540f080626d89105a02dba059994e104e56c6204be9b5d0451cc9a0402104d03e5727603490f6b02f5fddb02cb09950253480f01c0cf2f019bcd0d01737d880122554d011dc73700f26ece009cec3f007bfa2a
  | 8, 1 => 0x26dddbc7268e2ccc25e0085925db464a2563fe192547379b25029ba3250036df24f1d90e24ce7c8c24923197241a19e72238b79e2232fccd2209c14921f40ce021d460ea21a9023c20bd10b420321bce1feb40ca1fbe639e1f96edc61eaec2be1e08fcca1dbf2e791da0f8bb1d43fbd41d3ebfa81d291e511d22f2e51d0c61251cc1ea541c3bd1d81c1160c61c02e4e51b9b06e31b70b2791ad3e37a1a6beff41a51558f1a28899f19c3701b19959b0d1983ef5b194eea6e1917953718ed5c0818b98c201867ad1418097fbf180356601741648716c885cc169ead13167ebc1d167506e1147be17a14755aa7140ddc321387a9d5133606d912d88d1712766fe6
  | 8, 2 => 0x3f521ef63ecde4943eca17bc3e22f7d83e0da1cd3d88f5423d628f123d41059b3d0bb5b13d084ce73c8ae61d3c79d3023c05e1c63bcc4b8e3b9517d93a4a87f939983571387f886f37a8b67b36aa1577369a69433661bf2536209e1535e8537e35db239335c89bc935958136356e0b5e352b3a5934d1c21a33e83ed833dbc03533c0c90033ac494933833edf33513a6032c96d1e3265f79931bd3e1b31b30d7c315f0dca313507a630c2219f30b17a1b30a9414830797d6f3069bd2d2ff1212a2ee5f83b2dbb214e2d6782ad2cf45da32b7a0cc62b5379482b384c952aa4095a2a5066c529e93d1729a772d9293de18527ded55727a4a97827928aca26f479f9
  | 8, 3 => 0x4fc5f4ae4f4e6d214eb1e7524def43ed4dcff4e94d2e4be94d2885244cfebf194cd3f7294cccf8674c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b43cfa04b36c4a04b0d46544ae5bac34a93910d49dfd61949dab08a49c137dd4937a4af490e14d748be36e947e56217479da6ee479295b946f3f1d646d9577146cd9c50465f78f8465969df45db640945d1eda145c57163452bb7f644ea4890449d41de4433319843fdcee443cfd02243cc419643cb072843a4cbbe438c549e438a0115436b49e542ed440f42a809fe41e4c453414c6349412582f040fd5c8940b9cff8409e34a4408d4406400015073ff9d5ab3ff1a89f3fd89f2f3fd242ec3fc0243e
  | 8, 4 => 0x63ff7f4763e020e463d8096f63ce023663b2ef3863716914630363cc6271ccbe626c61f9621b7fc5620d6f8d61fe3406611f6657606aaea5604bbc7e6013f4555fecffb25eec2d245ebd6c475e810ced5e4f53365e471a635c6c86d75c5597f65c0fa18f5bf8a09c5bcd8fcd5b92ecf35b919bb95b1760205ad310425ac80da45ab5abb15a9a3362595bb8d459428c4e572b3dcc56c7b294567ab1f456713ef9563d6c9d563a3637560409b255b00d5b55a96084559741d6555e780a552f3dc75514da2a53fc1e2653e4bf65532b31af52c6dafb52b2351452652dd552377d0751d26b8151529dc45123e01950d632f750c1bb7d50a840dd509cfade4fed6a86
  | 8, 5 => 0x76374ac775b7bbb0759045d8749a204b745985b37437449d740279ad73f742fa73be14ec73a4843a739f2b397391a15173793d24735a86ea733d135671cfbe3471801e44712a2db970e422b0706ffaba705b213270519bba70227bd6700149d46fef2b266f653f376f36b6b86ee525036ea16f056e3ca8b56d97aec66d42739e6cd46e566c96dad26bf88c416bf5ec266bee9c076be3cd786bb673cc6b9b78996b58cb236b3d020a6afb3f026af4746f6ad542766a75398c6a498d116a314b076a0e5a806a04d46d69904ec96986998d6952e2d969415288690b0d3967af13ba67360e8c6716b47367108e526640f86d6608c413655be55d64bb1a686438425e
  | 8, 6 => 0x8a713de389941c668969c3558911bc2488c8f86088c3fb858899f1fd881c49d6877f470c86ac8c48861b4d8585db428985b3ccb1859d96c685776cca84fccbd184d2c17584d0ab2d842625b584135e958402ce3784013fe7838b8166836a9b7e83199136824f20f6824ebd768246921481f4635f812fe8bb811ec7de80cb920780b18522809d616c8077f719804dee4d80067e947fbb0c1d7f82a65d7f1e4fa97e2a903d7dd7bdf57db0481d7c3a52057b9abeb87b7c8fb07b3302f57af98ef17ac297f57a9238007a5bb7ea79fc07f67985c097794886ac7937382478e4f5a278a5dbaa787e65d2780ed73277e48d2577d5519e76cf8eee76b73a4776518918
  | 8, 7 => 0x9deb9d439de491ff9dd97e959dc6e8679d717a869d3b975e9cf9c3bc9c4dfd449c26fc249c0a3ca09b87d20b9b2c66e99b237b579b0e75849a80d3c49a7af97c9a02cdee99661cd89941b91698b9baf898a7fe439825ead297b3be8397a2ad88979476b89790a9e0977c745d97181da996f519d99629213695feb81b95cb9afe95b97c50958aec45955b050b94ea215094dbd1b49492ddb294213f909406f9df93a06ffc923c7675917f8e9791505196913e368f90dec3a290c0e845909436918f95124e8f66a91b8f0252678ef731fc8ed4acb68ea1b5b78e5c135a8e349d828e3118c78dbf9f568d452c7b8c27a7848c1ee6088b9a7c8c8b3625d88ac1d328
  | 8, 8 => 0xb5e0fc76b535655eb4e018a8b401a675b399a266b2a876d2b25ec8e9b1f1f8aeb19e29acb1838f47b158ad0fb14a7c74b1295a81b0b62913b0b06ff8b0316723afe37ca7af99e6ccaf8e44b8af7aafbbaf359018af1d0a4eae9fb3e9ae6ff2a8ae5dd3faae08364cad1f9a1cacab5189aba7945fab75d046a99d0106a96bd003a9536d8da91c00b9a8fc3611a8f48ae1a8aceb64a888922ba7787976a72f6990a6bea662a64e8b36a643b4c5a61c3eeda5ef21d7a5c5513da5938a8ba5312b42a4c92733a451de4ea3d3d878a3ac4ce7a37b0919a2729855a184c90da0c6aa12a0bdc985a08ce91fa0643912a05927dda039bc459ee8d9bc9e34edaf9df24a1a
  | 8, 9 => 0xca93785dca1e5d15c9ad816cc972257ac92fe007c90dcec6c8bac5fac88323f1c87c4895c7fd48dcc7abb727c76b3ee8c74aa3c2c6b20031c6579413c629c73fc58557c3c54d108ec492f2f4c440432fc3dbec7bc3753fb4c33bcbb0c3101f35c2d474bfc242cba7c2157f87c18ac36bc1522335c11b76cfc0edcc81c09467eac08ae272c088584ac026c9e4bfb0bb14bf942fc8bf42ed9bbe435d69be2c3e52bda29274bd95ab3dbd880469bc79815cbc327097bb553d6fbb32f41dbaf4e799bab4727abaa031c9ba11faf3b96ac126b940c30cb93140c9b9046fc8b8db3bf4b8b93da7b806c79fb7c62c7eb7aa7e56b7794bf6b6c9277eb6c414e4b5f481db
  | 8, 10 => 0xde7c5035de139a83ddb2f137dd21c15adc52138adbe0235adb747efcdb27b5cbdae1e332dabcacbbdab6ff36da70651bda5e734eda18a1ddda025fd3d9f67adfd9e2caf7d99ad6ebd992242bd963f390d7fdd228d7c3a15ed7c1c93cd7b2eb4bd749a837d71460e3d69e5019d676da41d6363344d5be2d13d58f793dd544585fd4c65289d3f99519d3f12e28d358ca24d304bc80d2c7c583d2b37aa2d277431ed271ba71d20f18d0d202c94dd175aa0ed118e234d111535ad0ab1f49d09be3c2d0774f61cff609b7cee4c42bceca0d03cd819857cd79adfbcd52d7cdcccd458fcca5cfb7cc39a4bbcbcb9f73cb78c448cb5da1a9cad7f953ca965058ca94fea2
  | 8, 11 => 0xf4b6683ef46969daf452118af42e45c1f3f2f90df38a0ecff36e4cfcf2084b3af1de1c4af1dccc71f179c596f0715766f071128bf05ab396ef2e9b0feeb98278ee9a4055ee18b783edacebaceda087bded98e6d4ed71f1d3ed6bfb6decf3ebfdece124ddeccf062fec4ae460ec23b66cebf3dd49ebeba476ebe13684eb6b0ca8eb5bd121eb5881baeb406b8feb1c83beeacf38b1eac36ef1eaa4dc92e9877a69e95ac8b5e892c0b4e7baf5ffe78c552be72b167be7125d9fe6c3db03e6918e0be68136c5e62388c3e5856fa9e5563db7e50d18f3e337d007e286305de27df1c3e2182b15e1f93430e1c02f6ee183f5d5e0b0bd65e03fa7b4df0b1436deae0fc1
  | 8, 12 => 0xffb3f673ff652815fee14d72feceb7ccfebb539efe96364ffdf7bd66fdf4a2a0fd76da79fce97b37fcd4c3e5fbcfa734fba0a51cfb3c38d9fb1f7172faa3a2ccfa359d84f8efc2edf87f3071f8037aa5f7af6be0f7a272fef779aaaaf75ba0adf6b22f67f6a010b9f687dafdf5b49804f542c7dcf4ed8e48f4da989f
  | 9, 0 => 0xf9554771f92dd199eab44034df3078b4c708d5a6c68acfd0c43bc065c0a94172ba47a138b749d50ab158ad0fa0e187959437159c8f8b65ae8302b3d669904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf17a485a0043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x230a2992606006110d038c00000002c64900001183240e30300000000242080032454048c00004a20807180001043100a300002280b192600003240e048c000064a0803180000c94350c303003086481c6000060504038c00000022a07101000000000a101003286480c60000614c9048c0c008c99209181800553200e302ec1920b208801d93101631500c000a9900718176504058c9400eca180b21a806000000000000400000006488096519058c94000000000000009d931016315000000000007080f650c0590d400
  | 1 => 0x21a86014606000010d43080800070a8091818010532504303002084a01c600000000003841000001900710100000450c9202002086a00c6060032406038c00008c0aa07181801814100a3000022a8a1926000032514314c0c000d20805181800c5324c4300003086481c606000000032441400649aa821818019432412300001928a10a6000036485038c0000001a805101000000008d101000320b1926000015454038c00006202c62980001813100e300001326a00c6000036494038c0c000002c64901800c953109303
  | 2 => 0x1880b18a6060061115324c00006480c091818000000108102000006498840600460c9038c00008c82c64980000000000a105002080b1926060051514324c0c008aa286498180099510c9300002320301c606000180e048c00000d192091800000002812202002880b1926000043016434c00000022a0510100145510c9303002080301460000464d4018c0c008c28a64980000004300e20200034a4a186000041006038c0c00050a80918000059058c9300000140702460000650c5048c00008c82c62980000000010d104
  | 3 => 0x1c2040032504310c0c00a09928218000118510c9300001b24a01c600003254c424c00000302c64980000c935085300002086201c6000003816324c0c000021064101001493250c30300230a2192606003250d430c0000001a809101000060280e300000000000000a006250c038c0000ca19209181801154500e3030028aa21926000000108038808000301c09181800001540e20200034648246060041144324c000082a0805181800c53100a30000034a21926060032416410c00000002c841010009803812303
  | 4 => 0x21820400460c5038c00008c18a05181800c95110d303001326a00c606000000034441000002826410100115058c9303003108a81c60000460c9018c0c008c10a0718000000450c82020030a6480c6000035514214c0c000029086901000c94100e3030020a64a086000025006038c0c000d20805180000000000000300000a0a104040006895310c00000002c86101000c901812300001926aa08600000000000000800ca1920318180000000c8102002928a18a6000000015038808008c80c071800001a450c9303
  | 5 => 0x348201c6000032544434c00000012a071010001a4100e303002306480c6000015504038c0c00c4a1a86180001953250430000000640244040036485410c0c00c222a6498180119350063000023264a086060032515018c0c0000218051010000a03812303001326201c60000354c9410c0c00030140918000059058c9303002320b19260600464c9410c000082014071818001a450c93000010aa21926000000000000000002aa0807180000c9410c4300001280301c600000010403880c00c219209181800c903812303
  | 6 => 0x232a299260000524c9430c000084a28649818019443406300001928200c606000010c3208080082a0807180001153240630300034a219260000604c4028c0000648a8091818009803812300001326a02460600410d4018c0000c221a051800019421412300002080b1926000026055038c00006c90a09180001181540e300001aa64a086000045144324c0c000302c64981800d92140e303000004a02440400464c9038c0c00a49926298000141324c4300003086482460000264d4048c0000c6a1207180000c9450c5300
  | 7 => 0x1928a80c6000046406028c00008200c07180000c935085303003280501c60000000000284180082288649818018532406303001920b20860600464c9018c0c000001407101001043100e303003280501c60600464c9018c000003014091818001a5250c303000320b1926060052514314c0c00001880710180095324c4303001928201c6000051016324c0c008a99203180001190588530300000649904040046406028c0c00a2a2864980000c90180e3030018a649886060016416434c00008a288649800000e058c9300
  | 8 => 0x1288201c606004350c028c0000c29920718000109450c930000292a221a6060036485048c0c008aa886498180185325043000000c0501c606000000e04880800c4a180718180149324c530300232648246000045544324c00006298805181800062500e300003128699260000460c5028c000000212841010010c0590d303002280b1926060051416324c00008200c05181801844340e30300312629886000002854048c0c00ca18a0918180119058c5303001b24aa086000036495410c0c008c82c429800010d3250c303
  | 9 => 0x8401440400254c9410c0000c4a1a86181801193240e3000020a8201c6060062514324c0c00c299282181801042500e303001302a81c6060043515038c0c00ca992821818001a254c43030028a0b192606000000001841800c498a6218180115058c930000000620144060003854048c00004c9880718180000000851060021a64a1860000460d5214c0000c422a07181801182140e3030022a8a01c6000041504028c0000000000708280000058c82020012a6498860000000d5420808002a8a807181801040280e300
  | 10 => 0x82014400000000e04880c000012a8210000000324c42000000064a0840000000d42148000000014071000000032406200000006498a4060021544324c0c006c90a82180000c92550430000292a221a600006250d324c0c008ca8a64981800d545085300003128a1926000001894038c0c004ca8864981800004100a203000b20b21a60600460d5214c0c00ca21a03181800c9450853030000064a08406006110d028c0c00ca10a09181801183140e3030030a6482460000410c4028c0c00c2992071818018d4240e303
  | 11 => 0xb21240000000540488000000288649018000042406203000006a90a400000014141080000002086210180000314122030000064824406000010d0488000000192071000000045406200000000000000c0000000420410000021a86100000004350c203000008a19240000000c901880c000001c091000000005904203000008a81c40000000c54108000000212821000000045085200000006a0244060000000048408000010a82100000000010d102000006481c4060000000028408000020a0710180000504c4200
  | 12 => 0x2a81c4060000105028800000021a05100000003140e200000004a01c4000000085038800000028a649018000045485200000006298840000000d521480c00001928610000000410c42000000086a08400000000a048800000020a82101800003241220000000a221a4000000104018800000018a6210180000018122030000086814404000010932480c0000014071018000035504200000000301c406000011532480000000aa0710000000000c9102000008601c400000010c03880c0000288649000000041504200
  | 13 => 0x86014400000005403880000001aa8210180000450c5200000008481c40000000d421480c000000062081800004500e20200000a498a4000000006028800000012a6210000000434122030000064a18406000009503880c00002080710000000454c5200000004280c400000011501880c00001a80910000000450c9203000000301440600000c943480c0000292861018000015012203000004a01c406000011532480c000022807101800005110d203000000b18a4060000006038800000021209101800003140a203
  | 14 => 0x8480c400000008541080c000019282900000005250c200000008a81c40600000c501880000001926290000000254c4203000000b10a4060000006048800000010a0910000000450852030000064a1a400000000002841000002080310180000514c9200000006490a400000011403880000001a80310180000424c9200000006201c40000000c941480c000002c86900000004300a20300000868244040000000424408000002c82100000004340a2030000005024406000011431480c00001a803100000002540e200
  | 15 => 0x4a01c404000010d32480c000010a091018000043406200000008680c4060000016314800000019205101000002140620300000a621240000000c503880c000012a82101800000590d2030000062a084060000109048800000020a0710000000524c52030000062814400000010d038800000021a07101800001500e203000000020820600000c9038808000018a09100000005250d2000000082814406000010d41080c000010a07101800004240e2020000062014400000014d4248000000192841010000045485203
  | 16 => 0x14200000000021440c000000086881800000010c100000000000c200000000041440c0000000868800000000006103000000010a2000000000038400000000062080000000010910300000001922060000000424400000000009081800000000e103000008681c404000010d420808000020a64900000004240e20300000a4a1a406000014d42480c00002128210180000434c9200000000b10a400000010532480c00002988490180000454c5203000006482440400000c501880c000002c849018000032485203
  | 17 => 0x2182060000000414400000000009080000000000a1030000000192200000000031440c00000008208000000000c5100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x30010080002c010140a0240801c0201805010030040200400
  | 6, 0 => 0x4024054230141008821018200441f0781d0701b068190181805c010581505013048110400f0380d
  | 6, 1 => 0xd0300dc36074050d4060d0060d0050cc320c405014010c02f0b8060b42c0ac1c0a8290a02709825
  | 6, 2 => 0x128490b00104803120471004601436114440cc430404210440014050fc3e0f43c0b03b0e8010e438
  | 6, 3 => 0x1801017c501785d1705b16859044100841000406160571585515053148511404f1384d1301b12c06
  | 6, 4 => 0x1c8711c06f1b849004441886d1b052040510146b1a85e1a46819c6619403014590146418c6210061
  | 6, 5 => 0x2148420c8220401200011cc7f08c7e1f47c1ec7a0c879140781dc76014751d01c1cc660040500405
  | 6, 6 => 0x1492244900648f014170588e2347109c3d04c102308b228101008201889058881a85704c8721806
  | 6, 7 => 0x100170409b21003274052709b268990a49825c2510006258892544606c572509306c1e1547f01475
  | 6, 8 => 0x2acaa2a45e2a00509c7c0c0a70041a298a52188c01406290a3014012881628463044a00149f0989e
  | 6, 9 => 0x40062ccb210c9a1241b2040510076244010446a100730d8b12c0af1003922c6a2b886014ad03cac
  | 6, 10 => 0x2c0bf0e8be2f4bc04440168bb21410014492e806004062e4b81f42711c0513c992dcb62d406014b4
  | 6, 11 => 0x31cc61b8590e84407490004c5178010189b06c05018c4040c31c4641305a308450041810cc1004c0
  | 6, 12 => 0x43b3403a014cf0e810100063381b00c3421c0333406014cc32cca1e0101acc916860320440e470
  | 6, 13 => 0x2184036c13368d92a4b2220d835c223580301440018813548608cd41f44d34c88120d22b0d12ac40
  | 6, 14 => 0x2a07c38c4c218a42200109897254e23845d0182408405380102084a37c013787c3741e018dc22805
  | 6, 15 => 0xe828398ad1b4272980f018e5324052a0010a07c0e869390a428c821200507c3403c0500c030144d
  | 6, 16 => 0x3c8f10f89e3c0b42f82e090ef3b8052eced3b02904047018821f41019c3a3acea2bc053a4e839c05
  | 6, 17 => 0xa4443d8181640600cbf2b02b36c73040272f8f5040402d471184f4310c32ec7f01805354ad3cc6a
  | 6, 18 => 0x5001106a3fc402302c018cb164fe3f403040cf1a0fc3ec3e014bb300fa1a8f93e0f730c333085f
  | 6, 19 => 0x1003b3402908c05184ce014e4420e941d06014400190541067044c30050332d02404a1288a538c7f
  | 6, 20 => 0x18400850e0150d228f71a46739c400048c164ea430050750b280d4429093b46b0bc061b4d10e801
  | 6, 21 => 0x454e2450e12b00544c402c0bd2d5121c8970040535111180e10f0dc2941b440791fcef3650f01462
  | 6, 22 => 0x38461434053a44c0400f034fc3d1191fc1a0e8eb458013e40628c7b1287a0e5180187145cfe45840
  | 6, 23 => 0x70c74791d0188f0400501405348bd3306a3a4054704007c1b0408d42cbd2bc130143121d1b0551a
  | 6, 24 => 0x14c334848100c480b0050acc430836019200c8050483e4211f2f90b2806a278b409c300bc050b038
  | 6, 25 => 0x499250e0104900112005018cb01405005230b1223bc063f8d4100513ec44208330144f018f50f806
  | 6, 26 => 0x30006358863c0c44a5281105b0145a16c052f4050145e174d12c041158273d44906d270a055294ce
  | 6, 27 => 0x4b52c04073440051a8060142906d2b070624a8dc00c710142e288781640518c10198011880607c59
  | 6, 28 => 0xc400cc8705cd6014161ec7c3f47a33d2f0f8130400121524200734b87205405004ef1f8811f4e2
  | 6, 29 => 0x120052580624c9023c06234534c4840049b09d1604c054588735c392f0943bc6a00d30084284386a
  | 6, 30 => 0x1827134bd4d8b80193501406458a13811e12cf54d0391a08f1f1334c8d20150c174012701033005
  | 6, 31 => 0x2f4051248106cae004403ec05135380184003cac4a42f288a54a06a179371a80139cab2a80500468
  | 6, 32 => 0x2f4774b4404981100466168f1214eb0053b04001200d41cd3a08c014e4b33607e2d48e014863d410
  | 6, 33 => 0x2248c50540110102545901496074c04fd3e134391d4063505a0413d0046001448074c00180549d3c
  | 6, 34 => 0xe8c727cab2240139c1b480123fc19284d304806101435080604848168ca4406b2f01026c7d270c2
  | 6, 35 => 0x3d4b435cfd33cd84902e510ae014d54fc1001459018b40146a06c3e1ecac1e92e00c01220063401c
  | 6, 36 => 0x1e40539ca6014210187c00460458d7004345183949538514054fc0536c134384d019374906b00450
  | 6, 37 => 0x160e4084010414a1ad3f154e05240f120f538c7c06c012a0055207c015014ecc751c86014a43f840
  | 6, 38 => 0x8c06014be04425004051a8bb3ac82054681f4060180f10839014a552cca39c1a1b41d394063d4ff
  | 6, 39 => 0x2145900c270c0032d4062ac732fc1b1a0d80154e09cc430d4d53001014eb014013d46f3c8103bc28
  | 6, 40 => 0x53c05308e912c140b006110591a08632c060d8f91154412916108fe104443e0f60e4f71200501401
  | 6, 41 => 0x458353cc0300d500a0a8480ff39c40014bd00422154200bc91148511a81b2a4b84d44f139475208b
  | 6, 42 => 0x1c0211b8a40140100c0500444014ba01922178a02d151040290bc2d0044d190c2014051d46d39806
  | 6, 43 => 0x47c2b01916100282ad1327c5301512530054b8101e0770140522c0506ce10f0ef1986b35c011c499
  | 6, 44 => 0x1004c4647d00c1a558100194e0407d2e07d5555401901014603dce0120fe54c060e43a0401b54879
  | 6, 45 => 0xe8e9
  | 7, 0 => 0x5ac011016a018065a56859d66594065916358805581615805c4355f5795d5715b569592194756157
  | 7, 1 => 0x185795e1775bd765d4065d0860e9635896e5cc035c97129971085700196f210065b8055916d5b09f
  | 7, 2 => 0x219850197000d846000660d8206d816014c578505dc06568065ad7d5fd7e06ca25f53f0417c5ed7a
  | 7, 3 => 0x5b42164558640030f9475b58f6395e0198c1fd811bc066258d6318b27c01629890198861d5f5d586
  | 7, 4 => 0x685a05a19f6799d6701066d605a99a6641b0757a00575019726600665d756599558d9427d9264d92
  | 7, 5 => 0x5783a69c036997b6940563da4579845a48468c5c27d6a6899551c050756e5983e57c8600c060054c
  | 7, 6 => 0x6c1af6b806005ad289ac5656f5bd6e015891d4066ac9f1216d6ad9704180019aa6a56d6a5746a177
  | 7, 7 => 0x6715e2195b2189f6d4032987f6d0066cd5d1fdb25f55758d910e00668990074840857a631b100d79
  | 7, 8 => 0x5e1a7579826b516605605a17c58dba5655b0199759d596e5b862486019b70145c101b65b4a253003
  | 7, 9 => 0x6b17d0141b6ad62689ac0189f701bf59968015ab6f8066a58727c8422dbd1718a6b0a26f190019bb
  | 7, 10 => 0x18f55d0015d1a256d6621979019c56607f218846b0057117721840210031c5c3245c20187f7056b
  | 7, 11 => 0x718015e806681b55b589171a6649866c5b25cd75574062189f0159f01899019a15b96f690035c974
  | 7, 12 => 0x731816cdcb0185c0188b019b15e81d729626f021725815d47f27dc26188c7217100d8e71c0629801
  | 7, 13 => 0x18055ddcf00d7d2885c5a0065a17d6a1c2575ce1fdcd0195f019ae5b95d0e40369c86018860417d
  | 7, 14 => 0x69410599c30e98001806085d159401691c5018065e9c60e1ac560065bdbc5d4a656c037416e1716d
  | 7, 15 => 0x628101708675406019ab7518574c5c17188741b96a59b621865687f5dd5f019d20186f0147f5f58c
  | 7, 16 => 0xd7527c86761596bc066d5986d58658d47601585bdd70198d5b801560037595b019715b5ac5ed8c
  | 7, 17 => 0x198c734066a19521975289db015bc68406569a9171ac10158019c80047f6358656005769d95303a
  | 7, 18 => 0x759ac571c35656677185019ab5e57200c030187f599c3561a976c84599825799b61c6a7142166806
  | 7, 19 => 0x759b1728035ddcd231945d57d041795b9a8715907149f230841bd8f06d5b005990140677406019b6
  | 7, 20 => 0x6b15d6256e5c4055c54c66c2900d476d96600590219ab7700566da96f9b0625de691b5605da59180
  | 7, 21 => 0x218bd5ddc151c066d8406f1ae5f54700c065e58d019b6041615a57d564036b1df5b0a21404d61c40
  | 7, 22 => 0x6f5815e9bc231a25ac4d264015f5a400d87015e2085ac171bf5b9e17400601406655b3101db019e0
  | 7, 23 => 0x73d58101847058f6055f664101fc066219e218065e9a46c5e45b1c069de35c5905895b6d99072d77
  | 7, 24 => 0x5808665158578056197970c1d60c8664de6018860145c63187005d900dd6795ab084060186f31da9
  | 7, 25 => 0x2180558dae1a98064963019e86401000dbb73977019c96057a5f41b5dc051717d75174605e7644a2
  | 7, 26 => 0x756f00d62219cb5c83a01803074030148451c7f6059627c847a9e900dae2116a755c90195f1a9a4
  | 7, 27 => 0x7658f019970199b2119b6b05b019620195e040a67adab6f16b581bf5c1c85bc6f6b5756990d56005
  | 7, 28 => 0x2881d5ddd60e9665897d00d6100d6f5bd74219ee7b5a46b006761ec019646480151c0321162649c3
  | 7, 29 => 0x6b9b658d84299887c59f770066b0a60185c69006719dc219f02895e1bdef51d7b00d8d101a2751cc
  | 7, 30 => 0x1857500deb6b8032115b06d9261c051716f5f5c300d630182131dc07adc36040361979671e96b159
  | 7, 31 => 0x219870a54c4fd6c6bc01018035bc03219f26c405210036b005560866cd58665d12301b019625dddd
  | 7, 32 => 0x64401018060f9d8578030147f5d1635bd91641b16d8056115b019dc66df36059a2301b1d484040a6
  | 7, 33 => 0x6415d1fd8e6a0866056f6b07f6b1b1620a66015c5317077158651ef56c0663dbc6f09f7d16d2117e
  | 7, 34 => 0x6f8a65c59061d705f49f5d580170031fdb00181b27d81531f51015e218e770dab2180600c0659c05
  | 7, 35 => 0x73547019f77d9ae565816f8065756c5998100d893d47f1fdae63d5e701676c40600c8b00dd1171ae
  | 7, 36 => 0x67c38640036b4065a5d76e9815e80669c7f211975809f0457d00c7f6c4485f80663d6801974041b6
  | 7, 37 => 0x645b176c010045c299a27001d6218d6a16263c4d018105e98e43570605896497f01805019ac57d75
  | 7, 38 => 0x6b07f51c2101806744065807f58cc700dd85d08678de0014066b9b90a5d457c0623166705f8219dc
  | 7, 39 => 0x58d816488664c015d0065b9b16d5b35b8065a05c171cf5f5eb77dd4299d81716d00c0100d8701806
  | 7, 40 => 0x1000672ca2299586401d6f006599a46edd2605815bd5e100052106a5d15b00d62018057e59769c06
  | 7, 41 => 0x199756591019927e96f1bc065a15b66c06595d45cdd86318d6156a68821754010181d0196701840
  | 7, 42 => 0x69c5c3d5fd6247f005641fc107280600d90664031fd4700d6f619b561d8165021760e7015fc7ec10
  | 7, 43 => 0x5b1ff7f9697c438004060187f015a92116e69dd1621c35316f019da754067b9b63d5a61fc0669c8b
  | 7, 44 => 0x6bd6c669810e97917116671b156c866c5c200d6601999231db6d5685bd847615c5d00600d6e721d4
  | 7, 45 => 0x230407040658c0357d7a0194770803611955c13f00d7a55dbd0756e8017a65c067156f018865d406
  | 7, 46 => 0x6de7219c561d6c219647f57e0198f5300306c5c5b5ac004065c5f466c5c019708058e57187731b9
  | 7, 47 => 0x59d7d00da9219f2018bd639935f40663d6f5d55e27c062100674040571d86ec066d5775616f6b15f
  | 7, 48 => 0x1857101603689a46197178dbe211740e1fa60570808015dd7a219841fc105d40670977019ab01975
  | 7, 49 => 0x1806705a906d5869d476415958deb701a7655a5019815a1ca245743d46f74dd46a9747707f599de
  | 7, 50 => 0x6885c65d5e0198922dc2765975c47f5308c00c066587f7740139c406fdf55b5f70199100dab5dd6f
  | 7, 51 => 0x185c27d6267d5e00c015e88c5fc0651c6f2180660162698067417e565766d0a25b5916b40322c3a
  | 7, 52 => 0x7ade90181b29803649160e9e3689cf4598e1004d7707f2116e5a006689ee019ae07588620ed0195b
  | 7, 53 => 0x6eca645884645df0840366c0600dcb23157015b55797d3b5a76c5777dde56c562014065bd6f5b97d
  | 7, 54 => 0x65dc33b5bc6e5b600d771fd4c218066e5dc6885c06d89778015f5840195b00de7675c46915b04006
  | 7, 55 => 0x75c06b1626a5622115e019778155b66c6a7be040199b17011679a700d6e6b188231b558c0161440
  | 7, 56 => 0x6049f0141b5f80661c7f5f95f5d57d019671fd6d019c500c036b1fc55ca206c06171a201806019f5
  | 7, 57 => 0x6c5da01806638030041b0196f581871fd470e80301886735c26adac64003219663d566811a87b81d
  | 7, 58 => 0x19b2299cd5316d7c401794a66f1780159c019c55d4ed00558589c6761af041c21fd7d6f1c369850
  | 7, 59 => 0x5f5c35d403640716408c0140559d6e819b55dc71605ce6f00300dcd5a1a7230916180657d890749f
  | 7, 60 => 0x6b05c70c9f7495f0755b5f607135bc17197799c2289ec6ac03005d663d5b5c566289d42886a0185c
  | 7, 61 => 0x5b41d565ae5f49f7055c06d7968197561ae63006599b5740061fd6300560019cc1700677c05599ae
  | 7, 62 => 0x56208598057197b6b01b005d0624035dd7500c115f4ed01962018756180100c06085a2561a20747f
  | 7, 63 => 0x7dd75588866195e014016b1b1759fa1fc03019c07490d041d9019b65c17e5b9f2770065adeb01983
  | 7, 64 => 0x60159745755f8067599b65ce7705927b57e04006631ab5b57a019d96500127dd36a5d45896d69c06
  | 7, 65 => 0x7f0862108422dae5e5630857f1720159006630061fd6f6b5bd5bddd018036b09f219a41fc8606db6
  | 7, 66 => 0x6401d7e1e300c0624406699dc5d86a0196d73da229a00074065996651dd927dae56c037c95b2f406
  | 7, 67 => 0x695e96057a0185c7616f6b803264065640677d5e5f45c015852896f591844599b2880663185639dc
  | 7, 68 => 0x5b9a827c105f4067cd475d9931018f0196e018a6019f458803598c76ac4001990019a9015d56c594
  | 7, 69 => 0x180174405679785e8015e8036919b58d605d57d5d4031fda72893f51c1b675775e40627dac751cc
  | 7, 70 => 0x6057a10006018067c981219817bdd47b15f5897d57db15b15b39d8c691fc625ac289d1614a6589e9
  | 7, 71 => 0x561d801a0a5dd8f59406219f8170e701806769586f1eb0156682596219625b5907516d0180501971
  | 7, 72 => 0x5807f6c406019927d57d041a85ddb128803619f6635f10197d6c81d141f5591ee51d907618101970
  | 7, 73 => 0x6357a7601d019660e5870042156006598065d49f6649f2103a06c0600da46ac8422d587d5d33d563
  | 7, 74 => 0x16c102181d5bde65b87f5655c245925656f5dc0316d7556da6801ae56dce5e98765c0670c0374406
  | 7, 75 => 0x7cc5b289fd0183a6ac407616f5b00581dac830995ec035d1a273406265646b9d65b17682dcc2307f
  | 7, 76 => 0x5888c588036d9c30185c6b0035b00664570019660405c1718d740015f47f014860195b019ad689b5
  | 7, 77 => 0x74c067716b5996e7ed836400661c0301821619c36b147758407e963561ae27c5c6319461d4c29992
  | 7, 78 => 0x1806019ac019b66cdb5019ed231705c559825625797701a0d5d04d00568018406d97d675586999f
  | 7, 79 => 0x6c88c48806839d916dd67041d78dc35bc064bd5f5c15d6502157dec70405575815d16f1d42117084
  | 7, 80 => 0x219ac1fc1b0e97a041ac590035d182019c60187f5d4067d9c05d16d0199b7740600c0606d9f01a00
  | 7, 81 => 0xc86018036c49f51d856b9fd6f4066a006019631709f640052101056801170066056f22d2f00da2
  | 7, 82 => 0x6755866190018066ad7e4599200406745d26a14c6043a0186a0160c7708600c3e019a900d8127c06
  | 7, 83 => 0x6c59b014065e9ba5a1d101803595a73d55e63dc56520f06c06574035f40616c065b9756354770958
  | 7, 84 => 0x6a1cf751cd6f08c678845c08b005ef6c12f5dd8760421589ae655811fda361d7d5d18558410639c2
  | 7, 85 => 0x74602101fc00e05019ad70c9f6aa0958c036a405219ae6418d019a76c805015775f9635b406015d6
  | 7, 86 => 0x804065795e6d58e58d815e94c5985c0048459dad61c5c5b94c65c21624a22118d6b1db13582741ae
  | 7, 87 => 0x6a5d268992185586418f7701d075dc00d5b61d746d00608403579bd6059a5bd850406f5a19056006
  | 7, 88 => 0x5f197651755800600c105d0066355b005d47098e00e07628030852f51d6676159738066d9666d85c
  | 7, 89 => 0x6d5c37141d2318966d8710010085990199400d621005c0f96c01a078316b0f85c0196f6fd6856c06
  | 7, 90 => 0x143a689620056d6256f1fdc2711b51fc036247f00d47101d40401b27dc201992688a22980668806
  | 7, 91 => 0x58dfb741b65b98c72597699dc5c9d85ac0358d8d60d7156c0151c0369daa019716887f219db5b1a6
  | 7, 92 => 0x5f155c06210065c1cb5ddd1211906416f6897d230066057a7ac8c6057a6356f5804d709ac58803
  | 7, 93 => 0x15e019dd74d910160261dc51fc21610067040663c05289166c54c
  | 8, 0 => 0x8421a85a19230068618485e1185e16298038548485086219641708c17213848868440321a1000deb
  | 8, 1 => 0x8721b00e18018868548688a1a8840385803862138522087c7f1fca687a1d01a1c0188c86a1b7ae12
  | 8, 2 => 0x88225891628462188a1b01a1888d6421803592118461b7ae188821d886108400601a1184e1984617
  | 8, 3 => 0x88e2021a168962300c06860867ac86894068561b846188922300e158561b27e16612268480661222
  | 8, 4 => 0x88e268948689e1e86562859620188621a1b01a10861c687ca68461b59a1501a18849eb2321e01a21
  | 8, 5 => 0x89e23844a62121300e1989a1801a1000e2500e2584c0601a1a88ca686e2159a20886218488c88e26
  | 8, 6 => 0x170862180689e257ae1700e2787e1287a1284c03719c6588068821000e238688685a23896166e406
  | 8, 7 => 0x881eb8488685a17856116e62187a21866195980629966859b987a1b2980300e1187deb8961b84624
  | 8, 8 => 0x23184019eb01a198608c218a601a217ac0386c0601a131721787a13018866e48600c038921c01a20
  | 8, 9 => 0x86e1486c038940686213018866e40627deb846100188684e231fc7f87a1d171b900e261721e880a6
  | 8, 10 => 0x8448621a1d00c0387e2385617875b9840068956489e23232108780621a188422687006892156e616
  | 8, 11 => 0x84e26899b986e2189c7f86a2285a151fc036e5eb8461085e1c8722784e2201a218961b8518485806
  | 8, 12 => 0x23226864068522188e13896258961001a1088403889eb27c7f88c0671a1388e23219eb00c9f8749f
  | 8, 13 => 0x7ae2684a158521384a1d01a1a8521f87e1688e1086162212188580688e1500e1058a1301a216e5eb
  | 8, 14 => 0xe2088e228422586dc601a228640387a1d87e1101a128521c86166886218761884e2285a168421b
  | 8, 15 => 0x8448600e1e01a2300e19598068805c8888c58a1c5880388613850068621688e118661d2180389e1a
  | 8, 16 => 0x85a1c8621c8461784a1301a1885a1689211886278896659a1684e1e844068761a7ae258622101a25
  | 8, 17 => 0x86e1984e1c8821b21a1a86c068908685886892102321b8661c86217019eb00e148485c0196286db9
  | 8, 18 => 0x2300384403219eb88e1b84e138762501a2601a13869b984406881eb00e1821a1a8840689a1585db9
  | 8, 19 => 0x86a138422589e1101a1e8462586c9f85406840a685c031fe2384e2500e25844868900689a18868a6
  | 8, 20 => 0x21a2189deb866128461e5980684e1f842247ac037ae2085e1384e1486e1b86c067ae1f00e247ac86
  | 8, 21 => 0x218068562188c0388c06842258900629a238522185a227ae26218062121b88a16896258400687486
  | 8, 22 => 0xe1284162888066e61f8461001a16896158740601a2285227219eb01a1087623842256e47f89a14
  | 8, 23 => 0x8722489c06172218662185a238416400c0387e1c21a27862181708485c848600688deb2188685a27
  | 8, 24 => 0x21c86a1884c8c01a278588688486218a688e1001a1885e141fe21862202321100deb00c0659a13
  | 9, 0 => 0xa6298a6298862188c2988c298862988c2308c230a62988c2988c2988c2308c2308c218a6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 6 => checkCutEntry dom_26 roots_26 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_448 : ∀ i, 448 ≤ i → i < 455 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 448 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 455 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)))))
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
private theorem z7_608 : ∀ i, 608 ≤ i → i < 609 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 608 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 609 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608))))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 174 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 174 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (13961666823279734272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132871__k11_aux

theorem PEqualNP.Outside.V_meta_132871__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13961666823279734272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13961666823279734272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132871__k11_aux.upper, PEqualNP.Outside.V_meta_132871__k11_aux.lower⟩
