import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126654__k11_aux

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

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf00ff00f00ff00fff00ff00f00ff00fff00ff00f00ff00fff00ff00f00ff00ff
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f00f0f0000fffff0f00f0f0000fffff0f00f0f0000fffff0f00f0f0000ffff
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x30300f0f0000ffff30300f0f0000ffff30300f0f0000ffff30300f0f0000ffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0f0f00f000000fff0f0f00f000000fff0f0f00f000000fff0f0f00f000000ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xf80ff80f88ff88fff80ff80f88ff88fff80ff80f88ff88fff80ff80f88ff88ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xb8b80f0f8888ffffb8b80f0f8888ffffb8b80f0f8888ffffb8b80f0f8888ffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3030f00f000000ff3030f00f000000ff3030f00f000000ff3030f00f000000ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xb8b8f80f888888ffb8b8f80f888888ffb8b8f80f888888ffb8b8f80f888888ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_44
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (36, 4), (12, 44), (36, 32), (40, 32), (36, 44), (40, 44)]
def r1sG : List Nat := [8, 12, 36, 12, 36, 40, 36, 40]
def r2sG : List Nat := [0, 4, 4, 44, 32, 32, 44, 44]
def mpG : Nat := 0xff
def pool6G : List Nat := [13245880467456]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7ddfb2f11366279209538aa6
  | 3, 0 => 0x85c1e5a47ddfb2f161e03713549923901135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44462220000000101000001010880000008800404000044460200000000001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x19268882
  | 3, 0, 0 => 0x15c30c9398dc27603
  | 4, 0, 0 => 0x15c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xbf45eabab5454
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f8cec837c837
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_44 == dom_44) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 5 := by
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

theorem low_44 : Lower dom_44 roots_44 goal_44 5 := S_44.noCircuit

def isoMv_52 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_52 : Lower dom_52 roots_52 goal_52 5 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44

namespace S_54
def pairsG : List (Nat × Nat) := [(16, 0), (18, 2), (20, 4), (36, 4), (22, 6), (38, 6), (20, 52), (36, 32), (48, 32), (38, 34), (50, 34), (36, 52), (48, 52), (54, 52)]
def r1sG : List Nat := [16, 18, 20, 36, 22, 38, 20, 36, 48, 38, 50, 36, 48, 54]
def r2sG : List Nat := [0, 2, 4, 4, 6, 6, 52, 32, 32, 34, 34, 52, 52, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606462103552]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 8
  | 4 => 23
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd3b7a4f3d2cb93f6c2ec4db7a3346881890a22306663ae651d7916b919435dcf
  | 4, 0 => 0xfba0d24bf36f8a29c65dec49c5dd96b6bca141e7b0f34f88890a223087dde8e77f1611307d22532a699b911865a381ff5e5f96005bf884505a48b5da580e18423fcfae593099d3e6295ce7a921c0a570114d9d8a1073d99203b0911a
  | 5, 0 => 0xe1d84cacd19745bba8c207669ac8fd7985bd89af7bb069865d3dccc23870716c0ee9ea8c0784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00a000aa0001400000000000022002200220022440055004400550000aa000000ab54000001540002800280000000045004500450045
  | 0, 1 => 0xaa00aa00aa000154000000000002a802a800000005000500050005088008800aa00aa0000000154015628022802a802a85000500550055
  | 0, 2 => 0xaa00aa00a000a14001400140000280028002a802ad0000000500000aa00aa000a000a14001400140014000000028002855005000550050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2a0662090c414989283115067314c241988203
  | 4, 0, 0 => 0x104a84b882541164a468ac5468812468aa54688a84106854988b24696434130b148082547b98543882546898b4104aa4
  | 4, 0, 1 => 0x6b0834004a33684a34104c54104a34689844008a83
  | 5, 0, 0 => 0x1a26154a06b0a340004129b44c28d5a2604aa0688254bb44c2ab44ca1540261548d809855
  | 6, 0, 0 => 0x689854
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe00098caeba2aa3557aaa3733
  | 0, 1 => 0xffff500fea2afc99dc057dddd557
  | 0, 2 => 0xfff2afcabfe054fead5030153fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe10384018c87bf1eff840e1007b3
  | 0, 1 => 0xff03840ff0387c18fc03f1efc7bf
  | 0, 2 => 0xfff3840e1ff840ff0c78300f387c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 3 => 14
  | 4 => 28
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfdcb6967f070ae40e42404f3ac5455c5a8c20766a223422573e9ab9c5fb21f0d5ad6163941eeedcc37bdda2c36173e29347a6bb4098443a3
  | 4, 0 => 0xf0e51c67c1054544a3d5e3928f640bff86e9c2f8804afdb7759c4d0961a6d3025cc19ddf5c88b7a65775bf625211672e42635bf33fce8e943dd9da9f38fdd1cb38324853349535222cfd12a92a6447752a642182293c28d925a2dfd61a35b39f143ef9bb12a227461028937609f8b1ca
  | 5, 0 => 0xee504f08cf0cd7f99f2d00d686e9c2f8359d7af4165a03e51198c2390b24ce3b0763e46b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1000000840000061000002040000000000020040134802004c2008020480200800188001480200081208003880200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x60533334300210
  | 4, 0 => 0x77bc8ab79b7a788a799797978877
  | 5, 0 => 0x888888888
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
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

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 0, 8)] (by decide +kernel) (by decide +kernel) low_52

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 10, 11), (0xcccc0000cccc, 9, 11)] (by decide +kernel) (by decide +kernel) low_44

namespace S_55
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (20, 4), (36, 4), (21, 5), (37, 5), (22, 6), (38, 6), (39, 7), (17, 19), (18, 19), (20, 52), (21, 23), (21, 53), (22, 23), (36, 32), (48, 32), (37, 33), (49, 33), (38, 34), (50, 34), (39, 35), (36, 52), (37, 53), (39, 55), (48, 52), (49, 51), (49, 53), (50, 51), (54, 52), (54, 55)]
def r1sG : List Nat := [16, 17, 18, 20, 36, 21, 37, 22, 38, 39, 17, 18, 20, 21, 21, 22, 36, 48, 37, 49, 38, 50, 39, 36, 37, 39, 48, 49, 49, 50, 54, 54]
def r2sG : List Nat := [0, 1, 2, 4, 4, 5, 5, 6, 6, 7, 19, 19, 52, 23, 53, 23, 32, 32, 33, 33, 34, 34, 35, 52, 53, 55, 52, 51, 53, 51, 52, 55]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 63
  | 5 => 200
  | 6 => 124
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb41c38df650cab16
  | 4, 0 => 0xf6152fe6f586e91ff4f7850ef0dcf760e1109710dae2a003d283f737d2378e72d1bc169ecd47be14c2eaad0bbe49326dbbd85510bba39b98bb1554d1b2f633ada3b874119f4864cc9ebdc8da97dee700952bd43893d8a35d91e96d4690bbb0d19013d1e28731bed4854c038485000e9983c131e38332eb1c817f48537a7d0d3878a51efb72f6fa0a715e61cc6f9e9b026bf06d5f66df50c75f1b6f4e5e1e29845a07039159b596594ff408224fa79f5d465ffaf240d92182405abdf63e338aad388565bc37a6df3a306644982e98829c28d50ce12639d9d0212884fc1e463aae1148b4480d83e2cd097593bf065120f8050b080f04a1cfbf00a2fc07
  | 5, 0 => 0x2928de3a2781370e27670369274a1f2e2736bfd82639d9d026240c7f2506b806242293fe22f0795f22b2576921c92a14206e8fd21ec068cf1e1a06061c4234411b7552ee1a5b5eb71a59ce3019ba111c17730fe21530a8e2152e2ee2132872a9119c1199114f0cab111a234f10f1d9f40fc03eeb0f8d662d0f3266b10f31ae2c0eae125d0e5993040ce8b3150cb06fa70c8ccfdc0bee6b3e0bd437990b9f8e450b324acd0b2d7143093d03770928218b08f96f7a089ae14206cd66b5065120f806286fec05af0c7f059b02b5055cc8b9054295140541c65a05058d1504d7f95f04a1cfbf045ab7b00440840b03d1fa55033abe2902601d5300d659900087c73d
  | 5, 1 => 0x7836725777c88388773eccab73e47f3672cbc564721d90026ff792896dd982e26c375ab36b7d880a69c9c4ab65a65be8656ba3cc641ab4a7610dd93e610b47ef601e2a465f088e455cb136db59af0d1358afd57c5878d24c581965fb570844d05686861f54e621bd543da9d6540c4f1f518c533e4ff408224fd462594f65c15b4c040eaf4bb37add4b0dc14949a574a34875fe4148053af746fe642a44e74d104255c344418c2a683fca959e3eead7343e338aad3d3f326e3d24fec93a4a0b41395e124437c949e5376749843534f0d03454f0fe339b1e5532a59fc5318ab59c2fc3c6682dec821c2c1b4d0e2c1a4ba52bcc0d812b66a2db2b4d48dd2aee4bc9
  | 5, 2 => 0xeb1c27cee9a86d07e96f3fdce5abbdd7e277647bdba725ffd90f703fd686301cd63537c8d61b0423d4aa6627d283f737d0476098ccd5d246ca303b71c98e533fc9741f9ac61d57c1c5754be2c0912a16c072691cbd876660bcd9fa56bbcca158bbc0772cba5938fab9270a83b5358edab1c60352abc6e8eba9fff9b7a9c6aeeda8bd59c8a3c4bc4aa3b87411a2fe7ee7a1fe8944a05d01379edd8a3e9ed22356956985129471df0e93d8a35d92ee76d492502e00924dd1bc91c255c690e982198f0c22848bb810a08a6af8018a4af6148731bed486476a9d83c38e27825ce2408144a0ce7fe7a4ac7df8d9917df7d8287d6991617d3e057f7ce5968a7849e91f
  | 5, 3 => 0xfdffc176fd57b597f9c6a3c5f5455a7cf5389473f3dedaa6f3989ed1ec39c193
  | 6, 0 => 0x57227ddb5720219753a251f44f577b814f3d47dc4e181c254d77770d4cc02a864c040eaf479e5ac54616f0a94484625043c190a942e190d7422b729440c6c339401755753e5066413d22f5d73d08c2323c7becc63c61b9213c610a453c111c863c031f573afeb71c39f23b4437b848e4379e153f36efdfdd36a95e2932abd2bd2dd1c49a2d0dfcc72aa13bac2a78abc32a28e49a28ca317226f831bc25dd97ca235f847f219efe121bda94ab1b58d5fa183709d615f3423f14ddc0d114a6b2341438113613d1ffbe12c3ee3b111a234f1085cab80ffabc5e0fe011240cfae7160bee6b3e0728131f0544f15804e9a55003de457102faf5b5021182490087c73d
  | 6, 1 => 0xff793b59fac6616cedb8bde4e114841cd283f737c9741f9abe98f3a0bde63789bc67f6b4bb2ae187b86aeeacb5d6542fb4d44326aeaa3abaa96ded2ca542467ea2fe7ee7a0dd3c669e3895129b9df883963f7cf29519b07392502e0091a8222190e982198fd40b788f1cbef18f028b4c8cef5f288c8478018ad5df288988fbb5856379f18544b8f781ac4a3180acfaac809ef1338092c7077df95a5e7df8d9917b7b47137ac3fa8c737c8a956ff792896ed249926e98fec86e1b257b6d141bb36ce40a3a6c543647685077d1683bacec63a4733160db80445f214d135eeb8f225e80a7fb5a3bd4ed58aaf338573a553c
  | 7, 0 => 0xe1109710d9b010acd1cd36f1bf98b14782092a6e67d0cec255bbd1f4236d2b7b2352f7d61249c6e811927a610f1467160893e0840322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000000000cc000000cc0000aa00ff00aa00ff0000ff000000ff0f00f000ff0000f0000f000000ffcc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0x33000000330000cc00ff00cc00ccff00ff00000000f0000f00f0000f0f000f00ff00ffff000000ff0000ab00ab00ab00abcc00ff00cc00ff
  | 0, 2 => 0xaa00ff00aa00aacc00c000cc0000cc00cc00cc00c0ff00f000ff0000f0000000000000cc00cc00cc0000f000f000f000f00000ff00ff0000
  | 0, 3 => 0xcc00cf00cc00ffaa00bb00aa00bbcc000000cc00cccc00fc00cc00ccbb00aa00bb00aaaa00fa00aa00aa33003300330033aa00af00aa00af
  | 0, 4 => 0xf000ff000000ff0000f00000000000000f000000ff0f000f00f000f0ff000f00ff00ff0f000000ff0000f000f0000f000fcc000c00cc00cc
  | 0, 5 => 0xf00ff00ff00ffab00ab00bb00bb33003000330000fc000000cc0000fc00f000000000cc00cc00cc00ffaa00af00aa00ff33003000330030
  | 0, 6 => 0xff00f000ff00f0fc00fc00000000f000f000c000c00f000f000f000f00000000f000f0ff00fc00000000ff00f000000000f0000000f00000
  | 0, 7 => 0xff000000000000ff00fff000ff00000000ff00ff0000000ff000f000f00000cc00fc00cc00fcff00ff00cc00cccf00cf00cf00cf
  | 0, 8 => 0xf00ff00ff0f000f00000000f000ff00f000ff0000f0000000f0ff00ff00ff0000cf00cf00ff00ff0f00ff000f00ffff00ff000f000f
  | 0, 9 => 0xf000f000ff00fff000f000f300f3ff00ff000000ffff00ff000f0000ff00f000f000f0aa00aa00bb00bbff000000000000cc00c000cc00c0
  | 0, 10 => 0xf000f000f0000000000000000ffff00ff00ff00ccff00ff00fc00fcff000000ff00fffc000000fc0000ff00cc00000000ff00ff00f000f0
  | 0, 11 => 0xff00cc00ff00cc03000300ff00ff0000ff00ff00ffff000000cc0000fc00fc00cc00ccf000f000ff00f0ff000000f00000fc00cc00fc00cc
  | 0, 12 => 0x3300000033000000000f000f03000300030003fc00fc00fc00fcaa00aa00aa00ffff00fc00ff00cc00000000fc00fcfc00cc00cc00cc
  | 0, 13 => 0xf000c000f000c0ff00ff00f000000f0000000f00000000ff00000000cc00cc00ff00ffff00ff00ff00f0f000c00000000003000300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80066080803
  | 4, 0, 0 => 0x1400c8b40e14c844141c09840e04b844284cb004141ca804284c08040e480044220401040e0078440e3800441a300804141800b4141c08940e2000440e182844
  | 4, 0, 1 => 0x141d0004142000b40e2028444604022414840804148000b40e580044141cf804141c09e4284c3004141ce804020058440e700044141cd8f4140428b40e04d044
  | 4, 0, 2 => 0x141c0974141c9004141d5004141c0a94141c0284144800b4141c00f4284c01944e040264141c7004141c4004140078b4260402540c005844141c305414040244
  | 4, 0, 3 => 0x10005844141c4054280402f4141c0ae4141c0804145800b4140400b4141ce004141c02d428b00804141c09a40214584414ac080400645844141c2994
  | 5, 0, 0 => 0x1a45d0008a34a3002015c8a02005a8a0e180345221c30008a283b802015b8a6c04028d6a040045001c4000882808068cd488100119a8a0e040225642888100a503930201588a6004028d140400b5
  | 5, 0, 1 => 0x862838032a1c08008f9454202005a8a0e0404151a00cb408b0050100d160110200228a0e0403f51a2889b1ea8c501002d45350201f2bd22040045782888100a3453b006545110e007a80141800b4
  | 5, 0, 2 => 0x141e10100a35d810011450700645aa3141c08051a2839600a505130201588a2320028d141e4005141c0804ca28881011d588a2204028a0065a3e50e4c08008a28080171946810ad0228d8a040445
  | 5, 0, 3 => 0x152438600a3454800d146919000228d153808059a1c08008a00a130201260a0201a2cb141c08051a2888194a34511027940806811f2c392449005861c08008a29d8100f945070202328710040045
  | 5, 0, 4 => 0x14b038100a348880a11688a0e04028a600400b51a2830016a2a78600f9468710002294140400b5a02808016adc5070c01454f0e0402870200584514464007ca35bb0006545270e0402b762c00805
  | 5, 0, 5 => 0x1a2888800b505070201453b0e0402d3220403f5282839600a345110c15468800d022b114443005154838100add80100f948870214228a0200584500280191682838032d148870064228702002445
  | 5, 0, 6 => 0x8644080bab0ee110201468a2201428ab60400b51a2ad0100b00501011945110f20028ab21c0805156038100a345111c0146942604028d140405759244080aca0008016112a8a0e040280141c0854
  | 5, 0, 7 => 0xbe1c08008a34511025d698a0e040294141c3005921c08008b405070c01468a020232b70ec008051a2801916a2a78032f945110202f2c3141c9005292438100a345115401450702017a8a921c0195
  | 5, 0, 8 => 0xe040044ca29e91020172070200228d14440e350028388009885070201451302005a8a02005be5141c30008a345110a65468a9e04028d020058451a283810ab3c08008f9451102030a8ac01c0805
  | 5, 0, 9 => 0x4e1c08008a345060119400a0e480243141c08057229d8100a2889d00f9450702012a8a0e200805141c080acb0c501002d400a0e007a4392443005141c98100a003860011068a0215a28a0e0403e5
  | 5, 0, 10 => 0x1a4440008a283930c0146910c14228a0e040665141c080caa50381001145070202228a0e042845a01c08008a34511101545070064228d141c40051a2a78600a505070065680a0e00cacd141c0805
  | 5, 0, 11 => 0x282ad8100a3454f0065400a0e58025b0e040045141c30016a345003319450600d1f28a0e0406851a2800f68a348801e11468600d02280140400b4141c080cea003810a1100070064220d14200345
  | 5, 0, 12 => 0x141c98032a348853211750a0e04028a02005a251a4409708a283e902014507100022df140400b5
  | 6, 0, 0 => 0x34511021546910201a0461b148810011803114440805a83451102018691020026c61a288bb0201800ac81c0805010050100d1468aa444080614443930201869414440806144438100f9868a23ac08061a2888032d1800d140400b5
  | 6, 0, 1 => 0x1a2a78100f9868ab64408061adc5110065a18d144490066ec4511020186df141c08061a2808069b5868a924401961a2a487020185110e0400b61a2ac910201868ab0440806144408068f9a18a221c080600005070c012a8d14440806
  | 6, 0, 2 => 0x5050702014050141c08051b7c50100d186df220400461adc50100d186b7220400461a288b00c0186d314440806152488100f9868ac81c0806803450100d1868a920403461b248810011a80d1444300614440807ccd86b722c00806
  | 6, 0, 3 => 0x1a288930201800d22180045159088100f9868ac80403461b908810011a18a92440806002838100114000141c019400345111001468a700403461a28886001185110e04034600283b00201400d141c3005723450702019b8a220403e6
  | 6, 0, 4 => 0xa0345110065a68d144408061a5050702019b8a221c080686e45110201a80d141c080615248870201800ab61c08051a288880201b70d14440806010e4910201400a6c44080500003810011068a220405660034511003d400d14180345
  | 6, 0, 5 => 0x1a29b110201800d0e0400451591b110201868a221803e61a288810199868a220406561a288810111a80d140403461a288810a11a80d220400461a288803211800d153c08051a283810011800d141c01951a28881002d800d14040465
  | 6, 0, 6 => 0x1a2888100cd800a0e0400b51a2888101b5800a0201a3e5010c5070201400d0201a0451a288ef0201a18d144430061a2ad870201868a2204067600283930201400d22042845002838100f9468a0201a046003450032d1400d2200c845
  | 6, 0, 7 => 0x1a443810011805f141c08051a2888700658691100400460000501002d000d22200045d4345110201a98a220403e680345110201868a220405d61a288880011868a221c3006
  | 7, 0, 0 => 0x5070201000d144430051a2b211020186df144408061a288870201a18d144408061a2888100f9800d1404034500348810011468a2204004600345110065400d141c08051a288b00201a80d14440806
  | 8, 0, 0 => 0xd14440805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc3d50350e02088841bdd677203d503503fffffffc0000000e2708b841b4c6662
  | 0, 1 => 0x1c0a742be3f58bd4ffff0350c000f0a83c2afcaffc2afcaf1f4e6663e3f58bd4
  | 0, 2 => 0x1bdd6772e2708b84e2708b84ffffffffc0000000e2708b84c3d5f3f803d5ffff
  | 0, 3 => 0xe2708b841bcd6672e0208884e3f58bd41f4e766b1bdd67721d8f747b1b4c6662
  | 0, 4 => 0xc3d5035003d50350000000003c2af0a8fc2afcaf3c2afcafc3d50f57e0208884
  | 0, 5 => 0x3fffffff1f4e766b1d8f747be0208884e3f50350e2708b841b4c66621d8f747b
  | 0, 6 => 0xffffffffe3f50350c3d583d03c2a0c070000f0a8ffff0350ffff0350c000f0a8
  | 0, 7 => 0xfcaf0000fcafc3d50350ffff0350c3d5f3f8e3f58bd4ffff8bd4fe7a8f87
  | 0, 8 => 0xfcaf3c2a0000c3d5f3f803d50350fffffffffe7affaf3fff0f57ffff0f57
  | 0, 9 => 0xc3d5ffffc3d5f7fbffff0350ffff0f57fffff3f81b4c766bfc2a0000e2708b84
  | 0, 10 => 0x3c2a0c0700000000fffffffffffffbfcfc2afcafe020f8acfe7a0300fffff3f8
  | 0, 11 => 0xfe7affaf1c0afcaf03d5fffffc2a8884e3f58bd4c3d5fffffc2af0a8e270fbac
  | 0, 12 => 0x185005000000c071c0a0403e3f5fbfc1b4c6662ffffffff0000f8ace2708b84
  | 0, 13 => 0xc250f3a8fffff3f83c2a0c0703d50350e270ffafffffffffc25003001c0a742b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd7805000aa00ac00bb7fefff007f03ff2800ac00d7ff53ffaa70af84bb4cee62
  | 0, 1 => 0x55805000aa7faf84ffff5000d7fff007287fafffff80fc00bb4fee63aa7fafff
  | 0, 2 => 0xbb7fee62aa00ac00aa70af80ff80fc00d7805000aa70ac00d780f3f8007fac00
  | 0, 3 => 0xaa7fafffbb4fee7baa00af84aa70af84ffccfe62bb4cee62558f507bbb7fee67
  | 0, 4 => 0xd7ff53ff00000000007f03ff287fa3f8ffffffff2800ac00d7805c07aa70af84
  | 0, 5 => 0x287fafffbb4fee7b55805000ff80fc00ff805000aa70afffbb7fefff55805078
  | 0, 6 => 0xff80fff8fff05000d780f380287f0c070000a3f8fff05000ff805000d780f000
  | 0, 7 => 0xac000000afffd7ff5000ffff5007d780f000aa70affcffffff84aa7faf87
  | 0, 8 => 0x7fafff287f0000d7fff3ff000003f8fffffc00aa7fafff287f0fffffff5c07
  | 0, 9 => 0xd780ffffd780f3fbffff53ffffff5c00ff80f3f8bb4cee7bff805000aa00af80
  | 0, 10 => 0x287f0c00000003ffffffff84fffffffcff80ffffff80fc00fff05000fffff3f8
  | 0, 11 => 0xfff0ff84000fafff007fafffff80fc00fff0ff84d780fff8ff80f000fff0ff84
  | 0, 12 => 0xf007b00000c07000f0003fff0fffcbb4ceffffff0ff840000affcfff0ff84
  | 0, 13 => 0xd780f380fffff00028000c00007f0000aa70affffffffff8d7805000000f007b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 112 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 112 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 112 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 112 then wireAt i else 0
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
  | 4 => 105
  | 5 => 310
  | 6 => 165
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x94b22a7794741235924dd1bc9152e5d490d8ba5b8e64c39b7cb8799a70f001836f40b04a6f0faa286b98feb065f6e540621ee01960dfdeae5e80a7fb5ccfc0c25b206f895a401a2558591c495746208c568259e6566d42b5540e206751bd925f511d3a65510d02124ff4484a4f65c15b4cc02a864baf779b4b175b9c47ebe408465e934f40ceba8f3feddfa63d747c6a3d22d7c23ba3426d3b9daa9e3952013734cf1bfc3144b44a31101c42295f3fc02902970127584d1a26c93bb82440dbc522b5302520aedb3b1f8436d51ef9a44e1e52c76d1e1d74b41c0bf56f19df83b3151dbb4714ddc0d11428904c115bf8220f1a77ec0e57549c0944f96f05563510
  | 4, 1 => 0xfe7783e8fcecb247f8fde61ff53f9518f1ef1dc0f1d09f5ff0255561ec7fbb13ea574327e8cc7186e7a1cd20e3a87e05e3627de7df9c4decddb05e9ed05e7126d036deface8d4b50cdc069fdcda74ab1ccd5d246cc5c6b85c960f2cdc91f8886c8ee8264c54eb1fbbf33ca24bf1aaad8be2d99b3bc334c2bba92e8adb78cdd69abef2ed5a8d26b38a822ec03a672a7eca5480386a2e7c0d59c6f72c899964c2a98442b01
  | 5, 0 => 0x257f97fa23f81bb3236d2b7b2352f7d622efc92a22b530252108501e1ff2bf641f126a001edae3a61e87e6341df1857a1d8bd8c51c2cbdcb1c26e2b01c1870671b9236cc1b80cc401b54a9c11a87a57119c58e3219491b45192493dd1914d8f4180b67d51762f29e17289b551635af2f16338da815ef8a401438113613e2d4e91358686112db61c41235f4e211927a611081c776104b87b01003df1c0fe9ab770fe127090f6436200f1467160dad0c3a0d9d5f720d1a66310cfae7160cf42c670cbe33e30b7c1cf10b30e32a0a02d106090a501708ecdb64083be1d2078a2e5705313ab70528da84049f2a590246cc45015ba87a010fa45e00880765006ffa79
  | 5, 1 => 0x53371376532a677852faeb7452c6ce0f51450136509df825506b58e14ed421e14eb0d8654dea4dde4db8e1544d851dbd4d77770d4bda54434b9ebc7549841e5747e4552247dea11046a2ce854631c109458bc423451f143f41e6a4ef40c810d7409c0e09401755753fcd24ef3f9cbc1b3d22d7c23d13a46c3c2e7f833c144bde3bc3f1703b75f7bb3afd143e39e30e1a371b27c736570839358a5bf13413002533f4f41f33e1fa033227287d309329af30858230306b4e8b2eed11922e938b2d2dae5fc92cdd206f2c642c3a2c49f8952a55eff02a53ce69290cc8a42902970128d70ab3286c238c280e3ec227f40b1d2755b6fa26c966b726bf438525b22e89
  | 5, 2 => 0x8a3b357b8a2101d6844ed6ec83fa410e82ffe98e81f9508680ca9e157f7ca15c7dcfc1557c5f2d447b26855a7b0cbde978aa7a8c78a6f33a7895b64b7799c7a175e2711675d176d170c17eb06f36ea096f2dc20f6da08c216ce9fa786c6dc0076c63ab1d6b5c609b6b26a7c86ac8b7f76a6cd51f69af80946987f927695c9b03683bacec67ba10b06798c31966d6c95d6675f4e26629c80b656541f76511c49064f790eb64608f08637986e062ec7f2c6214213a61946b6c5ffa95045fb3a89e5eeb8f225cfc33c45ce16f0b5c9637f65c3ba9915ad4fdaa5a8a3fc758aaf338573d209d5720219757066707566ff392564c945e563f6954562535af55d3ef2f
  | 5, 3 => 0xc1bf0222beba4cb6bc8fda73bb58d893b8d9d133b8165798b75f0b11b6a2ef3ab5b22b0ab56a2eecb4ff47c5b3d4a35fb35267beb227c358b1520aeeb0d77ed7b0d3dcc5af299302aeaa7ae2aeaa3abaae418fb7adb8f506ad9ec161ad807162aab63600aa0d13c0a9ee363ea95fb5b0a92f92bba8ef46cca87acde0a71953bea6d0cadaa6845635a5e2e6eba523ead3a3f616d7a396cfa6a33eca50a282ae79a2473ceca191ea49a030d4dea01bc7da9fbb5b399c6f72c89c08d6ad9ac292c1996030a19695f53f95a9f37d94cf060b94c3d8c0935f9b2b92de32e292b8b8e392799a8c91bdccfb91a82221904ac91c8e3342a88df1d8618dc0d23f8a487873
  | 5, 4 => 0xfe8b0a3bfcef0e8bfbc0e648fa7db03ef9bb9f7cf9a16bd7f75bdc30ee318f9bee28edc5eda75cbcec7c0dbeea249be1e92d5f45e9132ba0e8cecdcae897ba1ce859b8efe6800c21e59b5ebbe5812b16e1d09ff3e1109710df906a70def79c38dc898490dae90b5eda967314d9f00b22d9b010acd93c2b57d6e662a7d537fc7cd477795bd43a117ad3eb4062d2da8d77d284375fd235f3f8d1123ca7d0998732d07a3cf3ce17494acda74ab1cb28f23fca9b2298c9b97025c98a6fadc91f8886c772a87fc6a8a086c6763253c4b1dcfdc349d3c3c1d935c7
  | 6, 0 => 0x444ef13742a211303f1fc9883d7cca673c6c177c3b69c0483aa3c6ac378f36da35e256d3340939e43284bb8c31d366d831bc4a533135faf8302eb0762e81d06f2c7e25532b4844bd2b2435282afc17e62a3791d2299088c12932dee32914454a284bd6bb2666bb4724cce4df2485f87921ce839f21b3bee62182bb76216887d11fa74d851e3616ad1df0d5f91c43f5f21c0f70781b3fc826180b7bd417fcb7531617511115704800153da8bc145f961313c0a56113a671bc12bc9db9128b312f1249c6e810aca41e10710c500d29f7110cb0f0eb0b0410e40a5e13fe05d03a1d059a60b2049f74ca046f0bf603f2196301e5f4470100cf5e0096414b005678fc
  | 6, 1 => 0x92799a8c92645f0e912ada058ffb421a8f8b5b538e0c0c068df1d8618c5f2bff8c44f85a89842cd887e8588e84197fe5802b286e7dc654b37dac210e7ce8a7737c315aec7a847ae579ebcb4579d197a079b347a1783eeb3e7824b7997806679a75a9ceb26fbbb0286edab9be6ec086196e01e2966dc196a76d263ee76d23998e6beba3996ba31ab56b70d9b56b56a61069f63aae696d904e68c866b2688ac3ec68111a2b66643a24663d2296659306e0650324b964ee17b564608f0863e626d961878b4d602887c15a81f55959a155e65996289b57adc6a057181550567cb6dc55bbd1f4551d18f754cfd6d54bf4a5ff4baf779b4a0297944973cb5a4458d44e
  | 6, 2 => 0xf365db08f280afa4ed58a70ced3e7367eca80af9ebabc705eb919360e25e28a0df26270bdde728cfdc354279dbfaeb30d887ca38d70844bdcd0e31adb2fb3da0b14e5d99ad92100dac3a71beab525bfcaafc12a1a94f329aa82ef62ba6bd2373a6a2efcea5e2e6eba5797ee4a3e41fb8a3c9ec13a2103d09a16ad2bb9c0908a29bb8b282990c6155970843d3954c8cce92db76c5
  | 7, 0 => 0xfc6186b5fab4a6aef150752ea5e2e6eba3f876e6963660d16fce627c6e2182753ed527902932dee32659db281081c7760ed4e76f003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4889803180d04c4028c04926210060341240c430108988051808444c018c05880881460340244c43016a88262180d0049310c050209188602953100a3010001c40100000c40288062a0700c6024c400853012a92262180b1002028c052a6200460200130802004aa02621808004d2008000024810400163100a301001000310031080028c049209188602943044c3016489805180d00c9130c06026210860241048c4301
  | 1 => 0x19226100800c40088040000100200000180a201000220510080091310804008089840200314c42010020846900800c42008040009188402002344c201000000000080085210804000001020000000061004a20262180b1090008c052a6210060295048c43018082462180a04c4028c052209188602953044c3010a8246218080812310c04826201460249310023014892062180800850208028a4689860280048c4301
  | 2 => 0x10a05100800c11308040048188402001040e201000980510080041018804002081440200214022010009846100800080088000000014200001440e201001026210080091038804006800c402000440e20100202621008008d23080400680824020013006201000242610080049310804000000000000214802010020046900800000284040020988402000080a20100000010800000e018804006201c4020031084201
  | 3 => 0x6288080000234404000018220200000801010000007080800002104040000102202000008c101000002608080000310404000008220200000021010000003080800002144040040900400000080620100120011008008001880400400144020013080201001020310080081028804000880c402002044c201000102410000049038804008610a4020012406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x324cc1722583951c5099222288061e3868c16284880e182840608080
  | 4, 1 => 0x4c283a546911a0366c3a22684420367cf073a70c1836583921c4839a
  | 4, 2 => 0xcb43ac266c987329c392564891b549c9873020d124c9c42950453a0
  | 4, 3 => 0x2e0c8d7ac368cdae
  | 5, 0 => 0x62ea2c4664a1b084d60c07ef9e9366f1dba6ae5c376cd5a3364298b0
  | 5, 1 => 0x672e13c7b2a53b664a4930ec5eb0864e4356cd63bd6249eb27cee345
  | 5, 2 => 0x94d6951a0c5ebb94ee79386c1ebd6cd61b064fa7359a4a6126ae8933
  | 5, 3 => 0xb1009bda729c129e48937255eb55a94dd5398c22bd7aea2bd6afa612
  | 5, 4 => 0x9ecf0b77b4e9e0befa2c99f4ebcc6379b12bb06e497ac25dba96ac93
  | 5, 5 => 0xcf99add930d8b66d961c97acdac5c8f59b684c5fbdc6da5bca8daf62
  | 5, 6 => 0x6c499b624f5f3b6af988766d5eb5d0ea5387cedabd933633e8d199e5
  | 5, 7 => 0xd33c3a22449f3b7d3493a24e9dbd6badeb593ab4e8750c3dd62e183e
  | 5, 8 => 0x7a1e7cfa2c34cf8adaa387b3dec07ad49337a49ed49a48936a34f5ea
  | 5, 9 => 0x1f5d84d76447919ec97cf7569bb5066dd910392
  | 6, 0 => 0xef279729357bf6ebb99f2df1a3468dd24f366cf7f293c64c9e1bf733
  | 6, 1 => 0xf1e1ec9e3ca4f2e5e39c9f527c787b27c75ebbb872e3d7a33f3e37c6
  | 6, 2 => 0xe1e37c6f1ce349e1c19f39325ef37be98fbe1cb933efc19f2e5ca4f2
  | 6, 3 => 0x92c64c67bbe36f8dd77f493be346e1c37c6e7be37393de1b093ee4b1
  | 6, 4 => 0xdf19872931a4f267ee4f063de4f2e5561b067ce1b0dfcb971f6cd9f2
  | 6, 5 => 0x49f1be372
  | 7, 0 => 0x19b392cd9b366cd9c992cd9b3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 63 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 63 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 200 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 124 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 124 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (10, 2), (18, 2), (12, 4), (20, 4), (36, 4), (14, 6), (22, 6), (38, 6), (12, 44), (14, 46), (20, 52), (28, 60), (36, 32), (40, 32), (48, 32), (38, 34), (42, 34), (50, 34), (36, 44), (36, 52), (38, 46), (40, 44), (42, 46), (62, 46), (48, 52), (54, 52), (56, 60), (62, 60)]
def r1sG : List Nat := [8, 16, 10, 18, 12, 20, 36, 14, 22, 38, 12, 14, 20, 28, 36, 40, 48, 38, 42, 50, 36, 36, 38, 40, 42, 62, 48, 54, 56, 62]
def r2sG : List Nat := [0, 0, 2, 2, 4, 4, 4, 6, 6, 6, 44, 46, 52, 60, 32, 32, 32, 34, 34, 34, 44, 52, 46, 44, 46, 46, 52, 52, 60, 60]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 2 => 2
  | 3 => 18
  | 4 => 78
  | 5 => 168
  | 6 => 98
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdc7734fb2bccec3f
  | 3, 0 => 0xe74ad4ccdc7734fbc8ffb9bec8ce8708c32a95ffc21a11549d70dd3a9aee2a7190773bf97b59f77473d4debb6e5d2564614824a44935111947fa6e1d247ff84c21c3021711f26d60
  | 4, 0 => 0xbace61e7b7549b09b5c5a889ae0a21eeace80c34a212ee489e67c81a9d3faa849c7143039ace6b949aa0444e9774a3a6862d97458592677780a47cfd7cad74197c8e841b7b59f7747909c9df76d49d367600b86e75484d5974015efb73d4debb71e1695867e27c3767b1498160fcd3cd605d637e602c30c85fd0a52a5e8f3e9e5855e5825780d82a54347844530f2f114b4a8d0a4a9c800847291fcc3c539fb33a3326aa39d0ecea38d1753234dec97534deab7a3419d76c2f59fe722dc03d9d27cb8d832614f8d524fd9fc4228bb21421c8eda2202f8bb61f6f38491d9b1a901b4dcb0b17ea83cb12b7a1340d4dca0f0d3fe7dd04de7b7603af869c02069cb6
  | 4, 1 => 0xffaeae50febabfb1fbffd256fb07776bf938b066f161fe5bf15da8fcf13c254cf1143802ed3c3bbee9d8f47edead96cbcdee4309cbe43b5f
  | 5, 0 => 0x4acc6b5e49e74f95496ab9e6489c8e6a47291fcc4577f02e43262236422112c03e7833be3c226cfd3b845ada3a66f0713864d23737d311cd37a1df173657661f341aa4e433b1a48f338071d932be0a45300cd25c2fd431f42f3c72bb2e6591fa2e345f442c23c3b82be5edb42b2aa0ac2883c87f287e4061262eed19240040042382189e223c2a7a218ad9fc200c66d81f738da81de70ec31d9b1a901b1de9e71a1080ba15a8f2e014a6ca57142b0fd212b7a1341210bf4411a8d4f90f9dda5a0d8767bb0c5459c90c2b52250bcadfb509f26c9d0978118606a3d7450651ea1405818850050063d804de7b7602e40694020801bc01d56a0001601b1200353d8f
  | 5, 1 => 0xa80de85aa2924915a212ee48a1e66e089f08377f9ee723fd9e9170c99ca079ee9ac5b6bf99ea39e498248fd7978846ca944c8af8923eb2dc8e6a40558e3dc0158dc23ded8d3b56d88d27c8cf8c1114268c05ab148856710588253e4f8704a35e8592677783706a15805f8fd97a60f7047a48f00477ae751e75dd7669753b836e74015efb724419e371e9b9846eea51f56ac8e4b768ef2a3666543827663afbab64cdbcf863a873c5630e7c2b614413c86089e3be6058b1085fd0a52a5cb50e345942b92f588b5cca587b126954232268524e008c514bd8035007a29d4f6c93534f1210d64e1df6254d7666bd4cece4674cbdfba84c5929ed4c27f7374b4a8d0a
  | 5, 2 => 0xff4025f7f7a53a05f5660cd3f5152ee7f383ccc7e7033ddae5eb55bfdc7d8013d915e923d6306e00d27d25bad1c647e8cf61b1a7ce5bb87ccdee4309cdd84168cca30016cb67a69bca82d250c938923dc8b1d39bc7eddfbdc65eed3dc5162699c37c78a7c01107eebf124e2fbe4eccabbe1d99f5bcb05b15bba0b5d7ba459516b9749f43b6da245db50925a8b2d798c9b2ac32fcb266fdecb24750a9b1392871
  | 6, 0 => 0x85d4c82280a3dd057f8396a97d543a757b62296b7a48f0047a398684795c1c57767de5ce753aaf19725c78906d4e52e86a90c1b567ae6a4966a0421165b36e64619201265d0ee82a59f77d015520dbb94822e58746f0aad3464ecf0e43ba822d41782dc640c930813f1144463deaf9f83b0dd745391785153789a0d336c831cd3430462c32f00ac33011d43a2e46ccdc2e345f442d8b32a72d20828e2aa9c56e2942567f29186e542687bf2523e0f2e0226651e7224219ad218ad9fc1f475cd01e20ac6f1ced9e7d1a6a0aca19df4e0419b565d91943b97d1599a88c12a1467011b6feb810a24e9f0de22c09099f936005ae739b02587f5e022c27f100ec874e
  | 6, 1 => 0xffd7d735fcf9a0acf18e07f4edf4d34fe9af2dd7df9bec01d9d1d6f1d94b184fd0aa4ca2cf61b1a7cdee4309cc39fa8bcb100c80ca0de3f7ba76c7ccba459516b27fb2bcadf05bd0ad39bea2a6ce19d99eb9aac29e8d53559dd49b8c9dd4925798efb5b9979de812962bac2b95b3f9e7944c8af89409aec98de234778b03fdee8a2be46488253e4f
  | 7, 0 => 0xfbffd256f9219bcda92b7524a4e5cfac9e7b792b89f5610b85d3f3cd5162753543894f771a38d8140cca49c002274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaa0aaaaaa0141414000000000022220000222200005050505000000000888800aa888800ab55555401555554022a28282aaaaaaaa8000005500000055
  | 0, 1 => 0xaa00aa00aa00aa001414141555555556aaaaaaa828282828000000055555555a0a0a0a0a0a0a0a11110000155555556aaaaaaaa2a28282c545050545450505
  | 0, 2 => 0xaaaa0000aaaaaaab1111111155555556aaa8282aaaaaaaac545454555555555aaaaaaaa0000000115141415111000020200000282828285555000055550000
  | 0, 3 => 0xa0a0a0a00000001111111115151515282828282828000005050505050505050000aaaa0000aaab15151514000000028282800282828004444444400000000
  | 0, 4 => 0x80808080aaaaaaaa40404040404040422a2a2a2a2a2a2a2d5550505555505050a0a0a0aa0a0a0a155555541555555422222222222222221111111110101010
  | 0, 5 => 0x88888a8a8888aaab5555555555555402aaaaa80000000004444445544444455a8a8a0a0aaaaaaab111111101010101282828282aaaaaaa9111111111111111
  | 0, 6 => 0x20202020000000015555414155540002828282802828282c444444445454545888888888888aaab1111111101010102aaaaaa8000000005555555550505050
  | 0, 7 => 0xa8a8a8a8888888880000000155554140000000028282828454545450505050580808080808080814141414145454544000000008888888d454545454545454
  | 0, 8 => 0xa0a00000a0b15151515111111102828282820202025454545400000000aaaaaaaaaaaa00014141414141415556aaaa828000000004040404044444444
  | 0, 9 => 0xa0a0000aaaa14141414545454540000000028282828000050555555555aaaaaaaaaaaaa0a101010100000000008888888800000000101010111111111
  | 0, 10 => 0xaaaaa0a0aaaaa0a155555555111111128282828202020205555555554545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x40480802
  | 3, 0, 0 => 0x41009930404c28e0064c1123041041820238c10b2264078130414718d0420c2030060840c3162801890420c3860a6082033
  | 3, 0, 1 => 0x115286001012
  | 4, 0, 0 => 0x203c2204260829f4203cf0e426085834203ce9641a0829c404402144203c21641e10a1b4203c21a4203c28e40410c8541a407884203cc0e4045c596416102804
  | 4, 0, 1 => 0x4402254203d30e41e1129b4203c21e4044108e4260841c41e8471b4203c2084041028c4203c08e404902214203d0a3444082054203c51c4203c591404542214
  | 4, 0, 2 => 0x44022c400407813203d58a4203c22a40e08205426094854203ca0e4000828e3262c1804203c20142640781426407924041028e4260828e4203d40e4203c2274
  | 4, 0, 3 => 0x203c2344203c23340410280426085884203d28e4203c21442614e004004c1083203d90e46208585420847004600820542a407944203c2264203c22f45cb45854
  | 4, 0, 4 => 0x45508e404103054203c22140414e0c40e403214203db8e40440a0e4001028036c4079441e5071b4203cd0e4203daa14203d08e420116004
  | 5, 0, 0 => 0x1e1109b18a88110088546901ea0e293203c237526407842cad880f423949901e2de293203d4985260882538a40784763140101e607213203dd215203c22172a0098b0a01098f4a70da901ee108e5
  | 5, 0, 1 => 0x203c5851ca4078b42f9480f1685ea901e5108e500407846e84c10b321540101e10b2101e2d38c5203c23b38a4078b303946901e2cc293203d485500407851c84c80f507d4110088462901e2cf0c5
  | 5, 0, 2 => 0x203d29c18a3c2211c6d498f4238da93203d31c5264078b6ea4078b1431480f530062901e2c2165264078b2ca407a13e31480f7e8472901e11d8e5264078b34ac080f0861480f08a06293203d51c5
  | 5, 0, 3 => 0x260858518a407c442714982482d0a931ea509b5003d08e3684d1021615480f1659ea901e2d30c586407a11ca009901e2109901f090ac1203d09c5264078b40a0880442394982208472b0203c2055
  | 5, 0, 4 => 0x1a407a538a3480f16a9480f1661eaae5a405a15203d08e3ea3480f427d49901e862a901e2dd8e5004c105388407842885438220110a93203c5885260882942a40784503949901ea07280044108e4
  | 5, 0, 5 => 0x407941c8c4110168549901e1132b004402215603c22136a4c1101695480f1615ea901e8470c5263c5a536a4c80f167949901f18fa93203d4a85203c2141ca4c80f283940101ea07217203c2215
  | 5, 0, 6 => 0x264078492a0880442014982202d62901e60e0c5203c22190a407844a7149901e94e2901e112a1500407844c8c080f08a1480f0884fa822e2d08c51a407a138a4c80f64714990427002901e110c75
  | 5, 0, 7 => 0x604c10b0aa5c80f165940101e10a2000008205326085840aa0880b42f54a901e8472cb203c22151e2d09b7aa407853831480f092862901e2d28c5203c22118a4078b76f549901e10a28026082054
  | 5, 0, 8 => 0x60407a11cac080f08c946901e14e2901e1250e526407ca1ca3480f1695412d20110a93203d08e51a4078442a4c80f08c94990088402901e2d0cc5264078b28b0c80f1659480f5260628d203cc1c5
  | 5, 0, 9 => 0x203c20518a088040c85411042706280203e50e426407a942a3d09c363140101e847213203d0ce52a4078442a4c80f16d140101e1192101e110cd500402210084c80f16cd498216140293203cd1c5
  | 5, 0, 10 => 0x203c2051ca34110427158101e1252d0203c22151a3d09c36a407a83831480f08867a93202d6005
  | 6, 0, 0 => 0x263c5a1363189a204405a16a64078b08858013203dd9c5864c80f42718b901e2d08c6264078b763189901e2d0b96264078ba28580101e2c24a5264078b42f58053203c2215a04c80f168598101e2c2216a44078b08858013203e8a15
  | 6, 0, 1 => 0x26407a542718000203c2184264078b086180101ee02215004c80f165949901e84e1f6004c80f081549901e2dd9c6004078b763161901e2d08c6004c110427149b6203c2216004c7a1386d4982202d08c6004078b42f54013203c2185
  | 6, 0, 2 => 0x4c784426d6193203cea1600407bf088540101e84e0c526d880f16859813203c585626407bf088580101e2c218526407a138318000203c2054203dc0b088589901e2c2056004c80f50715813203c598600d880f088549901e2d40c6
  | 6, 0, 3 => 0x264078b431d89901e1108c6604c1101685a1901e2c2216604c78b426d800d203d09c5004c80f08a1400004402214260880b088580001e1109b4263c584426d8997203c5a1626407bf168589901ea508c61a4c80f4271801304402215
  | 6, 0, 4 => 0x964c80f168589901e1108e6604c80f4271a913203d09c6260880b42018041203c5a15264078b4a7189901e2d2a16004c80f169949901e1109c6004078442315813203c5a86000080f08a109901e2c2286270480f16858013203d29c5
  | 6, 0, 5 => 0xc080f08854013203c29c5264078b0a31880f71105a16264078b43358013202d0805604c80f16c98013203d4a15000080f423909825a405a16264078b42398693203c5a16004078442394013203d08e50000982161529101e2d08c6
  | 6, 0, 6 => 0x80f092909901e2c24a6
  | 7, 0, 0 => 0x203c2214264078b08858013203d09c5264078b42318013203c5a85004c110168540131e2d09b5004c80f16154013203c5985274c80f168580101e2c2215604c80f1685a913203c5a16
  | 8, 0, 0 => 0x13203c5a15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 18
  | 3 => 25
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
  | 0, 0 => 0xfffffffea000000a8200422a724240a9e90d23f8dbdbffe36f6fc0724240
  | 0, 1 => 0xce12b25558dbdbfffff093c0003dbfa9c9ffc2a083dbfffff0d3ff8d810f
  | 0, 2 => 0xf824f6feb4e3fbffe36f6fffcfbfbfffff0903f8d8108a800f6c3e09312a
  | 0, 3 => 0x56360002b4e3fbca9c9cd8158d800f07db3b57fcf8200a800f6c2b4e0200
  | 0, 4 => 0xa908fefc0307470ff3e2e3ff8db12f5636f6c3fffffffad382e314b1f470
  | 0, 5 => 0xaf3a3e77ffffffffe360002b7e4bcca9e9fffeb4e020ca9c9fffd4b1f473
  | 0, 6 => 0xc10103e7b736aa9c9093eb4e0b8fad383e76b4e0b80ffff0903ffffff0
  | 0, 7 => 0xadf92f300003dba0000f6c3fcf820fa9082e02a727ff30000d0ceb7e7ffc
  | 0, 8 => 0x6120017fcf8b8c56360032b7e4240ffffcdaaa727ff5f9ed0902a420b8c
  | 0, 9 => 0x612325558db43f0000003c184bdbfffffffeaa42020052c70101481b433
  | 0, 10 => 0xf9edffebfffcbcca9c92f03ffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0f003ff03c0000000003ff03c00003f0fffff03c00003f0ffc00fc3ff
  | 0, 1 => 0xcf40b00000fc3fffffff03c00003ffffc0ffc000003fffffff03c00fc00f
  | 0, 2 => 0xf080cffc34e0bfff0bfcffc34fcbfffffff00000fc00000000fc3c203000
  | 0, 3 => 0x3f000034e0bfcffc0f00000fc00f0f7f3ffc34fc800ffc0f00034e0800
  | 0, 4 => 0xd002fffcb034700d3f2e3fc2ff00f003f0fc3ff03ff00d382e33cb1f470
  | 0, 5 => 0xd3f2fffffffc00ffc0f00034fcbffffc0fffc34e080cffc0ffffcb1f473
  | 0, 6 => 0xf2c0d003ff03c00ffc0f03c34e0b8f0d382ffc34e0b80ffc0f003ffffff0
  | 0, 7 => 0xfff8fe3000003f000000fc034fc80f0d002e03ff03ff3000001cfffe3ffc
  | 0, 8 => 0x3f003c34fcb8c003f0033ffe3c00fffff003ff03fffffc0f0003400b8c
  | 0, 9 => 0x3f0ffc00fc07f0000003c00fc3ffffffffc03400800f2c7d000001c073
  | 0, 10 => 0xffc0ffc3fffff8cffc0fe03ffffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 84 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 84 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 84 then wireAt i else 0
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
  | 2 => 1
  | 3 => 28
  | 4 => 130
  | 5 => 401
  | 6 => 198
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xe4972998
  | 3, 0 => 0xf8b64175f494d437f13c254ce56d5d0cd97d50ebd062c2c7cd4b9b03badd87a7ab6bc19ea1e66e089dbe75639d3faa849d3a44249700b4b99617a5c8950e1ce18ccbf85a88fe7dfb8379ec116806167b403bafe73e3d502b31b741b223a46e371aa18ab51467fb4a0aa7c4cf02474643
  | 4, 0 => 0x570ba30b54cda6535452a28d50d57cbc4f2291e94ed694df4b0124ab4a4e841749c6f38447df1c5145b8659d45267e1243bdaf134250866641ecb05e40c930813fd1f0153e6d62393ca137dc3c677e073c226cfd3c1d069d3ae8bbf039eed8bd3965ac7b39522636381bc0f736a7fadc35e3773232f00ac33240ea60320fb7aa2d18142f2baebad32b3fa1172b3acf6928fa13be285f1a87252454ae25013ffe205c27bb20292f9f1fdfe6981f738da81b4109831aa5c8a3187127c814e3c3531311bdad12e08af7128301fd11c39a0f10c256150d7b31c60c6a0c2d0bdd49700ae3a2a70a0a31aa08f7ae7e07777f0c06e8d8f402eeb1780247464301d56a00
  | 4, 1 => 0xdf85bbb4df6ace6fdd2cef2bdcd2135adc164adbdb92c990d90b81edd82758d7d1c647e8cc89d87ac93631ebc5924d62c5124406c48569cdbc203979bb0217f7b87a0e45b822759cb5e6aa0eb27fb2bcb1699613afb774cfaa46f115a90b4df1a88b05f9a6b0ea7ca3552b30a2fec060a02b34009d472d299ccfd7a99b0d118a98ae6a6b9617a5c89336edfe9013eb358e14108c8de234778bf27df7894490018839f6a187da7eba8771783b86ec0bd0826ef7d5823ac57781a5e5827e19583979f1164c795c1c577877763f78601364753aaf19723de6d46fb7c0896f4585406e74d7626d752bb16c2e5d7c656d76415ced02455a9435bc59c04a205711ad00
  | 4, 2 => 0xffd7d735e0fc077b
  | 5, 0 => 0x1bae1a111b333edc1b30dc581a8b381a19df4e041990f332197ba80d19640d9e183d88e917e788a417cee8ae175a38b8174419e7170f6f1a139a4e541387f62c12e08af7118a533c116f6e411120a94d10dd09bb10a24e9f10711be9103b50bc0fc1d3a30f6688ee0ee2ca770ed605940e910dd50e886b370deebbdd0d974b010d7c5dbc0d77983f0d3e52f10cca49c00c99170a0bdbad070bcaca830b3e7e780afc62510ae3a2a70abcc3700a80212e09c0c0b0099f936008cb9e8d075db143071d113a05ebe2b00552b3be051e62ce043745d903b4f0ff038ba2ac0361708402a2d29602a11585022d947301d7e3cf0191b5b2011dba0400ec874e006186c9
  | 5, 1 => 0x3850b20e381bc0f73789a0d336e6dd063636cf3c362b0eb234fa684134c9cf7d346ff88c33c177fb324edf1b321ed1bb320b92fc314fd3e1314e55a0313d2e73312e442a31148df730c27453303b7e35300ad86e2fb6f4782f8fd4a82f6dec792f2f60832e958dfe2e6f39b72e46ccdc2d39a1252cf6d3052cebe3572c2c7b692ab13b7c2a1beedf29e377cf293f29132851e8f42783d48b271cb91a26bd4133268fce3e26462aca25ffcd2a25d3fcaf25cece492591f0b0251dbbd524d84d8124cde5b124731304235c1db422d0659b22c002cc2151ba4e2087e35d1e61c26b1e46d5261e14767a1e08ca5b1d9af9611d5204fa1c96b7f21c08f5e21bc7e19b
  | 5, 2 => 0x55bfc2c654c96c8754a996f8545acd715456f3c75335e3fb5325d06d52df74fe5285f51252717789526bb7b4516275355160714a515f08b450c154b8504c588c4efb8ecc4ef481ae4e6db7084e68f18b4df175e54dc3d2e24b8200a44abed99b4ab950274a881d7149d457b34985741648b505ab48b25dcc48253a254785f248470ef8f446dd3bfc45b5e5794593acf54590e228452e275a43894f774362f51842aee12841b1e7964094914a408fcbcd3fd5295c3f9be2893f8d36083f854d773f37539c3e0a2ce23db45eaf3c48a2323beb53633bd8e5cb3b61a5b23ac509153ab299733a48c7f239efd40339eed8bd39ed3c5439e4045c3904163e38f85f3b
  | 5, 3 => 0x79682ad57912b3f8768dda2d76208e7c75a8616c74b2d1477498755473ca83c871d192e471a0602e717a8e5a7146fd1d705f45c56f3687ad6ebdfa886ebb83e76e79d9406d8646f96cdb000d6b511d506b2d7a706ab3fd576a9c8d4a6a30825f6a2e95ea698b734368e0e59168b992cf67d61a7567a4e7bf679c0388672fb01266d9ab89656a060563f5067f63682c4662c562406286200762158967616ec170611079bd5dcf81e05d9e4f2a5d77f7925d60f7a65d5dc53f5d38d0555cda48dd5cb0a5f55c575ca15c4fe5185c31d61f5b3c985d5b02fbf259f77d0159568a5459271bd3587861055835ef63578842a0575cd0be570ba30b5685e7f7562de537
  | 5, 4 => 0xa871d1e1a7b0a8e2a65b5f51a4d0c45da3d032b2a1f1117f9fc29be89ec0db2c9e7b792b9dd492579dc94fd69ca3a6d19b86bafe9b81f58199ddd4b598823993963f4a12962bac2b95edb3b795c9c4d6959af0449551c07293f63ff29362d0d592cd30ff9277c6469179bb9391234df990e7b56e8e2ba0248e273e0b8dcd65ea8d28af748a8a5b008a43656c8a20a1e389f5610b89c821e789abf8ac87ed768b87de0d0b87c1ca86876de1ea8702629886fbdd6185d3f3cd85233c4d851f25f684254906834412a882df35a082da7023826431da7fdec9f47e7d28127e3bf27b7dd14fc57d690e7a7d3421367c52fefe7b4eba947af90d547a536c4079929fb0
  | 5, 5 => 0xdb92c990dad6884fd9531e53d753c702d64319bed60b7d9ed5ab88bad56af951d48ce6dfd4024e84d33259c4d123acd9d1104fadd0f27a23d01a1cbcca0c6edcc96c02f4c91352f9c81b4e53c7ea1b9dc67feec2c4615a72c37fd175c1cbd53dc116cc2ebf511573bf4d4b8abec2a911be257a82bd7849bbbd67a1babcf55ef0bae035c9bac6af63bac2edcfba76c7ccba040d44b9a252deb9495aceb9244aadb86a2146b7498655b58ddccdb589cea0b529a815b4e5ead4b448b408b3281917b20a4dcbb1f3d56eb0e98353b0c47d96b0c478b4b04c54c4ae62948aade071ddad037a03ac2ae786ab7918deaa7ccc8fa92b7524a9244fdfa8f8c6bba8ecf423
  | 5, 6 => 0xffd7d735ff328e7bfd84584dfbffd256f6494573f334162ff296f91aedea8eabed00cc2aebd9df22eb7489a1e9bd5961e913a744e4dd74fde49b2816e2b3f43add06382e
  | 6, 0 => 0x3ea55e613d28e4263c2f2c4e3bb55b303af0c4b73a7cbc8339ed3c5439dc59d038eb2da8389af75a33f562682fe9731c2e343e152d2ffca62bcc83902b95e79a29fd525229e206dc29892a7d28d6cd9d27dd5e9b26448e612633abdd21764e6f20e937f1205b18571f7c0f2b1f6f4a481e308fb51dec13431c40c5291bd7c32c1b5608241a6ed0471964e34118beb31317f6f5f717ed39a717b655ee15ebf87215b7a782133c174a133a5a3912de553b12c6d92710711be90fcbd32f0f9f7bc20f0569e00d603d620c99170a0b5e997d0b573f070b281df309a458dd0838bf6e0812d2b407715fa306c62254064671b60516052003303dce0213ddd10043396a
  | 6, 1 => 0x8aecb0f48a016f8987271ee186b9d33085fd3e048463c87c7f573f3c7dd10da07b4d420b7b35d1fe7ac9c7137ac7da9e77c6a699748e4b3372aece1b70c070756db4f8616d738d916cf0a1556b9c40a668cf341767f6157267a4e7bf66c729eb6562b13b6505540265007d2a63cf28af6304fc68615a996c5f63ea145f06fbbc5f02363f5e8aba995e5d17965d17c2825cb7dc245a1eb8ca581f36fc57a83da8577680b0512dd5fe5129108150d19219506e6e104e9972aa4ce1e6e64c93db9b4b4bde274ad47ae34aa6d13a4a881d714a8681084a7d4910499d5af248e9f6c246c453664563143142a4d7b041c788de41add2ab40d4c2e94082b7d03f087e6b
  | 6, 2 => 0xe6dc5e72e39f6c1ae1a99461db1c1704daa5b390d92b8a6bd6fe8370d4191629cff6be27cfe6903ecebebf36cea83d2cca9d51f8ca3b9792c7e2cb09c6231354c3c15dcbc355d57dc2a3927fc28d1a22c0e59978c0895593bd4a6355bcc42c3abc7c23c6b849ed96b7d9b134b6cffbabb28a5633b26930b2af3f809face0a7a0ac1fffb2abe2df12a63434f8a4e5cfaca48f84a6a4310341a3fc1589a2130047a1bc92ad9ec4e4d89ec082bf9b89bde999ffdb2c985b0f3a983a311f979ba74c9795221595bc81019560467f94be8dba93dd575c93787a549373b4d792fd768e9179bb9390cb0ee88f166cc68dfa6d6e8c26b56e8be7ff488b6f548c8b32a04a
  | 6, 3 => 0xfc0dce55f9acebf8f34d38eeecd4385ee797c824e718df22
  | 7, 0 => 0xfd6d7d12f438b0ced1229a47c872f5e8a21300479c0899408159b529616ad6cd5f32b75e4a8681084a759e842957f7c71a3d9d9112ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x60980400000008402080400000906210100000240c4202000004298040000540c4008c0800089880718100000020022010010009188604000000520080400000006008000000000000030000000010202000010c214800006002426181000000000a101000004000c4020000000200404000010a06100000000488520000182429806000031080028c08000010a011000000000002101002a0429806000000012300800000001c40100e5480048c4402001800910a600000008002880400062184298000085048c0300
  | 1 => 0x4000008003880800001886010100000400c42020000062100404000004c10080800000004288000000000021000000062004404000001231080800000000608000000214c12000020009188604004540e018c0800a018a62181000001308020100000400144040000081020804000009a40100800c414002302000004281c4000005412310c080001024621810000003808201000000600440000058c4028c0800a8900031810000020480201000000000000200000c402880800a8900071810000000000000
  | 2 => 0x880c40400000d1018808000018a6210100000038062020000006014400000000002840800001000310100000000841020000048980400000000201880800002026210100000300062020000020988404000001103880800000984010100000244c4202000002001c404000008d130808000009801101000002340c200000000301440400000500388080000182261010000010006202000006001440000000c003880000000980510100000214c4202000000001c20000000000184040000208609010000013006202
  | 3 => 0x142000000000234408000000042881000000004c1020000000100204000000010040800000000108100000000c51020000000182204000000010440800000000708100000000c0102000000000c204000000031040800000a207101000000484c202000000901840000000d021480800000a001101000003100e202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0xa141830a2c0050a2848800003830a103000a0c104060c101
  | 4, 0 => 0x3414c8c0c6028c2e58015284c3101a48886203c3050c146850c3868c
  | 4, 1 => 0x4e982a20a302854a90d93488d117423101f1018f1d1e40e080c44d8d
  | 4, 2 => 0x1c6d60512a428f10ac79b1aa152830884854c2429f1ca43061e3c2a8
  | 4, 3 => 0xacc28636c82b10c3c7303614d974814daf1aa972d446c326440c72b
  | 4, 4 => 0x19b4
  | 5, 0 => 0x7839ac07e1940e7c54aab1c3873d1cf1dba70e5c0e6e549b640d4a88
  | 5, 1 => 0x2b1870e70e50454439b38883a1a3721473874550421c8db8e823870e
  | 5, 2 => 0x264201b6b20443263873c2a3a3c30c4c7156cd5b0e7909a8e2ad470e
  | 5, 3 => 0x1c3a84f46d4ace92f04159af09ba9888a0e963843c952471572e1eb5
  | 5, 4 => 0x7aecaa0ab42a356c41e8e2a149b56a4c98ea748751303618e6e55ea3
  | 5, 5 => 0x4655e0e4638a86b4f1bd92af47351039d8e364ca431d62b93475843b
  | 5, 6 => 0x7a4ca85b8f5abf8655a882a149a2a034ab61c56a882652d9048d4a8e
  | 5, 7 => 0x8e38fb726ede356ad499577149931d08808843899b2a4c7106a82a88
  | 5, 8 => 0x2081b137ed91de9af503b1d2c98e2ad510e1c82ecb0c4c70e445498e
  | 5, 9 => 0xc0f49a2c380415ac4c70e6e3a113b2809df7639bbb1cd91156a54994
  | 5, 10 => 0x40544361c6dabf106db3b6a38447453b18eb43900c704f113b888705
  | 5, 11 => 0x6c3870e1c41cd11cd871544d68221c8db6472f0ab71c39d061cde293
  | 5, 12 => 0x15bad910eaa387382b75b3b2a55be5
  | 6, 0 => 0x4199195d1c11efddb5066468366b47a5fea41a7369d19f3232a8f33f
  | 6, 1 => 0x11c3323ccfca9340211e64681066b440adae2d49eee08f6a3479f823
  | 6, 2 => 0x46e51f0d28f7e8dfa11e641991a046809a3da8342341cb6a0b48dfa3
  | 6, 3 => 0x47cd06d1081193468dca02681066cf69ca0e68d023419f4a3da8f36f
  | 6, 4 => 0xda577e9dbc37da40811c371a1aef468082041691a31d9f6207168738
  | 6, 5 => 0x479ad20b4d4720e1b91a346e5cefe64ed3f479b3a341a3367d28f3f0
  | 6, 6 => 0x1fefda551b8
  | 7, 0 => 0x81fbf7e8d1bf7efd02340fdfbf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 3 => checkCutEntry dom_52 roots_52 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := (range_split z3_0 z3_16)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 78 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 78 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 168 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 98 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 98 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (9, 1), (17, 1), (10, 2), (18, 2), (12, 4), (20, 4), (36, 4), (13, 5), (21, 5), (37, 5), (14, 6), (22, 6), (38, 6), (39, 7), (9, 11), (10, 11), (12, 44), (13, 15), (13, 45), (14, 15), (14, 46), (17, 19), (18, 19), (20, 52), (21, 23), (21, 53), (22, 23), (25, 27), (26, 27), (28, 60), (29, 31), (29, 61), (30, 31), (36, 32), (40, 32), (48, 32), (37, 33), (41, 33), (49, 33), (38, 34), (42, 34), (50, 34), (39, 35), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (39, 47), (39, 55), (40, 44), (41, 43), (41, 45), (42, 43), (42, 46), (62, 46), (48, 52), (49, 51), (49, 53), (50, 51), (54, 52), (54, 55), (56, 60), (57, 59), (57, 61), (58, 59), (62, 60), (62, 63)]
def r1sG : List Nat := [8, 16, 9, 17, 10, 18, 12, 20, 36, 13, 21, 37, 14, 22, 38, 39, 9, 10, 12, 13, 13, 14, 14, 17, 18, 20, 21, 21, 22, 25, 26, 28, 29, 29, 30, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 36, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 42, 62, 48, 49, 49, 50, 54, 54, 56, 57, 57, 58, 62, 62]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 11, 11, 44, 15, 45, 15, 46, 19, 19, 52, 23, 53, 23, 27, 27, 60, 31, 61, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 44, 52, 45, 53, 46, 47, 55, 44, 43, 45, 43, 46, 46, 52, 51, 53, 51, 52, 55, 60, 59, 61, 59, 60, 63]
def mpG : Nat := 0x3fffffffffffffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 32
  | 5 => 270
  | 6 => 965
  | 7 => 935
  | 8 => 194
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7e8296494caeadb3
  | 4, 0 => 0xf82997abf3c73c97e440b437e1b5799cd4439e30a5753fd7a44b0d4ca26fb59a9e83c592989f8f2386f2394d8466feb27b62043a75cecdfa759fff6b6eb8e8a26360b4885c08d08d519c7f5e5158833c4caeadb34b9bbbfd4adc65333ce5000c33a1b9382e07c73c29fd804124d71fcb0563445704d175140330a33c002d1335
  | 5, 0 => 0x2a03294d27818dc725652c7322bb113822af0412211ae96320740efc2019b5651f5aa2b01e05f3341c8bfc691a9920311a98bff81a4003381a33d29a18e2e554180d855d171c1f5316d255311639c7541560a404154ea55615268e3914fad2c11490e4b814471a961410758a13ae8cb913463ceb132828ed1302b02312f5637f127ce4be1234302b12089dd611853aef0fc8955e0fa8077d0edb9e800e662bcb0de415280dc2921a0cc508920cb277740c98175b0bd0df0c0bd07ed30bcbb15d0a499a8409454438094076c208daffaf0861aaa40783ba8506de936205d5b70905aad1f905895eb00512cb180448dbe103ffa69502e354b501c343d200a4c504
  | 5, 1 => 0x551e50b7539d437d530bcaf05303f0d95293161c50f029cf509cdaf64fc5f7444fb480b14dea9f924cd75e004c6ca88e4c59226f4b834ec94aa14f334a7676f549feaf8a49e16df349aa6124498e224b498c49aa490d54e14880282648665b6746fa76cf461b032c4582754f457a831344fc1183441a791b43d513c042aa675041d836d64135d3354044c838402d4b7f3fe194e03f967ab03f8dfce13e9b1b763e6bfff13db98d9d3d02c2463c8913c93aa9f10b3a50f0a23a35933a3a0fa0c5376056443652334b34c49ab23329e98d328ec782326f4e2f30ac35813005e4ab2f91e9d92f7c9b072ebc4bfe2d7aaa102ca953e22bcfef962baf86b42b7c8ca1
  | 5, 2 => 0x933e0e5a933409549315a9fd931305459165655c8fbb9e2f8ead1e968d4783228d3063948d030a488c5ca1d88c2550a98abc488789bcd8278874a8b687a0742b873be1eb8638ca778624ebe284d7d96f84431ec583ad8fdc8233e8ee821d6c1c81549ca17fbe88287b81a35c7a8b97d97939951878dd493f77af0962772a58de74a6355a749f1e4373ac1f6c7343935f6f88714d6ae747e969343eda68956b636852a6726852463967af50dc6698834865c70b9e64fdd223641c39bb625ba5a26143edc7603afb6a5f8db2ea5f3ec1305e0fe4305d01e7a35c73a3025ba5a0575a88b94259aa0d0e58ca223758300885580a1924571ed27356a216605567f955
  | 5, 3 => 0xe1ea388be1df7af9e0604795df4cb610df1eeb9ddf1ca330de040ba2dd6ee8ecdade8ededaba481cda34f37cd87e527ad3f250b8d3c6805dd1a3db63d05209c3cff45fc3ce884b80cc0a2583cbfd10e5cbc57dbdcb22e6bacb22b50cc9b78111c7f317adc7731136c4cb174cc0a99e12bfff803ebede911abe1e6377bc53567fbb7a7c57bb51badeb7c1dd21b642ae27b56d99ddb568d71db409bd91b31e62beb2dd9c82b0932823b0164ff5aebb5da7ade4e2dbac30230cabcee3d7ab59a840aadb7b33a8fe4174a8fdf2f8a67306d9a45b9ca1a1f297c79fd11fe29e20772d9dc9a0099d67e1e79a12a8b09993944f96ef404d95c948f595a0e49894435c86
  | 5, 4 => 0xfeb5f3e2fcf6cf50f82997abf0b279b0eda0b577ec320a9eebc48099ea251ca0e8f1f1cbe85fea04e81696bde474aa7ae3fd8ef0e262212b
  | 6, 0 => 0x9a9f761098061070907be4c08e6efbd08dce21908d7f62e08d199b008754685086919d60861aaa4084d928e082dc18b080ee65a080df4e807c56c0e076c1b6107671a81073ef6ce07134da8070cf2ba070cc0ea06f3e07c06bfcfb7064dae350626c9d3061ec7a9061928bf05895eb0055d887904f6b53004e3002604df6c7b04dc8ace04ce6b970481b81f046b70fe043e9cb30434fb0b03f05f1f03ecc48203cc0a2c03c1d79e03c0245d037f07ee0320d5bf02e354b502aaa820029b3eb6021a88b7020aef5a0207ae4701d8371201bda146018f738c018eea46018bcb7d0189ddd300cc359400c9058300900e5800540ce0003c083b00343ea80012918d
  | 6, 1 => 0x14471a96140ad972140a8b7513ae8cb91396ebd4138c98ad136a42dd1305faff12dff296127a389c1273c2ca126f9826124b5c53120daf8311aac57711853aef116b568111318bbb11274d23111a0f021110015810f634d210bbc7a4107ac0641065f24e1026c7d6100b97f70f8274e80f40cd210f03be700ed8b1460e44f8140e43cbe50e19b4e70dffe0d80d9b8d3b0d805d5c0d7a66490d47a6d50d3d5ac30cea3ee90cc241c30ca3b5de0c98175b0c20861a0c06e40b0bfde83c0bd6e29c0bd4c53f0bccdd8b0bac754e0b6b7ff10b6590e00b4d5e050b3c9f000b309a520ac655380abc6c3a0a9e284e0a9198250a3c53ac0a08e7a709e179f209ac51b4
  | 6, 2 => 0x1d78015c1d6f5af61d663d851cfeb96d1cf19fee1ce505f21cb90ca01c9b1e2b1c83ace61c1be8951c07a01a1bdc1a191bcc5edd1baebe361b9542101b8bba8b1b7ab8991b78e30e1b0466ce1aed5d0e1aac41ab1a9920311a98bff81a6665531a3850831a2dc0a01a2c019b19f1f55719bb48161998bf58197df74d191c682e191751fa18ef547f18d89424189320e5188c60fa18683401184557ca180d855d17beeba317a897ff17a5a6e917a5233e171a81cc16fb0aa1169434d016912d93168b01fa1657aab9163ee168162dfdf716098c7616040a3f15f51c0615d64d4715d326eb15b9b4a615b5bcbb14fde95414f0774814a4234014883aba146fd006
  | 6, 3 => 0x2cb8e2dc2cb497d82c67ff0b2c5bcef82c1ace6b2bff41ac2bfb73952bf0eb492bb49ea52b8218982b4571172b4380652b1209b12aa0a0fc2a9fba6c2a75d2b32a06febc29ed899929dbb70129d3661f29bde202293cf7d1292cc2f228b6813f28a127052884ead1283732cc2819d12e27f1f834276bc35927343aff267dec47267735d0266c3145265b817826341b0a25e91c8225c7179d23f1dbb9235b4a842358b7b2228d854b227c8dde222e01cb220dcf4a2190aae62158bfdf213472b820fe8b2920b97982201a57e52012926b1ffde9301fdc84871f8294af1f7a32891edf0d3b1eda63d71eb85ef21eb388ab1eb2b99e1e39f8d11dd8600f1dbce729
  | 6, 4 => 0x3af777873af3b84e3abc37383a7dfdb53a501e9d3a38e6793a32e60a3a2e66753a2cd6bc3a231f3039d96afa39d1eb8a39ba7a3d398621a1394003f73914ac5938c7c91238a64e0f388f751d383a77d1383677c53825901437e57dc137e3355437c650fe37aa589f37a32bda379525d73733aea036e6415536c182cd36b902c93652334b3443f2fb343dc5243411470833a1fd523399581333635c22334396ad3328f15532ff2d693263438c3213d69831c302be31945ab8316ee85c313597be30fcad7c30f1bb0f309d6ca9307539663073f2ce305730ec2fa4693e2f5966ec2ee3adc12ee17d6e2e8552972e65ae532e401e0d2d8cbb822d353a502d05ed91
  | 6, 5 => 0x45db20cc45ab5e7845847fdd457a83134550fb14451d1bde4514aa4c450a2e6d4502efb5449b11e04497fc08444e1161443e78e94432fb8443af2aef43718f7e4367e765433df35342f6f31e42e5373c42dcf9114296e66742847983426e9cfe426d6227425f016e425281b641ec4a1f419926b14131d7db41267c2840d1e64440b4047c40496947402d4b7f4018e0aa3fd8fc983fb5b5703f8dfce13f610f843f0a71413efd24a93ecfef5d3ec719c33eab3fd53eaa989a3e962a593e6256cb3e47e80c3e12c7723dd5ca5a3db98d9d3daacb323d9be8d03d02c2463ce43d173c91fe883c9054d03c34548c3c115c3c3be0c5563bc132573b4df8cb3b410559
  | 6, 6 => 0x54465ad154417a9c5416dbc553e9b55f53d84dea53b9ba09539d437d5317ee9052a05ea8523b8f6651d1d1c651b06d1d516739d051551b2050da5c0050ae103d509033304ff0d10c4fc134884f81338d4f4551be4e7c13ea4e77e4ee4e11e8174dcce9ac4dcc17ce4dc98a5c4db78e804da2efc04d9eae124d85613f4d23a4154cf076f14cc9953f4cba17234ca741e84c7de46a4c01ba9b4bfbcd8a4b76042c4b6b8f714b4d31944af740144ab376264a6ca5344a29d58449ed93f349cba35549b7a47d499f432649790bd4490ef34c490aebb548e2692e48b7e95548b27bdd4836991348283b8b475821f24737c0e5472e06ef471f26894707790446bd5f23
  | 6, 7 => 0x62d3f1be62643499625228df623723a86229564761a32b2a6152273561283cc861254769611132e960d89f9b60bf81405ff33f7b5fb776105f7bf6625f5cbe8b5e4ff0d45e3446a55da5d8375d5114535d4026135d02784f5cb20cc55c4d17775c42041e5c3cc5505c3acf565bfe7e555bf88a055ba9e6d95b6feba25b55137c5b49d8815b1a9d9c5acfeca75a8d387a5a84336a59e8686759c1db9659bed8a159b0c89559af94bb5973c87a595c4bc1591a65bc58f6254158a982b85875f27b5829f0ea57802a7a5765d7f5574d0e7657258dfa56a5de23568834af5675a531564b9c65560db000552c179854f83e3a54efc5aa54ea248154ad66bd5498f203
  | 6, 8 => 0x735f521c732c0f2972c8e5d372a88faf729bb8df723d500672345e6f721001d271899e06714dafed712f70ec70e1d4ac70d4178170ac4481706f2a237062a0436f78a36d6f1e3cdd6f0859726eb613f26de1be8a6db661246d3ce7416d0dacba6cfd36b26c93ea186c751edd6c2407336c15084a6b5683ef6b362a4a6afd8f376a89b3546a859d366a4bcd136a26eec56a1b933569b22b1c68f91ca168ca870b68582da76847a826681feb9467e7584667ae2a0667377d8e66aa710e668aaf0d65f7190e65db00f365ce607665cc9075655ea97f655313cf6524f6dd6524164164ef6f3464b490e264a02627644ab81163ffc8c863ede2c763b0eb8f62eaab4d
  | 6, 9 => 0x83917e6683664c90832e4de48238e448818d68e7815fd16e810acc26810313788101836480de945c80dc5fb680a468487f9cc9a67f85c0f17f6c543a7f6098547f45c8f47e97a3ab7e51251b7dc4c1e57d9026d67d66b5ed7d384bf87cbc547a7cb0de5c7c93f01d7c7c53017c2309db7c19adc17b47b9167a782c157a56c64c7a5301377a2049ad7a08b58279f6535879aa718a78e6aef27834d32b77f24d9977c084fd77483a3f76c4582a76aea9b47696c249767d958c7677109e7673bcbd75a76b83759ae164758c4b047588db6574efffaf749f1e437476e58874414abd74391d8f7425b78674236f1973d8ea8873acb30c73a928d37397e238735fb255
  | 6, 10 => 0x93232e919313054592c86e7492a69b2092568f38924cb3c59229e42a921ac24891b1a2c4918715f29165655c90ca340d90a4b1319081b4618fce5bc28fcb549d8f8f87ad8f5ba7908f4176b68f21ed188f18c56f8f140ea98ee932258ee3a2968e5716668dbd13c38d76fa0e8d4783228cddda988cd06cf58c96b27d8c5867fb8aebbf738ae92d2f8a77cfad8a563ac289fdb78489ca6390899004d289792bb48954131088fcfe5588b0e65988429ae18828d6b287bd1e2f87a34c43871645c58675f4ea866f50ff8638ca778602f4a585f044e985eefb5785b9459985a7f23f854eac18854b257a8531423284e62eca84bd95088442f72e83d1c83b8399b147
  | 6, 11 => 0xaa94659eaa6b9306a972a6caa89447a1a846bebba7785ee2a70aed3fa67306d9a59f049ca559407da539b0bba4df143ba476f410a46adddda43c95e5a3934aa5a35cda5ba2011560a1d06206a1bd8674a1a2fb0ba19ee344a173404aa12caac6a0f4301ba083f78aa035bead9fe5b8ad9f1ff9939ea1b2f09e4115379e2af8109c4138ae9b7ffe2c9a902a999a755b399a64879f9a116e4399fed04399b553cb98f4c39198f3dda398548f05981cb9c597ea209e978633a897712abe970859b496c20527969b231f9690ff58964b9eda95c1cb5d95ae692c9523aeee94e3193a94d7ee6094afcb4c94a7577a947b5fce93c0643f933e0e5a9333ebfa933066e3
  | 6, 12 => 0xbfa68655bfa33680bf4c442abf0d0ec2bef19b48bede911abe5be17ebe2c5091bdeaa865bdd50b99bdb60158bbf07120bb2ac6bdbae3eb25bac8952eba4b80e9ba048523b94cad87b9100a30b90f25dab7451548b7055c30b6a60560b683eb3fb65a97abb5d9c0e5b5c90a73b5b18193b53603f6b49c96a5b4516919b3cf5d10b30c9a10b2b27cf2b2aefa8bb2015185b1e0f7e0b1a0dcaab15a0d0ab0815f75b0296cefb0164ff5b00baf20afa2a56daf9fec1aaf9f8be1aee62332aee05c58add6ce35adc14f76ad1193eeacdd6de9ac63d5a1ac4c14abac420587ac30230cabf9c652ab8a2007ab7edeefab524c03ab417f82ab21f2baaaf9ac54aae65112
  | 6, 13 => 0xda814efcda53fb0bda11ee3cd9cdfc27d8c58fded8bdaf8fd8a545b4d76907b6d72d2913d6b68496d6762233d58b7f7bd5341768d494c8cad3f250b8d31889afd30a4e42d3033591d300935cd2486a52d1a51e2fd1968d09d195dfd7d1182825d067adfdcfa7cbebcf52f589ceda9967ce80244ace5dee89cdc74fb7cd65b067cc7697b0cc0e9587cbf48382cb62e1edcb4c61c3caf09a75cae1e8a9caae03b0ca66c3f9c9f56e6ac9f0a25bc9e00f81c9c8551cc9455037c8d7a752c83b95c5c7ea5de9c70086d9c6a03533c5c3c8d6c5acf916c4be8fc0c4a8c8d2c4754c3ec467d87ec2724974c23d950bc1f2a3d0c1dcf752c19f3d33c1311d14c0a961c4
  | 6, 14 => 0xfafc36affad0f113f9f63b1df96ff043f8953473f84debdff7c9a10cf68097a9f64d7303f5feeabaf5ceaa05f52372d0f3c23868f389b1c8f224641ef0b279b0f0445991efba9ba1ef71defeee35dd21ed2150faecded108ec7c6a35ebf6f907ebd99769ea2bf780e9a6d003e95faaf1e8cd178be85fea04e7dfbdece6ae49d2e68a6cbae60e1546e4f67d47e33e61d1e32f563fe323e622e2d03aaae2186d6de1ce3c1de1b8b017e1997a42e1742ccde1725455e105fe40e0dcb4d2dfd8110cdfd44889df9f9127df5efdf0df1eeb9ddf1ca330deff5c9bde94f84ddd84dadedd12e525dca445e0dc985a5fdc60436bdc41c090dc02a0fedbd8f409da9af9fe
  | 6, 15 => 0xff0090e2fe0f2ad8fc81ec46fbf84dcafb83f03d
  | 7, 0 => 0x922b38a08cb9ce1088b192b0883b66b08485be908359101082d6e1307a6f79407983db6076e1a640760bb6c075f54fb075c9020075729a7074e33b207288681071ebcc606f5b25c06f3e07c06b6b9590692b777065df0bb065b88aa0651a77e061ec7a90618503a05ddfcf605dbfaaa05db45f105d6700905ab6a7705a69430053be41f0532d2370523778904fa6d9d04d064d104b9ec72049f7cf0045b3bb60452f3e50434951c0405c08203fca6ff03ebf0ec03708add0320d5bf0303aeb602fe2415028e4848026a256f02351ddb0207ae4701f7725301c289d9018da38c018bcb7d0122554d00eb96d100983ee9008bcadd001611440012918d0010041b
  | 7, 1 => 0x135a76ff134b12ac133bd6551329c8161305faff12e6d71512819f61120515361192c5f11168de3810cb812010c9a5761096e6f2108cbea21082e40b107ac0640fd8b3870fb14d190fad05340f80cf0d0f7f57400f6ec4750f4449ac0f3c26be0f20ffba0ee01be60e61175a0e5684bd0e499dbe0e44f8140e2706c50e25fc200dbcfb760d9b8d3b0d938ac30d7a66490d6a41550d39b4950d17fb3d0c8fcf4b0c36437c0c2d1daa0bf1fbec0bec8a730be601960b70e1e80b56d81a0b2d9dd90b2284d00b1b29f80b05ba070afaed940af31bda0ae4e73e0abc6c3a0a5667000a52f1e50a4e56090a1267610a0cdcc009c4490d09baeccb09a0797a09931192
  | 7, 2 => 0x1f2d0a7d1f25c4b81eda63d71ed7b7751ec8cee61eb95c831eb1f0a11ea9381d1e91e6ab1e6e6ef41e6839451db48e521d8757d01d7e9edc1cab58431caa182c1c8264921c6686f61bff6b811b8c8acb1b3f96601b0cee2b1b04528d1aed5d0e1a8942431a6665531a59cb571a2dd20519f58fc019a279991990580c198257a318d128cc189a812518924d4f181b6ec817a5233e17919cb61783d36c176844eb1767ef901740cf131734a4ab16fc749216fb0aa116345c86160e528215ed3774156d3f6e15653d68155737d0152cf2d114f3930214f0774814b7034414a0bc12146fd006146dd6781467bfce145075581403db2313ffc75f13f3fba013b09747
  | 7, 3 => 0x2c0d41422bf0eb492b8e1d652b411ce62b08aee72af828982ad2a9b42abc5ba82aa9ffb52a6bb0532a5af2ea2a335b0a2a2da8412a03abc829f45a9a29a9adbd2989f1ec297038fa2961a883293c0fd528ba367c2885da4d2881b798285fec62282ec36b282e0aca281987ad28147fd127f211d527d6d48b27bf8f0327218e312714abfd2611ef1a25fd7cc625e91c82257d279f2568d3b02566d73a253426f525029ba324fe889724fac72624cb5a882497a9292429741123fb2fc42338682b230e242c228c8ae2228c773d224e4f0b222383cc21dad70a219e3976218a6456212bf1fe209e1b162059c65c20173e4b2007b7de2003aca51ff981131f8294af
  | 7, 4 => 0x36e6415536e3dc9136c9e02f368bf786368109a1367e8cd63627adec3620a030360fa01235ab71283576bc2135747c40356e0b5e355a4326354fafed350939373502d30834be4ea33491b997341c5d5033e3827633cc835133c6f8b033a178b2339a4d6d330c45153306000432ff2d6932a6b54232a1c46d3217679232144b9231f3ad7631d9335b31b8b860316e3c873116c2b731163e1730f8fd8130efd47d30eebde530d4238030d2b862309db6ba307c57413073f2ce302c87ea302a0ae3300ae0c92f3d7c162f00e7672ec7b9562e73ac012e65c3952e28a2bd2e2364a82e1f778a2e176a562e12320e2dba570b2d88d5f52cce2c512cc1cb2b2cb8b765
  | 7, 5 => 0x4542fc5944e3171544d2e44d44cb9f1544c2d9b344a494fd4446ed85443624824433319843b89a5d426dd9344260b36e421e5fa141e0677f4163b14e40ff75b740fbfef940d9ec8640d4a71940d334b640b4e71b408d53e24051be76404969473ffed5c13f8dfce13f610f843f50fede3f0dec163f014f4d3e9b418d3e6fe7d73e3b7bf63e2a98cc3e12c7723e0d2b5a3dbf183e3da79b853da210e43d9d8ddb3cf37ed13c8345b73c394efb3be2d12f3bdd30063b8bfd883b62a3043b10ae353a72e4773a720e8b3a6372fa3a5731083a2919be3a1afdc03977cb6c396aadc838b5cabe38a64e0f387cf53237f945f937ca2b8337a32bda377ae475371be021
  | 7, 6 => 0x5047ce895036bec64fbd92904f0d32354f0a1a614efc310b4edbdb8e4ebb8e4e4e42b01a4de64c624c8b75b34c6a110a4c3ee3be4c2e2dab4c2b61184bfbcd8a4bf0d94f4bd2582b4b9331ac4b8c9db84b5eca594b2766044b0721694a1749a94a14e4534a058ddf49ffafd249cba35549c6fd4349a3e91c49583502492a2f2d4902b95548fdf2d7489e7dbe489636af4879a9734869a69c4859eb60481bdd5b481bd556481b484d4819470e4808451c47cd22e347cbf930479295b947821899475821f2472aea9146fc4b6046edd13946c5dd0646bc259e46bb5e8846bb4d23467fb11a467f81da461dba184605170145c85bdc457df045457ce1024562ed4f
  | 7, 7 => 0x5f105a035ebaaa545e9d022d5e74deda5e4644e35e3446a55da44f3a5d4026135d2b433d5d068fe35d05c6aa5cb20cc55ca0a62b5c4617e25bd98c4f5bc4b6395b6f09f15b1b4a615af33ad65a9fbe915a525da159b8f8d458d6963f58c29e5758ab8d1058543af7584646e358227c715813abce580fa51b57c7230657802a7a57607d9f57378c38572e2d7f57258dfa57143597567b161c5624ee3c55ca845455ba4f7555ad9b2654abc921549473ae54920a805479fa165478803b540fda2c53ea6a9653e55d0353c061ca53b9ba09539e2506536420335315d08252652dd5521c231651d54e51519d03ba51378e3850f73d0950da5c00509cfade506e832d
  | 7, 8 => 0x6d4190ff6d36622a6d2e51f26cdf4af96cc659836c3d6c836c11a4d06bee9c076bcc8d236bb20bb86b7aa4ea6b5683ef6b38251d6b3602b36ad5748f6a8d10a46a6356dd6a59581569c67d5369415288692befcd691fcbb9691de15368e057d568c77ed4689eda766872549c686e51d96845e96467fdd7ab67f48ee967a6ae0a6793ee466712e379670b8a3866fa36b566c0728d66621f5f6661719b6653a3d965f7190e6459c1726456de426437e5226433b05064324b9a64170e5063d8096f63ae5c0963a5592a6382fe5e634fc658630785cb62d36ee462c7d934628c736e626c61f960d48a0e60cb51a76069add66061a65e5fe54eea5fba72a05f16df6a
  | 7, 9 => 0x7fc8d0e97ec91be97e5f5e497d3d964e7d384bf87d0c73c27ccd8da77c18d8f47bc4b5377b9138a37b36f6787b14e12f7b147ccb7a5716df7a451b037a3119df7a2be2bb7a12edc279397a9c789e7b0c788c2ff5784d1d88784926d377f91bf477dbdffd776fca41768b955476695383764de9f4759d97ad759c7fcf756ff5b175482a5074bcffa47480d247744d33b174391d8f7413256c7406288473e7ee5673cb9b5a73cb755b73b3ef32739cb4ef738a3282732cf77773205d7b72f4642971ebea7c71ebaaed7197baf0717d774a709ad9b2706c37396fc1a6c46fc19cc56f43ea976f1f6dc66ef5db166eec8df16ea436516db7096c6d7663b46d72199c
  | 7, 10 => 0x8eb6e2ca8e3d634f8dc02d048d4783228cdd34a38ccad26d8c8d8ad48c680ad68c5867fb8be51f988ba50d7f8b69ff958aebbf738addff2e8a7f4a848a529ffd8a22a43e8a224c2889f2d53c89dd54db89dcd03b8994cd6f896448de891c294588fcfe5588ddb23a88808be788505af7880cb50987e29fff87a82a1f87a34c43871ac4fd86d8c4328638ca7785ae8a6385ae6d3f8594be758583b1c4855f036e853e2c9c851e039584b77d6d845b82128453f5e783bb2356837091d983342b9b8327919f8315c732830ea44382e41c9182ca3dec829b3c8382733bd8826594638183361e8180c8a08148e4e980db11f580d3e75480bb9d718072e986805199b4
  | 7, 11 => 0xa4c25faea47fda1ca3014940a293f09fa219d787a21667e8a17d8c32a14a8c27a144a119a12caac6a0c6aa12a03fb90c9f67cab99ed629319e56811f9e28096e9d6f612f9d50ed189d17e9199d0d7fa99cd4d4749c94bef89af215bd9a35e86e9918509a98f4c39198548f0597e4107297d47e3a9747c87497173fd7971329b9969297669668a308954c1bfa94ffe11f94c496b2941590a793232e919309a0c392fb6e8992d172109277c359925becf9921ac24891ecb7d99180cfe5917c5ce2916ce03390bbba7a908d554b9087caaa8ff3586c8fdd52db8fcb549d8fa4fb548f8f87ad8f5565b78edfb5628eda2ac18ed0cc8d8ec7b0ec8ec614628ec4b02b
  | 7, 12 => 0xbede911abd692db8bd411f91bcb830debc6660adbc55a6dcbc16587cbbf07120bb8e6b58bb89e334b9d60c18b9bd2aa8b985498cb8e5f47eb89bc33ab8908438b7794bf6b777303db75ab982b6fad8c9b6ba5908b657f013b606b837b5789ee9b4516919b2fcdd82b2e78f07b2908128b27d87b3b05c2166afec201eafbbda67afbb9781af4d7762aedd696ead9210a8ad909ffbad8b155aad176ad2acabef27ac2a5629ac01d68aabf9e0bdabee24d7ab49c28aab418556ab3614dbaa233deda9f74331a96e8bb7a96554f9a930a090a8c71168a80cc6e8a76907d5a70aed3fa69991daa6964205a683dfdba6772ffda6768364a617e03fa56122f2a559407d
  | 7, 13 => 0xe5da3a0ae5d4af69e51efa1fe3b25197e27f8974e1c39079e1471e0be0a41ba4deff5c9bde53bb01dd490deedc993ba3dc93b102d9a4f755d94db96ed8bdaf8fd817ac8ad80d915cd79a2693d7023ebed645b06fd63a5543d5fc183ad51f7162d4d9d53dd48b475bd4244a37d300935cd2000cc0d1a51e2fd16ca0bed167161dd0f86a60d09297b6cfed8f17cf52f589ce99c02dcdad19f8cd8391c8ccffafb3cba1352ccb62e1edc8d7a752c8a8449bc8655fdac73d1a81c68c5cc6c6459ca7c5825014c57fd30dc4aa4648c4927c81c405f0aac3bbd26ec395e637c383c5d1c31efab8c0e46e0dc0cbe353c04df0c2c011759ebff1fad5bfad3a07bef4850f
  | 7, 14 => 0xff7fb4bfff366950ff0090e2fe24198cfe236c5afaf3b970f870fc14f6f4507cf56533d5f4f2ec5df2983835f262f14bf09b91cef04f03a7eeecb21aeecb218eeeb4623aee803053ee2cc9b6ee273f15edc3c90cedb91ef6ec7c6a35ec61777feb8188f8eae1546ce9a8d83de94e5ccee881f5cbe85619d1e818f2fae7a0bce5e77177a8e75621b1e69211a6e68a6cbae627aac2e60e1546e5dd3acb
  | 8, 0 => 0x361b137435e8537e356e0b5e33dbc03533ac49493263fc8c30797d6f3073f2ce2f8bb0982d5b5aee2c9d909e2ad2a9b42a5066c5292e66d92781934226c74c06268e2ccc258e4d122566d73a2563fe1925029ba3250036df249d63ef22d42c942238b79e21f40ce01eaec2be1d43fbd41d291e511ae554351ab4cb981a6beff41a51558f19e4b4771867ad1418622273180f157b17802805168319a41519e8a3147be17a14755aa712b53745126ac74e12653cad12623bec122bc8a9108cbea2107ac0640f52f7e70f078b560d7a66490c5bdf350b8bbf6b0a8cc0a209d69a71093db68009213d85069778ef05a02dba0499b2c10320d5bf02c7e1c60122554d
  | 8, 1 => 0x8077f7197de7aeeb7db0481d7af98ef1787e65d275b7bbb0759045d8735a86ea73125d127128b4976f653f376f014b916ef5db166d42739e6bee9c076b9b78996b2bced16a2f9d676941528867ce1d7a6543574163ff7f4763d8096f63716914636bde73626c61f9605485335f938c8758bcfd2356c7b29455fdc57d559741d65547c2ff538b1ad852652dd55123e019509cfade4fc5f4ae4c50a0f34c1021324bba97004937a4af479295b94716cec646f3f1d646e757da45900db24541e8484433319842b7c1be41e4c45340fd5c893fd89f2f3f8dfce13cc5c4433c394efb3b6da8693a4a87f93a2919be387f886f37a8b67b3749f8bd369a694336209e15
  | 8, 2 => 0xec9f0221ec61777fe9f6ba3be9f12f9ae85619d1e3ff321fe382daabdf0b1436de53bb01dc742200da18a1ddd5be2d13d5549debd494c8cad3f99519d20f18d0d09be3c2cd52d7cdcccd458fccc7baeec5825014bfb0bb14bd15572dbc58e120bc53567fbb67b744bb553d6fb96ac126b9653685b7794bf6b5e0fc76b1c62e7eb1838f47add0e6cbaba7945fab858806a99d0106a5938a8ba0c6aa129dd97e959cf9c3bc9cee05e098548f0597e410729629213694ffe11f93a06ffc92e1305c90c13cd3902d5b0c8f95124e8f8f87ad8ee1a5988e5c135a8e349d828afce0bc8ac1d3288abc488789941c6687a34c4383b31a7d83ad8fdc812fe8bb8128f3f3
  | 8, 3 => 0xfdf4a2a0f7af6be0
  | 9, 0 => 0xfe971ab2f9554771e8e0e302e5f2c308d43a869fbc1d1430b749d50ab03b1c5f95c9546a62a89ff75d017f5144efaef63ef2c9303d084ce73d02c24619570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f0f0f00f000000ffccccccccccccccccaaaaaaaaaaaaaaaa000000ff000000ffffffff00ffffff00cfcf0f0fffffffff8888888888888888
  | 0, 1 => 0xf0f0f0f0ffffffffcccc0000fffffffff0f00f0f0000ffff00ff00ff00ff00fff0f0f0f000000000ccccfcfcccccccccaaaafafaaaaaaaaa0f0f0ff0ffffff00
  | 0, 2 => 0xf0f0f0f0f0f0f0f0c0c00000f0f0f0f05555050555555555c3c3c3c333333333ababababbbbbbbbbcccc0000cccc0000ff00ff00ff00ff000f0f0f0fffffffff
  | 0, 3 => 0xcccc0c0ccccccccc4747474777777777b8b8b8b888888888fcfcf0f0ffffffffffff0f0fffffffffcfcfcfcfffffffffffffffff00000000cfcf0f0fcfcf0f0f
  | 0, 4 => 0xffffffff03030303c3c3c3c3c3c3c3c3fcfcfcfccccccccc00000000ffffffffcccc00ffcccc00ffcccc0000fcfcf0f0fffffff0ffffff00f0f0f00000000000
  | 0, 5 => 0xffff0000ffffffff00000f0f0000f0f0f0f0f0f00000000f00ff00ff00ff0000ffff0000ff000f0f0f0ff0f0f0f045454545555555553333333333333333
  | 0, 6 => 0x303030333333333bbbbbbbbaaaaaaaaffff000000000000f0f0f0f0c0c0c0c0cccccccc0c0c0c0caaaaaaaabbbbbbbbfffff0f000000000f0f00f0ff0f00f0f
  | 0, 7 => 0xffff00f0ffff00f0cccccccc33333333aaaaaafaaaaaaafacccccc00ccccccccaaaaaaffaaaaaafff0f00000ffff0000cccccc00cccccc00bbbbbbbbbbbbbbbb
  | 0, 8 => 0xccccccc0ccccccc0aaaaababaaaabbbbfffffff0ff00ff00ffff0000ffff0f0ff0f0000000000000ccccccffccccccffffff00ffffff0000abababababababab
  | 0, 9 => 0xffff0000f0f0ffff0303ffff33330000f0f000000000ffff0f0fffff0f0ffffff0f00f0f0000f0f00000f0f00000ccccccfccccccccc3333330033333300
  | 0, 10 => 0xfcfcfc00cccccc00aaaaaaaaababababcccccc0cccccccccffffff00000000ffffff00000000fffff0f0f0f0f0f0ffffccccccccccccccc0fff0ff00ffffff00
  | 0, 11 => 0xc0c0c0c0000000004545454545454545f0f0f0f033333333ccccccccffffffffaaaaaaaaaaaaaaffffffff00ff00ff00ff00ff00ff0fff004444444455555555
  | 0, 12 => 0xf000000000ffff00f0ffff0000babababababababaffccff00ffccff000f0f0fffffffffffffff0000fffffffff0f0f0f00000ffffff0fff00ff0fff00
  | 0, 13 => 0xf0f0f0f000000f0fcfcf0f0f0000000000ff00ff000000fffcfcf0f00c0c0000ffff0000f0f00000f0f0f0f00f0f0f0f3333333033333330f0f0f0ff000000ff
  | 0, 14 => 0xf0f000fff0f000ffccccccccccccccff33330303333333330f0f0f0f3f3ffffff0f000ff000000ffbabababaaaaaaaaa0f0f0f0f0f0f0f0fbbbbbbbbbabababa
  | 0, 15 => 0xffff0f0f0f0f0f0f0000000f000000fff0f0f0f00c0c0c0cffffff00fff0ff000f0f0f0ffffff0f0aaaaababaaaaababfcfcfcfc00000000ffff000fffff000f
  | 1, 0 => 0xf0f00000f0f0f0f00000f0f0f0f0ffffccccffffccccaaaaaaafaaaaaaffffff000fffff00fff0f0f0f0030303030f0f0ff00f0f0ff0ccccccc0cccccc00
  | 1, 1 => 0xffff0000fffff0f0aaaaaaaabababababbbbbbaabbbbbbaa000000ff00ff00fffcfcfcfc0c0c0c0cc0c0c0c0c0c0c0c0ffffff0fffffffff0f0f0f00ffffff00
  | 1, 2 => 0xfcfcfcccccccccccaaaaaafaaaaaaaaaf0f0f0f00f0f0000ffff0303ffff030333333330333333000f0f0f0ffcfcfcfcff0fff00ffffff00ccccccffcccccccc
  | 1, 3 => 0xffffaaaaaabbaaaaaabbfffff0f0ffff000000000f0f0000ffffcccccccfccccccff000000ff000f00ff0000fff00000ff0000f000ff000000ff
  | 1, 4 => 0xffffffff0f0f0f0ff0f0f0f0000000f0fff0ff00fff0ff00fff0ff0000000000fcfcf0f00000000003030f0fffffffffffffffffcccc0000ffffffff30303030
  | 1, 5 => 0xf0f0f0f00000fff00000fff000000000fffff0f0ffffffff00000f0f0f0f0000fffff0f0fffffffff0f0f0f00f0f0f0f0f0f3f3f0f0f0f0f0f0f0000
  | 1, 6 => 0xfffffffff0f00000000f00ff000f00ffffffff0fffffff0ffffffff0fffffff0f0f0f000f0f0f000f0f0f0f0fffff0f0ffffffffffff0f0f000000000f0fffff
  | 1, 7 => 0xfffffcfc00000000f0f0f0f0f3f3ffff000000003333fffffffff0f0ffffffff00f000ff00f000ff00000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0ff
  | 1, 8 => 0xfffffff000000000fffff0f0fffff0f0f0f0ffff00000f0ff0f0f0f0fffffff0fffffffffcfcfcfcffffffffffffff00ffffff00000000003030303000000000
  | 1, 9 => 0x33333333ff00ff00ffffff0000000f0f00000f0fffffffffcccccccc0f0f0f0f0f0ffffffcfcfcfcfcfcfcfcc0c0c0c0cccccccc00000000ffffff00
  | 1, 10 => 0xf0f0f0f0c0c0c0cffff0000ffff00ffffff00ff000000ffffffffff0f0f0f00ffffffffffff00000f0f0f0f0f0f0c0c000000ffffffffffcccccccc00000000
  | 1, 11 => 0x3030f0f3333ffff00000000ccccccccf0f0f0f0cccccccccfcfcfcfcfcfcfcffffffffc00000000f0f0f0fff0f0f0ff000000f0000000f00f0f0f0f00000000
  | 1, 12 => 0xf3f3f3f3030303030000000000003333cccccccfcccccccfcccccccccccccc0000000000ffff000003030303fffffffffffffffffffff0f0fcfcf0f0cccc0000
  | 1, 13 => 0xffffffff000000ffffffffffc0c0c0c0aaaaaaafaaaaaaafffff0f0fffff0000ccccccccccccffff0c0c0c0cccccccccffffffffcfcfcfcffffffffffcfcf0f0
  | 1, 14 => 0xf0f0f0c000000000ffff0000ffff3333f0f00000ffffffffc0c0c0c0ffffffff0f0f0f000f0f0f000c0c0c0c0c0c0c0ccfcfcfcfcccccccc0c0c0c0c00000000
  | 1, 15 => 0xf0f0f0fcfcfcfcf0000ffff00000000f0f0f0c0f0f0f0c0ffff0f0f00000000ffffff00f0f0f000f0f0f0f0f0f0f000ffffffccccccccccccccccccc0c0c0c0
  | 2, 0 => 0xf0f0f0f0c0c00000303030303030303fffffcfcffffcccc0f0f0f0fffff0f0fffffffff0000f0f0f3f3f3f3f0f0f0f00f0f0f0fcccccccc0f0f00000f0f0000
  | 2, 1 => 0xfcfcfcfcffffffff00000000030303033030303030303030ffffff00ff0fff00cccccccccfcfcfcff0f0f0f0c0c00000ffffffff00000303fffffffcffffffcc
  | 2, 2 => 0xf0fffffffff00000000f0f0fffffff0ff00ff00ff00ffffff00cccccc00ffffffffcfcf0f0f0c0c0c0cfcfcfcfcffffffccffffffccffffffff0f0f0000
  | 2, 3 => 0x303000033333333333300000000ffffffffffffccccf0f0f0f0ffff0000f0f0f0f0f3f3f3f30f0f0f0f0f0f0fff0f0f0000ffff00000000000f0000000f
  | 2, 4 => 0xff0f0f0fff0f0f0fffffffff00ffffffff03030f0f03030f0f000000003f3f3f3fffffffff03030f0fffffccccffffffffff0fff00ff00ff00
  | 2, 5 => 0xcccccfcfccccffff0f0f0f0f3f3f3f3ffffffffff0f0f00000000000f3f3f3f30000000030303030fffffff0fff0fff0000000000f0f0f0f00000000fcfcf0f0
  | 2, 6 => 0xfffffff0ffffffff0c0c0c0c000000003030f0f00c0c0c0cffffffffffffcfcffffffffffffffffffffffff0fcfcf0f0fcfcf0f00000000000000f0f
  | 2, 7 => 0xfffff0f0f0f00000fffffffffffffcfcc0c0c0c0f0f0f0f000000033000000333333333330303030fcfcfcfcc0c0c0c00f0f0000000000000f0f0f0fffff0000
  | 2, 8 => 0xcfcfcfcf00000000fffffcfcfffffcfcffffcfcfffffcfcf00000f0f00000000ffffffffffffffcc000000000f0f0000f0f0f000f000f000000000000c0c0c0c
  | 2, 9 => 0xf0f0f0f0f0f0c0c0fffffcfcffff0000fffffcfcccccccccfcfcfcfcf0f0f0f0fffff0f0f0f0f0f0fffff0f0ccccc0c0ccccccccfcfcfcfc000000ff00000000
  | 2, 10 => 0xfcfcfcfcfcfccccccfcfcfcf0f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20001980802003
  | 4, 0, 0 => 0x106c340040102c300040c860000340105c2c00400008020030102c0a154038442813401048001040384402004010141210400814080340103c1c00406814080c40102c140940381408084038180a044
  | 4, 0, 1 => 0x10040a044010940204401004001040102c020040588c000340c8080200401060002440102c460040105c4400410880240040f810200340587c0803403844161e4038443a104010701c0040900020034
  | 5, 0, 0 => 0x102c7405022808360b1c81140e11058e06ea070889416365010d40a0408280816180281140e111a0cc08a020382c0a3251884460050228080a04080bd45c111681408a0702810202c50102c0a0415a81c2205020a940e11058a450a27038444c045
  | 5, 0, 1 => 0x1110160502282c86420200d4820b0281006a070882c0a405038440a360828087e0b028114041b0d01408a070882c7c0450882c1a050228080e0b028f540407058f008a07058e4760350101c08280828840e201c8114041b1c81020a07088e020375
  | 5, 0, 2 => 0x106c1605022808361f02041404070212020a020391c0810501130160414292c224a02811404070592408a0708814121050106c161f0228080e0b0212140e110290020a020382c8e0451282c240401a8081605090ed40e11058148ca45038800a045
  | 5, 0, 3 => 0x106c4a05022844600502091404070594408a0003844280440394016050228083805070114040b050109aa0205814084f501138160502281c0a3b0800d4040b028249aa21038800a0450106c0a0408281c22250587540a120204006a070882808105
  | 5, 0, 4 => 0x101c163b1429680e05020414040b2510808a021a82c0a3b50384416050aa844160a048bd40e590581408a0203954081050384416052c2808ae0b0901140e1105814aca020382caa0452a01c2e0502294c22520281140e110b8f864a000102c0a094
  | 5, 0, 5 => 0x1198160502281c22651404140e600281020a0732014081051081c0a0431a81c16051e80d40e110281020a62089840a04503810501001a81cc00b0281140e110581408a0708894be13503844165e14281c225d2e01146a050204006a020382c0a5b5
  | 5, 0, 6 => 0x105c0a2202286c16050200d40405020409aa1102810542f503844d805022930c00b0281140e110a0106ea0235814081050382c920401a81c16042400d40e0b2381006a07089a80a04505814243b01a8844005090114040705810d2a073401408675
  | 5, 0, 7 => 0x83e0408201c2205021d14041b1001408a02059cc0a04500008161f02206404010281140e11020a054a020c01408245038444a0b39280816051181140e111f010e2a1b028102003503844160538281c226f02811432023701408a0705814086d5
  | 5, 0, 8 => 0x108800a0417a8081612020dd4220a020405ea070882c8028501130f205022808f00b02811486050204006a1102824202f50102cee0502281c22043a84140407059d808a1105814802f50c8082e0504a81c220b021d540e11029c820a020590c0a3b5
  | 5, 0, 9 => 0x3844fa050228080e0b210114cc0b0281006a0003844161d43e01c0a0408281c2205021ed40e0b1d8a006a1702838080351081c400414280836041404140e110284c20a0b25108080350106c16041428d416051d80d442351001408a070882c0a7a5
  | 5, 0, 10 => 0x590c0a3b01a8440a04080bd404074001020a0b39814080350c808160504a8441605020bd404070281054a0210014084d5011fc160502282c0a230200d432070885008a0710014087e50882c0a1517a800220d028110d60b0281006a020390808105
  | 5, 0, 11 => 0x102c0a0443a81c226a020a14040b4301408a850884808105038440a38082808020502041404070581508a0708810501050102c020502281c22251c041416770281006a1135014082f5038441604142809060b0281140e114101408a190381408815
  | 5, 0, 12 => 0x3844160547281c84040800d4040705a3490a07059080803503844e4280828080e0b210ed432070885c3aa0205908240450882c087517a808c40b1c81140e11059c050a0702810208c503845168a0228080a040821d404860281020a890381408885
  | 5, 0, 13 => 0x29844160502281c225f098dd40e110585008a020382d200450382d000401a81c22131404140e110581452a0247814081050384416131428091e0b02811404071c81020a0231014081050c8083e04082808c40b028114220b0284c5ea190102c3e045
  | 5, 0, 14 => 0x5908240401a81c0a0408261432070882c3aa0705814089850125c16120228080e0b02a5940e114a81408a0708894280450125016050228080e0b0224d404073501408a1b4881408105038440a044928080e0502041436910581408a020382c0a045
  | 5, 0, 15 => 0x38e4081001a8840e20400114040b2190808a07089e44c04503844702808281c2201028114c40b0281006a020382d360450101c16391da81c22250081140e0b0281134a02058140899508810501017a81c16421d80d432110681408a02078141c045
  | 5, 1, 0 => 0x407058153ca07058152c03500008020502201c0a040800d53a110681408a02038147610503844160a04a808161f020414220d0281138a0202848081050382d200401a8080e0b0284d404250901020a020d81408885
  | 6, 0, 0 => 0xc81c2205022a593a0708810501060c81c2205022a194e1105814082f60001c1605020b14320203a980a0460101424043889183607088140810603a95480b02811832070885c64286038454605022899420708814087460c81c2e421d80d940070882c0a0460101c16050227d80e111a01408246
  | 6, 0, 1 => 0x38456405022bd9622e0885c0a046448080e0b0281180e110581408b062d01c2e05022bd8327c03814087160c8082e05022b980e1102810e2ad62d01c1620028119580708814087160c81cc80f0281180e1105814124d60c81c220f028118000708814082a5038442e05022ad9541102810202f6
  | 6, 0, 2 => 0x3844160a021358b40705814087160c82c94050200d9120203814081060384416050213d8040707814082465b81c22050204189c070882c0a0460c81c1605022d983207089480a0465a8080e0b028118000202810202f50102c860502091832023102c0a04655274224302811968075981408246
  | 6, 0, 3 => 0x5501c22041404197e070881408716038457c05022f594e070882c082860c8080e390204186a1102810e29f60d844160502271978070882c0a0460c81c0a0438aed800021a814081050101c2e05022e9832172501476036038457205022bd80e110e0141c0460c8080eb802811832020385c723b6
  | 6, 0, 4 => 0x384594c902091832110b8c00a046011882e050232198e020b814082f6108080e0b1c81180ea505814081065501c220b028e198c0708b140a0460101d880502091968020382c0a046038442e0b390a1832620b81408036618080e0b02811984c10385c720460381408710189180e1105814e4c06
  | 6, 0, 5 => 0x638086a170281180e640b81408af60c8084a170901180e110581408cd64e86c220b0281180e110b81408af65a0080e0502041800070882c0a36555214220b09011832022085c0a046000640e1113011400020381050105038444a0b0284d80e110b8d8502466601c22050232d832020390808716
  | 6, 0, 6 => 0x698080e050204180e6005814087160c81c22050234980e6405814087162d01c16050209183607088940a04603844f2170290180e1105814087160101c16050234580e110281020cd64e86c2205020418220b0d014082f60385c16420200d80e111a34008cf603b381e050209194e020385c0a046
  | 6, 0, 7 => 0x80e0b021214040b25014081060105c0a0e02091800020382c8e045038440a046b89180e6805814080360c809ac170281180e110281020716038445a05022bd98e020385c08286011880e0b02811800070882c0a0950cb542e050200d8221a02810202f66a0080e1702811800070882c0a405
  | 6, 0, 8 => 0x38444a8a02041800070882c1404503844b80438b7980e170581408b6603845ba050209180e111282db80461381c2204141c5822ca02810202f60101c165c028119b6020385c0a0460c81db40502365804620b82c0a0464281c220502041832070ba40080360102d66430281180e110581408d86
  | 6, 0, 9 => 0x699ac220b02811898110581408cd60882c860502271804070b81408ad60c808fe05021c5958020385c0a046708080e0b02811800020d82c0a04503845c005021c58000b02848080350c8089405023618320203814081060b82c94050200d80e110281020d860384416050237d80e110586808286
  | 6, 0, 10 => 0x1c16051d80d5a6350881408d860c80898ca0281180e1102a28081060c8080e177281180021038800a0450000836050204140e1105b700a046038441605022f5984020382dc8046310440a0438b8d80407058e4080366301c22050238994e022605c0a0460c81c22170297980e110d01050106
  | 6, 0, 11 => 0x384416eb02811832070886808ea6038458a1702811832076702c0a04603845b8050204180e116501050106108080e0502041804070581408cf60c8d42e420200d98e020385c8e0460883c0828178919d2070882c0a0467401c220b028118040705814088860384594e70281180e110581408e66
  | 6, 0, 12 => 0x3845ce0b028118320708bc408f060c81c5a050200d93a1121814081060101c1642028119de020382c0a0467701c220b0281180e111a01408af60c8080e1702bb58321102811b02f601014087117891832027605c0a0460382c0a040199d80407028102088603845c0050237d832070881464716
  | 6, 0, 13 => 0xc808c417020a180e1105814701060101c1e05022bd804073c814087160c81c22041436180407020a0e22460c809ec1702811832020bbd40a046538442e04140bd80e110781408ba6709ac220b0281180e1105815e80467701c2205020418043502810e22460101c1605023cd80e110281020f26
  | 6, 0, 14 => 0xc81c22051c361954020382c720460101df4050209198c111d014082466601c220f6801180e1105b4008cf67c8080e0b02811998070882df00462581c2205021c594e070883c0a04603844165f020dd90a110584808106038454605021c594e070881408a86038441e38140918040705bdc0a046
  | 6, 0, 15 => 0xc8440828080bd832071a014080360101c160502271942070881408d865393022050240180e1102811fe24608814081017bf980e110b81408e260ca142212023618040705bf40a0460101c0a040800d832020385c0a9e60c809f805021c5804fb0382c0a046000088605020414320202810e2876
  | 6, 1, 0 => 0xc84494050227180e110b81444046038440a04081358040f02848082466601c220b0281194e075281408716038440a048209180e6b0881408106038441605022ada06070882c0a0465381c22171c0a180e118102c082860c81c0a0438a31998070881409016088940a04080bd80ece0b82c0a046
  | 6, 1, 1 => 0x1680e050204140e1112810501065a008160509011832020b8600a046012740e05020418320708a28810660c81d4c050200d9d00708a8c0a0468281c2205020419980708814081060c8080e17028c984e070885c0a4060384546050209183207089b80a046038440a04082ad832ec0881409006
  | 6, 1, 2 => 0x383c0a040189180e1102810501065501c230a02811a12070885c0a046840080e0b0281183207058e4080360c81c22381404183207088040a046538082e05090118003505814080350384416050240180e110b814642465081c22050241d862070881408716000082e050701140e110c01408246
  | 6, 1, 3 => 0xc81c222602419832070885c7c0461a844a4050227d94e020382c0a0460c8080e17028f5832021282c2404603844170b0281180e110281021006038444a5f020dd8222d028105e2460c81d4a0f0281194e0708b7008f264e8d42205021c5800070882c3e0450c81c2e391d80d94e022501408716
  | 6, 1, 4 => 0x38441605022a1832070885c0a40603844160502439800073002c0a0450c81c84043880d80e11020a21a1060001c220b0281154ec6089280a0464e844160502135968070581408036639680e1702811800070887c081050001c16041400d4330c03814087164e9ac220b02811954020381408106
  | 6, 1, 5 => 0x6981c16050200d94e1102810e22f60001cc8050204154e070b8140803603844160520419832020b814243b60001c22050204140e110782c0a0460c808881702811832070885c0a096013040efa02811a20070882c0a0460c81c230f64811800070882cca2850c9042e050200d9d207088cc08716
  | 6, 1, 6 => 0xc808c405021c580e11058680837626044160502401832070885c140460384408286004183202079280a0464e81c2205020dd8320217014087160c8080e0b028ed80e112902c0a046613042e050901180e110781408106888080e050204180e1116810502460c8080a12020418620708b700a046
  | 6, 1, 7 => 0x8d60b028114361105814082f60c9280a043880d80007089a80a045698d42205022a180407058e408106038442e0502449984c10382c0a0462601c227902811832020d85c0a0460c81c0a0438ad980417028110e246538440a046c0bd80ea50b81408af610808160509011832025981408876
  | 6, 1, 8 => 0xc81c220b0299580e116282c0a0460c81c0a040800d8b40705814088c60c81e2a0502041805140382c0a0460c8080e39023618321102811502f60d8440a04080bd80407058680a0465381c2204141c5a26070881408716038441612020dd8000205814084d556318224a0281182234028105e246
  | 6, 1, 9 => 0x105c9405022bd8321129014082f60d81c220b020a1832020b814084f60102c404a02811842070581408036038442e050245d94e07088147071603844165c0233d94e070881050d86038440a0438c59804070d01408106560440a04388bd8220b028245e4d6038441605070118321107814082f6
  | 6, 1, 10 => 0xc86c2205024658040b25014087160c81c2204142a18b40702810e22460d81c220414041804076501408106011882e39020918220b050105e4d60c81d66050246180e111a01050246550441604140bd8220b028105e4f60101d2e0b028118040f028105e24661008164a0281194e850884808716
  | 6, 1, 11 => 0x882c0a0417b358320708c700a0460001c220b029c943207088700a0460c81c2252020a18320708c6c0a0460001c2205021d144e0708a28090660c8080e05024698040b02848080360382c84050200d9de0705814080365a0081605020bd98607089e5140460c81c220f020a180e1105b7008f26
  | 6, 1, 12 => 0x3844160502389832020381408d8603844167214301942070883c0a0460882c0a04388bd832850883c240460c81c228a020dda3a07088140810663044940502041804070581476036108080e2002811832070883c0a386538082e05020bd8040f1d014082460101c1e0414091832020581408fe6
  | 6, 1, 13 => 0xc81c2217029598220b02811b02f60384416050247d80e11058146d1e60c81c1605020b18000b21814080350102c94050209180e110b82c0a656088140810388bd80e110586808ea6039800a043889180e6402810e2246000441605048bd554070882c70286038440a0438af5968020382c08286
  | 6, 1, 14 => 0xc8080a04080bd80e1105810507160881408106c0bda42070882c0a046011882e05020918001105828082f5038440a046c091832079001408d86038444a8a02091968c703acc0a046038443404083a994e020385c082864e8448605021c58320708814082a60c81d9c05021c580e110581050cd6
  | 6, 1, 15 => 0xc808980502361800074882c0a0450384416051c1c5954020581424046038441604143618048f0b814082460c8082e4a21011832021a8140810653c300e05021c58220b6e014082f6108081605020bd80e11020a0207169101c221702811832021a85c0a3b6613042e05020bd82e4a0281006246
  | 6, 2, 0 => 0x38449405020418040712814081060384416050248d862070883c0a0460c8080e041404180e110281020376313382e0502091800070882c0a1350001d22050204140e11020a020d860105c1605023f980e116522808af6428441612021c5832020385c76286108086a0b0281193a070581408036
  | 6, 2, 1 => 0x5501c16050200d98c1105814088760c81c220b0290194e02038e4087165501e2a0b02811a4a070b81408c860882c0828080bd83202263700a046038454605024918fe070882c0a0460384416dc020a1842020382c0828603845a00438b3d832070885cbc2860384468050227d984c10385c08286
  | 6, 2, 2 => 0x588b82205021c5832070882c140460cad00e0502499804c1059280a046038440a040841980f1505814082c60882c940502271832020382c08486001f00e0b0281143211020a1b02f60c8080e0b23811832070b8147a036012740e200281180e1105814090660c81c220b0282580e113c81408106
  | 6, 2, 3 => 0xc80836050204180e110b814092860101c5a0502091832070b810900360885c0a04710bd80435058140803601304c41702811832070b91c080360c85c0a121d80d80e110581409126010d42e0502041a220705814080360c808360b028118040705814092760c82c0a120200d832020385c08696
  | 6, 2, 4 => 0x38440a0438cb18324c3005c0a046818441605020bd80e1105814092b6951680e0b02811800020382c840454e844940502041832070581476036038441605024a580e11058e0501060384416010281180e1102810211260c8082e0502135832020383c720460c84460050233583221038800a046
  | 6, 2, 5 => 0x38442e0b029018040705814087e603844168602811998070882c0a326038442e0414389832070885c0a7060384416050245da5a020382c0a0460c81c22381436182205020405e4d6038440a04084a580e1100814081060c81c72043880d968020590c0a046038445a050233d804070581050036
  | 6, 2, 6 => 0x5501c2205020a9984020382c720460106c0e0b0281180eca05814080360101c16201c8118040b02848081068801c2205021c580e11028102087603844d405024a580e1143014081060101c2e0b2381180e1105cbc0a046038440a046c2bd9980708b40092e60c8082e05118119980708c6da0046
  | 6, 2, 7 => 0x38457205022e98320221814081066181c220b7c011954021a82c0a0460001c22050237d6440708cc40a0460123c2e05022bd80407058e4087160c8080a12023618320203814767160106c0e0502041832070885c0a726038441605024c19c231089280a04669988220b028119540205814082f6
  | 6, 2, 8 => 0xc85c86050200d954020382c08286000440a04080bd664020382c0a046038444a0b02479842020590c0a0460382c0a040800d832110b814122f6038442e321409180f150581408106038458a050233598e020b9280a0460c8442e05200bd94e02260140871600044860502271400020382d00045
  | 6, 2, 9 => 0x6181c220b0281180e1105814263760001c2225058e1432076703c0a046229680e0b0281184e070882c0a0460c8442e0a020bd8046205814082460c81c0a046c00d80e110b81408ba64e84416050221d80e6407814082460c81c2205329c5804c1038b40a046038441e0502091832020b9dc0a046
  | 6, 2, 10 => 0x6981c220b028118361102810211960014c2217028116660708814081060c9680e05020418c41702810062460c81c2217029e9804071001408106038442e05024d580e110b814093466181c220502041800070881050105038440a048f0418361105814091969981c220b0281180407058800a046
  | 6, 2, 11 => 0x3101c220b0281180085088480810503844168a020dd82217028105f1760101c0a04081c5832070882c3e046038b8220b028119a60708814081060c81c22170284d8320708b740a0460001c22051c0415540708894be046038456405022b580e118e02c0a0460c8840eb302811804070581408716
  | 6, 2, 12 => 0x101c2e05024dd80e1102810e2e260c8080efa1c811804070281020d860c81c2e3b1400d8c40708814081060389416050200d8320708b29144060c81c221f0204180ece0b81408af60c81c16041400d8040b21814080360101c1605023618000205814088759b01c220b02811800070897c08375
  | 6, 2, 13 => 0xc81c22ca130119c20708814081060102c0a04080bd80e1102810202a60c8463605020bd91e0708814081060101c16b31c81180e110b810511767081c220b028118320732014081060c81c220502041804070581408d96038441605020a991e070882c0a0460c81c220b328a18000705814088c5
  | 6, 2, 14 => 0x881408d81789180e110b814ca2460001c220b390a140e119d02c0a0464e988220b028118040705810501060c81c231b020a1832020385c840465381c223402811832ec08814093966981c2205024e18320205814084d62d01c2e0502041832023582c0a0460c81c226a028118320202811b02f6
  | 6, 2, 15 => 0x38440a383889180e11020a1b02460882c0a041b8bd93a07088680a0460384416361447980e110b82cca286038441e05022bd800070590808035613040e17720118320203be80a0460c8080e04143618220b020a0e22f65500816430281180e1105814093b60c9ac2e050200d86a1116814089f6
  | 6, 3, 0 => 0xc81c22f1023c980e1116814081060c81c220502289832070882c0a7260c81c2205021d1832170288c0803642844240438891800023102c0a045038444a5f020418040705814093c60c8080e04241c58040759814081060101c2e0502389832070881409046011882e0414091832020391c08716
  | 6, 3, 1 => 0x38440828080dd83207028ece20360c82c86050200d8220b028120c2f60c8441605048bd8040705814086360101cae0b0281180e110581050376551680e0b0281180002038e408105038441638141c580e1102810209c61081c1620028118041b05814081064a01c220b028118320509010e2036
  | 6, 3, 2 => 0x5501cc80b028118040b02848087160384416041441980e1102cf408106038441e050701183207088942e386038440a0438c5d80e11058167a04603845e205020418040b10014240460c844160a020bd9980708b4008d76038441605022e99a6350881408cb64e81c22050204180e1105bc40a046
  | 6, 3, 3 => 0x102c860502041832020ba180a0460c8088605021c580e1112814089c66601c22d00204180002038140810503a941e050209180e0b10014080360c81c220b0284d804070b8f0082460c81d2205020419540708814081060c81d220b028118220b028105f2969f01c220b0281180e117381409066
  | 6, 3, 4 => 0x11880a043889180e1112868081060c81c2217380a18327c0382c0a0465381d4a1702811804070b91c082460001c221a023a940e111282c340469f81c220b0281194e021a8140871655008d60b0281180e1105810512965501c226a0281180e0b02810e203603c541605021c59540708b800a046
  | 6, 3, 5 => 0x38441605198118420705acc0a0460c8086a0f0281180e110d014081060101c2e050245d80e1112848081065a008164a02811832020b908240461a84416050227d832023105c720460382c0a0401b65832b41aacc0a04603846620502041804071c810e224603844161a0281184e070881408716
  | 6, 3, 6 => 0xc8080f1b028118040b10014082f60c81c2e420200d8040b59814240469b01c2205021c59861105814082f603845940b0243580e110587c081060c8081e3a0281182217028105eba6038440a1202041832027d014240460c8080e17210ed832070885ce428603845ba0b02811832020382c84046
  | 6, 3, 7 => 0x3844d40b02811832070881408df60101c1620020a18c41105814082f6698440a04080bd832023105c0a0466181c220b020a1832070885c0a8e60c81df4050200d80e110b81050ba60102c0a04388bd832020385d1a4860399016050204180e110581408106000440828080bd43207020a0e2036
  | 6, 3, 8 => 0x6981c2204140419c21105814082f60001c16390200d40007088e0501050001c2201028114321102810202f66601c220b2e0118040705810507160c808d605021c580e1105814094060c844860502271832020382d00046038444a0b7c0118040702811b024603845c0050204180e0b5981408036
  | 6, 3, 9 => 0x38444a05020418320708810501060c81c225d02811832070889416386038440af80204180e1105814094260c8080e17480118040705814083766994c221702811804073402c0a0460101df40b02811842020382d00046000084a0b090114040705908080363101c220b020a18332a03d040a046
  | 6, 3, 10 => 0x1e2a050204140e110b994502460102d6605020bd80e111282c08c0608810507117891804070581408676038440a04080bd832070897c083760ca14221202041832070881470106000080e0b028ed5547c0382c0a0460c81ca00f02811800020284808105038444a5f021c59c2070882c08286
  | 6, 3, 11 => 0x4e8440a04080bd80e1105810509c603a44160502041888070882c0a0464e84486050227180e111c0a0e22460006c2205024654040705acc0828608814081017a71a86020382c0a0460d81c221a0281180e1102811801060882c0a0417a71804070581409296038441604144ed800070281020035
  | 6, 3, 12 => 0x36070882c0a0460d81c221f0204183217210480803603844160502511836070882c3e046
  | 7, 0, 0 => 0x40b028105ea19038440a0438c19c04070b82c0a041238640e111282cbe047000640e110281150c192601c22ca02811dc2070885c1605023864040705acc0a0470006c0e110281020c19038442e0502041d98070885c0a0457bb0832020b814082f7539300e110b81408e19a281c221702811c0007088d00a04123001541105814082f6
  | 7, 0, 1 => 0xa32fc0e110b81408ec30c81c2217020a1c329d038459405023c740e110b81408247630442e4a0281048e190101c2e0502461c32026085c0a120238640e110b97008de769a740e110581408e005b81c220b02811954070883c0a041238640e111682c0a0476601c220b02810e2ec20c8086a1702811c0019038441e05023064041702810e22f7
  | 7, 0, 2 => 0x2a80e110581050c070882c0a0412379c00020383c0a04123000324c0881409006038442e05020a15ee19038442f4702811c32620885c0a0417b80032020382c72046000640e112901408c070885c16050233dc32070882c0a044e386404350b814087170c81c22e00b81408e00000086a0b0281140e1102810e22f123865d8070885c0a047
  | 7, 0, 3 => 0xc81c22052f81020ee1698d4221702811d98190101c160502381c6a1102810e22470c988221702811c6e110b814087117891da619088b40a0417bb0832020385c08287038440a0438891c6e31038442e050245dc324c038441605023aa8320708cc40a0470c81c2e050200e90e19013040e0b02811d86aa0384416050238640e175981408037
  | 7, 0, 4 => 0x660640e110b97008e070882c0a0438c01da6191a8445a05023b300e110b8d1a0047000640ea502810e2c197b01c221702811c00b40101c16050230640e110bd240a0476981c22250b81408e19038442ef502811c32020385c082838b80000020382c08285038444a0b028106ee190885cb805020bdc00cc038445a0502301c220b0281050717
  | 7, 0, 5 => 0x6601c220b0281048e0003844160502335832020385c840401b8000e110b81408af60c9880e110b81050e1903846041702811c329d038440a04083aa998070885da0047a301c22170581408ee10c8442e05020bdda6aa03844160502380032070b8e4080360384416056801020e19038440a0438ca5d54a7038442e050238640e11650d00a047
  | 7, 0, 6 => 0x38441e17028115ee07089e42e05021c5c32021a85c0a041238640e1102b4008d870001c23310281048c0708894f20b02811c0e110b8105071123b4c3207088b4082870c81db4170281006e00698080e0b02811a42070885c0a04123b30321102810e22f7618640e116522808e00538080e1702811832020385df405023b3032070b81408037
  | 7, 0, 7 => 0xc81c2217028c99ee0008b281605020bd9c219038442e04143ad18e020385c0a0470001c220502040e2c00188442e05020bd822ca3c85c0a0417b865f80708814087170001c22430281020c19038440a0438a1dc0e110581408107538640e110b970082870c81c22340581408e19038444a1702811c32110b814082f67b8000e110581408716
  | 7, 0, 8 => 0xc8082e4a0281006ecc0c81c2204141c5dc2aa038441605023b3032070882da0047000640e118501408c004281c22050204195419038440a04083800320708814092460001c220b02811b0c000c81c22dc023c980000038444a5f02286404073c85c0a047038442e2d0581408e00038444a0b4501194e1903844160502380032022501408716
  | 7, 0, 9 => 0x30982070b81408c0708b282e05022e9d98020385c16050238640e1102810e29f70006404070281020c19038442e041433dc00d31a8440a0438b01c220f02848082472601c22170581408e0708b281e0502091c32020385c0a0483381c220b0281048af70001c220502041b0c000c8080e17028ed8320708a8c2e05023aa8327c0385c0a047
  | 7, 0, 10 => 0xca740e111281408e070885c0a0483091c32020bacc0a0417b8640e110b994510d7000441605020405ecd31a8442e2d02811c32070885c30050238000e1102a28081066181c22ca0581408e000384416dc028118000708b28160414300042020382c0a046000c40e110b81050c190882c0a0417a1dc0e11651e42e0414381c22790b81408247
  | 7, 0, 11 => 0x6981c22ca0581408e19038442e0502301c00190881408d817b06404350bacc0a047698c40e110b81408ea7038442e0509011c32070885c08289db8000e110581408f265381c22ca0b81408e190885c5a05020bdd4e070885c0a330238000e110b8141c04600274220b2181408c000c81c2217029959541903a942e0502381c220f0581408247
  | 7, 0, 12 => 0xc8080e175981050e19038444a3402811e86190101c2e050238000e110581050106618640e1102810e2e9d03844160502271c32070882c34050238640e11028123c7170c81c22250584808e070885c680b02811c334a038442e0502386404070b814092975381c224a02810e2e1903846620b02811d3a07088b41605023801dc070882c0a046
  | 7, 0, 13 => 0xc8441e05020bc48e000c81c22051c1c583244038442e0502380032070881050d860c81c22171681050eaa0c8082e4a02811c320708b281605023b300e110b82da00470c8c40e110b81408e194e8442e05020bdc00070885e14050230000ea50b8140824661064040702810e2e1903844340502041d4e070885c1605023b180e116502c0a047
  | 7, 0, 14 => 0xc81c220f2501408e000882c0a0417bf983207170440a0438bb4d54350885c0a047000080e0b0281006c19038442e0502511c32b40101c2e3902380032020b81408fe6660442e05020bc48ee11881c221702811c320708814240408380000020590c0a0450c81c22ca0281020e194e8d4221702811c001942844240438b34c0e110581408107
  | 7, 0, 15 => 0xca740e110b81050e00038442e05023898321b038442e0502381c2217028110e2470c8442e34028105ee190101c0a0438b61c32c6038440a0438bb4c32070881408d87000444a0b028105ed360c81c2205021c5c3262038440a0438baa80e1105814be04700064220b020a05ec006301c22790281180e110781592041238442e0b028105e877
  | 7, 1, 0 => 0x384662170581408ecc038442e0414091da6190882c0a0417b8658c070881408d875f81c22ca0b81408ea70c8442e05020bdd549d0384416050238640e1107810502474281c2205021c448e1903a95481702811c00070882c0a0426b0640e112e01408717000082e4a0281048c00039ac220b02811832020385c0a044fb8640e1102811b0f07
  | 7, 1, 1 => 0x38442e05020913eed30c8d4220b02811c00070889416041430442e05020bc48af7000093a070581408c0003844160502465832070885c0a04583a9c0e1102b40087170c8080edc02810e2e190101c0a0438891c32070882c08288f38020a070882c0a0466998822170281048e006601c220b028119c219038440a0438b81c2205021c5b0247
  | 7, 1, 2 => 0xcaf00e110b81408e196301c22dc02811c0e1107814082f12381c220545010e2247038442e4a028115ee192d01c2e05021c5c00002d01c16050228000e1102810211960c81c2217028109ee19630441605020bde8c0708b281605023801980708814081060cad404070b81408f461881c221702811c32070885c68041438640e117002c0a047
  | 7, 1, 3 => 0xc40e1102810e2c070882c9405021c5d86190101c2e05023b4c0e111282c0a04703845947902810e2e070883c0a041238dd6e19038445a0502381c22dc02810e2247698640e110581050e000ca74224a028118334b038441605023a9c32070885c082870384594170581408e000c81c220b1c0a1832075285c160502381c230f0b81408247
  | 7, 1, 4 => 0x9b01c221702810e2e19038441e0568011c0e1102810e2f21238640e1107814092970c81c2217028119ae196301c220b020a1d5419428442e120238640e1105815f0047002a804070581408c00038440a041404180e110b810502457b81c22ca0b81408107550640e110b81470e00038441605024018320708cc546050238441e17028105e247
  | 7, 1, 5 => 0xc81c22b20281048e070883c2e0414091c0019038442e052030640417059280a0470c81cc01702810e2e19039902e05021c5c0000039901605022864b4070b814082470c8080e1702811a2e0708d30f21702811c0007089e42e0502329c0e110b814082f7038441e3a0281048e19038441605023f9c0e110b814091e1238000e1105810510d6
  | 7, 1, 6 => 0xcd340e110b81408e070885c160414479c00190101c2e0424334c3202038b40a04703844164a0281048e19038444a1745011c00070882c08286030014e1102810e22f60c8080eb302810e2e000001c220502041400070883c16050230640e1112814081070044404070581408c19011880e1702811c00190102c0a1202330804070b81408247
  | 7, 1, 7 => 0xc81c2205020405ee0003845948a020919c2190101c2e0502381c221702b4008af70006404071c810e2c190384416050238dc000003845c005022800321702848080363101c22170281048e00038444a176801183207088b40a0438b86404070b9700a0470c81c22050236272ed31a8442e0b02811d3a0708b281605023a7462070885c0a047
  | 7, 1, 8 => 0x29c0e11020a0e2ccc0c81c231b02811d98190101c0a0438b800320705814080360c81c2217028117af4e03844f21702811c32210101c2e05023b0832020385dc8047000640f150581408c190101c2e390200dc32070882c0a0486bb4c0e1116814082470c809820702810e2f4b038442e0b02811c324c0885c0a0466b81c220b0297c08107
  | 7, 1, 9 => 0x5501c22ca0581408e194e81c2205021c5d5431038442e05023a3c0e110b81408247698640e11a781408ee90c81c221702811dd019038442e05023b30320708814092e76601c2217028113ee19038d4220502041c32070885c0a0473380032070b814760360c8442e05020405ee070882c0ad0021c5c0e110b9700a0412381c23315185c0a047
  | 7, 1, 10 => 0x80eca0581408c191881c22ca02811c0e110b82c0a047f380004310385c0a0460c81c220b0281180e0203b28f21702811c320708bc40a0438b8640e118783c0a0470ca7422172181408e19038442eeb02811c3207089480a044fb800321107814082f60c9300e1102811b0ec61881c22ca02811d3a070882c0a04083aa80e110581424047
  | 7, 1, 11 => 0xc81c2204141c60cea76301c2205021c5c324c03845b805023b1862070882c0a04770864d6110b81408e1903845e20502361c32070885c08280838640e110b815e80470384564170281048e190101c2e05023cdc32020385c8405023bbc32020385c0a0470c81c222d0281048ecc038440a0438891da6a7038440a0438b8000e110b81409176
  | 7, 1, 12 => 0x4740e110581408c000101c160502041800c60882c9405023000320708c6c0a046660640e1168010e2ec2013040e1702811d78070883c0a04123a9c320708814087170ca1422170584808e0708814082838891c0e1105815a0041238653a1105814082f75501c220b0281020e000c81c220f020a195419038440a0438b8640e110b82c0a387
  | 7, 1, 13 => 0x3844f21702811c4e19088942e05020bdc32027d81c2e05023800220b02810e22f60c8080e171681408eaa0c8080e171c811c0e110b82c0a0486b8640e110bb4008cf70cbe404070b81408ed30c81c220f02811c0e110b82c0a0471bb4c32070881408a87550640e1102811b0e000001c22a30281168c070885c0a041238653a350882c0a047
  | 7, 1, 14 => 0x818640e110b81408e070883c0a0438891c320708c082e041438640e110b814084d70c86c0e110281020e196301c220f02811d54190882c0a0417ba740e111282c0a047698640e112901408e1903846a005021c5c329d03844160414381c6a110b814081070c8440a04388bd0ee190101c2efd02811c321b03844160502380032020381408d86
  | 7, 1, 15 => 0x38441e050236048e19038442f4f02811c0019010d416050230640e1198814087170c81c22250b81050e00038441604141c5832024e81c2e0502380004620b814082460cc140e110b81408eaa0384416057c011d0a070883c0a041238000e1102811b02460c81c220f2e01408e070885c5a0502091c620708b282e05023800320205814082f6
  | 7, 2, 0 => 0xc81c220519810e2ecc038442ed0021c5c32b40101c160502380004071282c0a0466981c220b02810e2e000c8080e0b020a1800070882c0a041bb0640e1102810e2d775381c221702810e2ecc0101c2e0502091c32b40105c0a1202381c220b0d014081075501c22250581408eaa0c81c220b020a1c32020383c0a04123800320708a2809066
  | 7, 2, 1 => 0x38442e059e81048ec6038441605021c5d4e190101c2e0502381c22172e01408af70c81c22178581408e1903844160502335d4e070885c0a046c3aa80e1105814082f70001c224a0281020c070882c0a1202041d4e85038442e0502380032350b814080366301c220b028119ae0708b28160502041d3a350885c16050238640e116501408717
  | 7, 2, 2 => 0xc81c2217028121ce1903844860502041dd0190384662050238640e1105814087175501c6a110581408e005081c230a02811832b40385c0a0401b81c22171a0140824769b300e111a01408e000c8440828388bd80007089e4160502300032070b810500360c81c23310281048e8f038442e05022bdc32070881424046c3b4c32020382c0a047
  | 7, 2, 3 => 0x698640e170281006e1903844160502361c0019038444a5f0230640e110b81050c070c81c222505a2808ea7038442e0502091c32116502c0a0417b8640e110785c0a0470c81c220502040e2e19013180e0b02811d8c0708b280a041238000e110581409066000640e110b99450ca72601c2205021c5c32070885c0a0454381c22790b81409067
  | 7, 2, 4 => 0x885c0a0417a1c48e004e844164a02811984196081c2e050238658c1102810e22f75381c221702811e4e6203844160502091c04070785c0a041238640e110281020d870c81c220414478e2e190101c2e0b1c811c0019038445a050230640e112905c0a047000086a170581408c194281c220502041d98070885da004123b4c321102810e22f7
  | 7, 2, 5 => 0x1d9c170281048c000882c0a04179359a61903844082838b81c220f0281048de70001c220b0281252c19a701c221702811c321105814081017b8669607088140871703844165c0281048e000c81c2238141c58320708815140408381c22ca1282c0a0475a0080e170581408e190384416dc02811c320708b28160414386442020382c0a047
  | 7, 2, 6 => 0x31862112501408cc20c8082e4a02811c00070882c0a047530442e05020bc489f70cb180e11020a0e2e0708cc42e0502091ddc190384416050238640e110b97008cf70c81c22057c010e2e19038441605023c9c0e110b814082456b81c22170581408cd70ca74220b2181408e19038440a0408091c325a0385c0a0446386405140385c0a047
  | 7, 2, 7 => 0x38442e0502041b0e190105c0a120200dc32070b9080a0401b81c22170581408d87004400e1102810e2c000c8080a12021c580e111285c168a023845941705814082f70001c220502041d4c0708894160502041c3207088940a0438b8640e1105810501076601c220f0281048eaa0c8442e04140bdc32110b814082f27b8000e110581408876
  | 7, 2, 8 => 0x384594170581050e19038440a0438b8dc320708d445a0502380022790b814082f60cb180e113c81408e190101c2e051d80dc32070882c0a046f3b314e070885c0a047038441605020405ee190101c16050200dc0e1105814be0438b80032020590c0a0460c8442e05020bd9ae070883c0a0414091c32020385c0a04083b4c6a110b81408717
  | 7, 2, 9 => 0xc81c2217028da3ce1903844160502135c000008814081017a8640e110c014087170cb180e11028120ce19039ac220b02811d5419038442e38143800320702810e20364e81c220b02810e2e19038440a046c0bdc32070885c0a0471381c6a110581408107038441e05020915ee070885c0a8a02041c32111282c0a0417b81c221705b700a047
  | 7, 2, 10 => 0x698d422170281048ec303844f21702811c0007089e42e04143064049d0382c0a0470c81c220b0281232ea7038442e0502401c330503844160502381c2217020a23c2470001c22170281174c070885cb80412379c00004e8448605022bb80e110b82c0a0475381c22170281050e19038442e0414335c32110b81408d817b8000e110781408246
  | 7, 2, 11 => 0xc81c2217020a1b0e110b9700a0417891e96070885c0a04123800000708810501055501c220b02810e2e620885c0a041238dc00192d01c16050230640e110281021197000080e0b1001408c27038442e0502419d4e070885c0a0457baa80e110590c0a0470030c0e110581408c620885c0a0417891c32070889416041438000e1105814091e6
  | 7, 2, 12 => 0xc81c2205020a020ecc0384416050233dc32850885c240438b80000850882c24045038440a043889252e190101c4a1702811c00020382c0a0438b3300e110b970082470034c0e110581408c19038442e05020ddc32070885c0a3838b80000070882c0a385038442ef50281048eaa4281c220b02811da607089e42e05023aa832020b81424047
  | 7, 2, 13 => 0xd81c220b0281020e000c81cc80b0281180e110b97008281238640e113c85c0a0475501c220b02a2808eb15381c221702811c00620384416050230000e11651e5140460c8442e0b020a05eec603844f21702811e3a190384468050238640e110b814092370034c0e110281020c62038442e0414091c0019089280a0466b2a832020382c0a047
  | 7, 2, 14 => 0xcc440e170281006e195a8080e05021c5c0e116505c0a0457b800320708b800a0461881c2217028119ae002d01c2e0b02811942070885c0a045eb800320202810e22f60c81c220b020a180e007081c220b0281180019038440a040830640e110b814090670cc4404070581408eaa0c8440a04388bdd54190385c0a0401b8658c110b81408877
  | 7, 2, 15 => 0xc81c2217028122ef2d0c8080e1702811c32020385c082801bb180e110b81409177818642217028105ee19038442e05024adc332a2d01c2e050238642217028105e4d7000640407020a0e2c000c8080e1721011832070885c0a0494b81c220b0284808717000440a04388bc48c005f81c2217028119541903844082838b8640e110b82c70287
  | 7, 3, 0 => 0x4281c220b0281020e00038444a0b2f81194e071a8440a0438baa80e6b0882c0a047000080e0b5981408c070882c0a04081c5c32020b82c0a120238000e110781408af60384416430281020e19038442e8602811d9819038442e05193c75a6070882c0a0470001c2204141c448cd30c8080e05021c5e0a9d038441605023800320203be80a046
  | 7, 3, 1 => 0xc81c2e0b0281006e1903c542e0b02811cc4070881408711238650a070881408d870c8080e171c810e2e00000080e0b1c811400070882c0a044e3064040705814081070c81c22170281260e070882c0a0408361da619310442e05023aa832020b814082f76981c2205021c448ecc03844680b02811c0007088b4160502306404c60381408717
  | 7, 3, 2 => 0x618640e110b81408e07088941605021c5c32070883c74050238640e110581050717770640e1102810e2e270c81c221702811c32023105c0a041238640e1102811b0247002740e110281020caa0c8080e17020a1c32071a8441e05023cc832020385c0a0475501c220b0281050e00038440a5f020418321105814087117bb0c32070885df0047
  | 7, 3, 3 => 0x4070281020a070882c0a04388bdc0e350885c0a0457bc740e110b82c0a047003300e1105b4008c070885c0a0471abdc3202038941605023801540708814081060c81c220b028106ee000101cf21702811832070881408d8793864220b028105e2475e01c22170281048e190101c2e2002811d5407089e42e05023864040702810e2f37
  | 7, 3, 4 => 0x708640e110b81408e070885c0a046c091c32020385c0a046cb864041705814082f70c81cd61102810e2e004e81c222502811800190385c0a04463008c4070b814082470c8098c075981408e19038440a0438b79c32070882c082812386404070b81408d876601c22ca0581408e190101c0a043880dd9831038442e0502381c220f02b4008247
  | 7, 3, 5 => 0xc81c22170281276eee038442e0502091d54190101c0a0438b8000e110284808106038461e0f0281048e070882c0a0414041c321105814082f26b8640e1105814092970c8080e170581050e0003844340502041800070882c340502301c220b02810211970001c22250584808c0003846620b02811832020385d6639023a9c0e110b815a0047
  | 7, 3, 6 => 0xc8080e170281278e000101c0a0438891a0a07088941605023a9c0e116e014087170cc44040702810e2e00698441605020bd83207088942e5f023aa80e1102810e2247000640e6402810e2c19038440a04083a9c0e110b82c0a0483380032070b908080360c81c220b02811d4e009b01c2205021c5832110b810507117b800001105810502f5
  | 7, 3, 7 => 0xc8082e0509010e2e0000008160509011432020382c4005023b0c32070882c0a04703844164302810e2e19038442e05022e9c00194e84486050230000e1105815f0046000642205020405ec194e81c221702811c00d30384416041430640e110b8e050717000000e11058e050a19038442e0502271c000708b80160502300032023105c0a046
  | 7, 3, 8 => 0xcb180e110581408ee16981c220b02811da619038440a0408386404170590c0a047000650a110584808c0708814240438891da6190384416050238658c112501408cd7000640e110581470c190885c0a0417ca5e7c19038442e05023aa832073205c0a0470001c22250281020cd36301c220b02811c00190384408280832140e110581408717
  | 7, 3, 9 => 0xc8d42217028113ee19038442e1a02811c3207088942e120238000e110581408c060c8080e0b0281048eaa038441605024a5c0e110281020711238658c07088140810755064046b0b81408e1903845948a02419c32070885c082894b8640e1702810e2037000000e0b0281006a070882c0a0438891c000003c5416050228000e1102810202f6
  | 7, 3, 10 => 0x4e81c220b020a1832073205c160502380036070882c0a046618642217028105ee1903845941702435d98190384468d00238013a1105814082f6
  | 8, 0, 0 => 0xe110581408716000640e110b81408fe7000000e110590c0a046000000e110b81408af6550640e110b9280a048000640e1102b4008717000653a070882c0a0470034c32070885c082870006696070885c0a0470000032070885c70286000640e1105814be0470034c32350885c0a047000640e110b810511e70000032070883c0a0460034c32110b814082f7000640e110b81408107
  | 8, 0, 1 => 0xc81c221702810e2248000640e110b814090d70c81c221702a2808718000000e11058151404670b4c32070885c0a0480000032c6089280a0460028432070885c0a0470000032020382c0a0460001c221725014082470c81c221702810e2d88698658c070885c0a0480ca140e110b81408718000010a070882c0a0460000032020b81424046002a832070882c0a047000640e111285c0a047
  | 8, 0, 2 => 0xcd198c070885c0a048000640e110581424047000640e116502c0a0470001c221702b40082470006462070885c0a0470c81c2217059280a0480c81c22ca3c85c0a0480031862070885c0a0470c81c221702a280824800000320708810507160c81c221702810e2f28550640e110b815a0048550640e110b8140929800000321102810e22f60000032070b814080360c81c22176e01408718
  | 8, 0, 3 => 0xe1105814082860c81c221705815a00480001c22ca0b82c0a04761aa832070885c0a048002a832070885c082870000032021a85c0a046660640e110b814087180000198070882c0a0460000032020b814082f6000640e110581408107002a832110b814082f7000658c070881408717698640e110b8b40a048000640e116505d140470c81c22ca0b814090680034c32070881408717
  | 8, 0, 4 => 0x1880e110b81408247000640e1105814082f770aa832070885c0a048000640e110b81408d870006422ca0b814082f70000000070881408105000640e111282c0a047000000e113c85c0a0460034c32020385c0a047660640e110b81408248000640e110b81408cd769aa832070885c0a0480c81c221702810e30080006568020385c0a0470000032020385c082860c81c22170281050718
  | 8, 0, 5 => 0x6404070b8140803700000320203814087160029c32070881408717698640e110b82c0a048002a8320708814087170cb180e116505c0a048000640e110b82c08287003b832070885c0a047698640e116505c0a0480c81c220f0b814082480001c22172e01408247618640e116505c0a048000640e110bb700a047000640e116505c08287000640e350882c0a04700064221705814082f7
  | 8, 0, 6 => 0x650a070882c0a0470000032073205c0a046000640e110581408717000640e110590c0a047002a832020385c0a047000640e110284808717000640e1165014087170c81c22172501408718000000e11059280a0460029c0e110b8140871700000325a0385c0a0460cd180e116505c0a048000000e1102810e22460034d98070885c0a047000642217028105efe70001c6a110b82c0a047
  | 8, 0, 7 => 0x47432070885c0a0470006404070b82c0a0470001c22ca0b81408247550640e110b82c0a0480006404076505c0a047550640e110b81424048550640e116505c0a0480ca740e110b82c0a048000640e110581408247000640e1105815140470c81c221705814be048003303207088d00a047000003207088b40a0460c81c22172501408248000640e110785c0a0470006622020385c0a047
  | 8, 0, 8 => 0xcb180e110b81408cd80000198070885da0046698640e110b8140871800001a6070882c0a046000640e1105814082870c81c221705814240480c81c22ca0b82c0a04800000320708cc40a046000640e110b810507170000000070882c08285550640e110b815f0048000000e11078140824600064221702810e22f700000001105814082f50001c22170581514047000640e1102810e22f7
  | 8, 0, 9 => 0x640e1102810e2247000000e1105814be046000640e1102810e2d870c81c221705814082f8000650a0708814087170c81c22250b82c0a048000640e110b814092970001c6a110b814082470c9880e110b814082480001c22170281048e370000032070881408106000640e110b814090670c81c22170581408108000640e113c85c0a0470cb180e110b81408718550640e110b814082f8
  | 8, 0, 10 => 0xc81c22170590c0a048000640e1102810507170c81c22170284808718000000e1105814240460038432070885c0a04700064c4070885c0a0470000032850885c240460006404070b814087170000000020382c0a0450000032070885c0a386550650a070885c0a048550640e110b814087180000154070882c0a0460030c32070885c0a047000640e1102810e2f27000013a070882c0a046
  | 8, 0, 11 => 0x660640e116505c0a048000658c070882c0a0470c81c221702810e22f8000000e1105814082f60034c32070882c0a047000000e111282c0a0460000032070882c08286550640e110b81408288000653a070885c0a04700000321105814082f60000032020385c72046550640e6b0885c0a0480006404070bacc0a047000000e1105814081060ca140e110b82c0a0480c81c22170581408718
  | 8, 0, 12 => 0x32110b810502f60c81c22170581408288
  | 9, 0, 0 => 0xc81c22170284808e000c8080e170281195419038442e0502380032070881408716698640e110b81408e000c81c2217020a1800190885c0a0417b00032070882c0a0460c81c22170281050ecc0c81c221702811c32070885c0a8a0238650a070885c0a0470c81c221702810e2e000001c220b02811432071a8442e050238640e110b814082f7
  | 9, 0, 1 => 0x640e110b82c0a047
  | 10, 0, 0 => 0x32070885c0a046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff800249ffe0092ab0c200000000000000e38e387811458bc0c06186d91c32c998e0c00003fc92000032403ffff00db7ffff36ffffffc036dffffcdbfc0000c100000008000
  | 0, 1 => 0xc3083fc93fffffffff8e2000807ffff36ffc30fc0124001fc49540fc0ffb681f80edaac3083fc920000324038e38ffe4c5162f9301861bfcf2cb2673c30f3dffffffffffffff
  | 0, 2 => 0xc3083fc93e79f3ff030c20000079e7c36c0e79e4030d34d98c3cf7de7e13b3ae9dc6cf1c71f647ceba763b3f8e200080451002020fc0fc0125f81fc4954f3df00db7ffff36ff
  | 0, 3 => 0xe38e0030114588c0c3ffff20fb7ffff76ff000037c120000224038e20ffa4fffffffffffffc036dffffcdbffffffe1fb7fffff6ffffffffffe000032403ffff00db47183203f
  | 0, 4 => 0xffffffffe08207243f7de7e13b430e1f00fe38e3ff931458be4c0000000007ffff36ffe3883fe9314403a4838e2000807df7c36e0ffffffffffffffffff0c200000000000000
  | 0, 5 => 0x7ffdb6001ff6d57ffe0009206180002ac3083fc93e7803b60003c0ffb681f80edaa0007ffdb6001ff6d54f3df00db79e7c36c0e79e4838d34d99c3cc71c71e1fbae9d0fcf
  | 0, 6 => 0x1c71c006ceba741b3c71c7df1fb2c998f0cfff8002480000000030c20ff24c1060f900e38e387801040b00c06186d91c3ae9d8ecffff83feda0000324030c3f004979e032495
  | 0, 7 => 0xfff83fedbffe03b6ab8e38e1e03ae9dc6cf1861bfcf2cb2673c338e3800c04516230301861bfcf2cb2673c330c2000007ff8024aae38e0030114588c0c071c7df1fbae9d8fcf
  | 0, 8 => 0xe38e387811458bc0c06187d91d32c9d8e4dffffffffff81ff6d57ffe000927ff8324bfc308000000000000038e38ffe4c5162f930fff83fedbffe03b6a871c7d91f32c998e0f
  | 0, 9 => 0x7ffdb6001f36d03ffe7009b7ff9d26ef00003fc92000032403ffff00db7ff8324bffff83feda1860324ab0c20000079e002480e38e3ff931458be4c071c7001b3ae9d06cf
  | 0, 10 => 0xe38e0030114588c0c06186d91c32c998e0fe38e0030114588c0c3ffff00db000000000fff800248001fc49570c20ff24f9e7fffd5e38e387811458bc0c3fc3f00497ffff36ff
  | 0, 11 => 0xc308384800000300039e7920e3451627033c3083fc92eba773f3f8e38e1e07fffff6ff1861b6470cb2663833ffff00db7e07f1255fc0fc0125f87fc49ff8e3820e04d36670f3
  | 0, 12 => 0x3fc92000032403ffe0ffb6fff80edaa1861b7c72eba763f33fe3f00c97f17f32753cf7ffffffffffffffffe000927ffff36ffc3083fc92001ff6d57f3ff00db7e1ff127f
  | 0, 13 => 0xc3083fc920000f2457ffff00db00000000003f03feda0000324038e20ffa484100c920fff800249e780092030c20ff2486183c93f1c71c787eeba743f3f0c20ff2480000c900
  | 0, 14 => 0xc3083fc93e7803b6038e38e1e045162f0301c71c006ceba741b3cf3df00db3efff16ffc3083fc920000324006186df1cb2c998f0c3cf7c036c1860c00fc71c7df1fbae9d8fcc
  | 0, 15 => 0xffffc036c1860c00fc00000000000000000c3083fc921040b24c3ffff00db7fe7f36d53cf7c036dffff0dba86187d91d32c998e0de38e3ff92000032403ffe000927ff8024aa
  | 1, 0 => 0x3fc92001f36d030c20000079e7c36c0fffe387c9fff8bd2e86186d91c32c998e0cfff800249ffe0092ab0c20ff2482081c90f3cf7ffffe1860f24ff8e38e1e045162f030
  | 1, 1 => 0xfff800249ffff0dba86186d91c3ae9d8ecc1c71f647ceba763b3c0000ff2481f80edaae38e3ff921040b24c30c20e12041060f000ffffc036dffffcdbfcf3df00db7ffff36ff
  | 1, 2 => 0xe38e387811458bc0c06186ff3cb2c99cf0cc3083fc921860324abffe7009b7ff8124af1c71c787eeba743f3cf3df00db7df7e36f0fcffc036dffffcdbff8e38ffe4c5162f930
  | 1, 3 => 0x1fc49546186df1cb2c998f0cfff83fedbffe03b6a8001f00490007f1255e38e387811458bc0c00000ff2480180c92a0007ffdb6001ff6d540c00ff2480000c900
  | 1, 4 => 0xffffffffe1860f24ff0c20ff2480000c900ff0fc0125ff9fcdb57fc3f0049000000000e3883fe9200003240071df005b7ffff36fffffffffff14403a483ffffffffb8e1ccfc0
  | 1, 5 => 0x1e79f0db00001fff6d8007fdb55000000001ffff0dbabffffffff80003c9153cf000249ffff0dbabfffffffff9e7cffc03cf7c036c1867c09fcf3df00db06180002a
  | 1, 6 => 0xfffffffffe7803b60003c0ffb680180c92affffc036dffffcdbfffffffffffffffffffc30800001e79f0db030c20ff24ffffcffeafffffffffffe0fb6fc00000000061ff127f
  | 1, 7 => 0xfffe3ffda0000324030c20ff24fbeffffdf000000000ebbfc5b7fffe0ffb6fffffffff03003fc9207803b600000000007df7e36f0c3083fc93f7dfbffc30c20ff24f9e7cffc0
  | 1, 8 => 0xffffffffe000032403ffe0ffb6ffffcffeac30fffdb60000f24570c20ff24fffffffffffffffffff7dfbffc3fffffffffffffffffffffc036c00000000000001e04800000900
  | 1, 9 => 0xeba741b3ff03f00497ffff36ff0007c01240000c0057ffffffffc5162f9303cf7c036c187fc49ff8e38ffe4fdf7efff0c308384811458bc0c0000000007ffff36ff
  | 1, 10 => 0x3cf7c036c1040800c3ffe000927ff8024aafff83feda000032403ffffffff86183c93ffffffffffffe03b6a8f3df00db06182003a00003fc93fffffffff8e38e1e000000c000
  | 1, 11 => 0x1c77c016cebbfc5b7c00000000451623030c3083fc931458be4c3ffffe1fb471e3f03fffffffffe0000324030c20ff24f9e7cffc000003fc92000032400f3df00db000000000
  | 1, 12 => 0xdf79ffcfe08207243c000000000001d0245e38e387811458bc0c38e38e1e045162f030000000001ffe0092a871c7001b7ffff36fffffffffffffff3ffab8e20ffa4c5100e920
  | 1, 13 => 0xffffffffe000032403ffffffffc1060f9001861b6470cb2663833ffff00db7ff8024aae38e38781145ffc9d4821800c0451623030fffffffff1c78fe4fffffffffffdf7cffe0
  | 1, 14 => 0xc30838480000030003ffe000927ff9d26efc30800001ffffcdbff0c20e1207fffff6ff3cf7c036c1860c00fc821800c0041020030fffff87ed1458bc0c0821800c0000000000
  | 1, 15 => 0x3cf7c036d1c78cc0fc001fff6d80000c900c30838481e79f3db03ffff00db000000000ffffc036de79f0db030c20ff24f9e7cffc0fffff87ed1458bc0c38e38e1e041060f000
  | 2, 0 => 0x3cf7c036c10400008071c7001b02081000ffffe3ffdbfff8bf6e8f3df00db7ff8324bfffffffffe001f36d037de7ff3ff9e7cffc03cf7c036d14588c0c0f3c0009206180002a
  | 2, 1 => 0xe38e3ff93ffffffffc0000000002081000f000007812e38703f03ffff00db7e1ff127fe38e387811c78fc0ff0c20ff24c1000e900ffffffffe000072417fffffffffffffffff
  | 2, 2 => 0x7c0125ffffcdbfc0000000079e7f36d5ff0fc0125f81fc4957ffff00db451623030fffffffff1c60fa4fc821800c07df7e36f0fffff87edfffffdbffffffffff86180c92a
  | 2, 3 => 0x1c002400074091471c71e1f800000900ffffffffffff8bf6eb0c20ff24fff80edaac3083fc93efbf7ff3cf3df00db06183003f3cf000249ffe0092a800000000000000000
  | 2, 4 => 0xf3dfffff86183c93fffffc036dffffcdbfc71df005b02083001f000000000fbe7c1bffffffffff82083c91ffffe387c9fffffdbfff3ff00db7e07f1255
  | 2, 5 => 0xe38ff87a5145ffc9d4f3df00db3ef9f06fffffffffffe79f3ff00000000007befd36cf000000000e38701b03ffffffffffe7fffd50000000001860c00fc000000007df7c36e0
  | 2, 6 => 0x1ffffcdbffffffffff84102c930000000000e39f05b00821800c07ffff36fffffff87edfffffdbfffffffffffffffffffe3883fe93f7df3ff8000000000000030015
  | 2, 7 => 0xfff83fedbe7803b603ffffffffffffefffac30838481e79f3db0000001e048000009001c71c787ee38703f038e38ffe4c1060f9003cf000248000000000f3df00db7ff8024aa
  | 2, 8 => 0xfffff87ec000030003fff8fff6ffffefffafffff87edfff8fd2fc001f0049000000000fffffffffffffffffc0000000006180002ac30800001e01f0490000000000041020030
  | 2, 9 => 0xc3083fc93e7983f603fff8fff6fff80edaafffe3ffdb1458be4c38e38ffe4f9e7cffc0fff83fedbe79f3ff03ffe0ffb6c5160f920e38e38781f7dfbdbc00000ff2480000c900
  | 2, 10 => 0xe38e3ff93f7d8bf6c3ffffe1fb06183c03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff025001ffe0000035d75ffffa8a54ffffaaaeb87815d7afc0c2eb8ed91c77dbb8e0c0000007fe00003fffffffffe007ffff0000aaa2a07ff5d6affffeaa8ac100575ab8000
  | 0, 1 => 0xd75d7f801ffffffffeaa808000575abffffd752a57fea28affffc0fc095ff81f80ffffd75d7f800a29500002aabfebe0575fff030baeffec71df7fe3830a28a0000575ab0000
  | 0, 2 => 0xd75d7f801e79f3ff020800800051428ffc045100138e20801c7ce0830e01f800400fcfbae3b647fdf6ee3f3eaa808000575800000fc0fda801f81fc0000a28a01ffd75abffff
  | 0, 3 => 0xaaa2a07815d6afc0c0003020ff800407ffffff3f7c01ffefe0003fff5fe007fffffffffff2a57ffffeaffffeaabae1ffd75ebffffffffffffea29500002aa8a81ffd7583003f
  | 0, 4 => 0xffffffffea2950003e0830e01fd1468f00ffffffff81fffffc0c000000000575abffffaaa0207ff5d603fffeaa808000575a8ffc0ffffff801ffffc00035d75fe0028a540000
  | 0, 5 => 0xfdaffe001ffffffffc094002eb800000d75d7f801e79500000028001ff81580ffff000fdaffe001fc0000a28a01ffd1428ffc0000c0838e00101c7cd55451e1fa8a140fcf
  | 0, 6 => 0x7e000003f3fffcfdf1ffffbf8e0cfff025000a280000035d75fe0079e7cf000aaaeb87801870c00c2eb8ed91c77dbb8fcffffd7f800a295000035d4a95fff9e03003f
  | 0, 7 => 0xfff025001ffe03ff02aabae1e0000400fcfbae3b6471df6efff32aabae000575ebf030bae3b67ffdf6efffff5d4094007ff800000aaaeb80015d7ac0003ffcfdf1ffffbf8fcf
  | 0, 8 => 0xaaaeb80015d7afc002eb8ed91ff7dbb8fcfffffff801fa9fc0003ffc094007ff83003fd75025000a28000002aabae1ffd75ebfffffff0257ffffe000002eb8ed91ff7dbb8e0f
  | 0, 9 => 0xfdaffe001f3ff03ffc0941ffff800fcf000d5a800001500003ffca95fffff83003ffffd7f800baf5000035d40940079e000000aaaeb87815d7afc0c155451e0028a140000
  | 0, 10 => 0xffffff801ffffc0002eb8ed91c77dbb8e0faaaeb87815d7afc0c3fffffe0028a54fffffff025000a28afffff5d75fe0079e7fffffaaaeb87815d7afc003fd7ffe007ffff0000
  | 0, 11 => 0x820c38000001000000003020e3800407033d75d7f800a29503f3eaabae1e0575ebffffbae3b6471df6effffffffffe007ea7f0000fc0fda801f87fc0000003020e00004071f3
  | 0, 12 => 0x3ffc094007ff800000fff3f7c71ffefe3f33fabfea007f5ff000028a2807ff5d6afffffffc094007ffabffffd75d7f800a29fffffff2bf6a007e1ff0000
  | 0, 13 => 0xd75d7f800a295c00feaa8a81ff80000000003f0257fe02803fffffff5fe002ebd40000fff025001e780000035d75fe002ebd7003f555147800a28503f035d75ffffa8a54ffff
  | 0, 14 => 0xd750257ffe7803fffeaabae1e0575ebffff55500507ea28003f3ca28a01ff861abffffd750257fea2803ffffffcfdf1c7ffbf8e0c28a2807fe1860c00ffffcfdf1ffffbf8fcc
  | 0, 15 => 0xfff2a57febae0c00fc000001ff80000ffffd75d7f800baf5c00c3fffffe007fe7f000028a2807ff5d6a3ff02eb8ed91ff7dbb8e0ffffffff80a29500003ffc095fffff80003f
  | 1, 0 => 0xd5a800001f3ff035d40940079e28ffc0fffebd781fffafc0c2eb8ed9fff7dbbfffffff0257ffffe03ffff5d75fe0028a54000f28a2800001860fff02aabae000575eb0000
  | 1, 1 => 0xfff025001ffea3ff02eb8ed91c77dbb8fccfff3f7c71ffefe3830000001ff81580fffffffffff80baf5c00c20830e00051468f000fffffffffffffffffca28a0000575ab0000
  | 1, 2 => 0xfffffff81fffffc0c2eb8ed91c77dbb8e0cd75d7f800baf500003ffc0941ffff80000f555147800a28500000a28a01ffd75abfff0fcafda801fd7fc0002aabae1ffd75ebf030
  | 1, 3 => 0xaffffeeb8ed91ff7dbb8fcffffd7f801fff500000000a01ff8002bffffaaaeb87ff5d7affffc000001ff80180ffff000fda800001fc00000d4095ff80a00ffff
  | 1, 4 => 0xffffffffebaf5c00ff5d75fe0028a54ffc0ff5fff801ff9fc0003fd7ffe0028a540000fffd7f800a29500000000a01ffd75abffffffffffffffff500003ffffffffa8a540fc0
  | 1, 5 => 0x1450a3ff00003f6a000007fffc00000000015d6a3ff03ffffffffa8a57003f28a0000015d6a3ff03fffffffff9e7cffc028a2807fe1860c3ffca28a01ff861800000
  | 1, 6 => 0xfffffffffe79500000028001ff80180fffffffffffffffffc00fffffffe007ffffffc0d75d7f801e79f000035d75fe007fffcffc0ffffffffffff5c00fc00000000061abffff
  | 1, 7 => 0xfffffff80a295000035d75fe0079e7fffff000000000000affffffff5fe007ffffffff0350257fe07803fffc00000000575abfff0d75d7f801fffffffc35d75fe0079e7cffff
  | 1, 8 => 0xffffff800a29500003fff5fe007fffcffc0d75fffffea295c00ff5d75fe007ffffffc0ffffffffffffffffc3fffffffffffff0000ffffff800a2950000155451e0028a140000
  | 1, 9 => 0x3f3ff03f6a007f5ff00000002807fe0000c00ffffffffffffffff03028a2807fe186afffffffffffe07fffffff0820c380015d7afc0c000000000575ab0000
  | 1, 10 => 0x28a2807fe1860c00c3ffc094007ff80fffffff0257fea2803ffffffffffffaebd70000ffffffffffff500000a28a01ff8618300300000007ff5d6affffeaabae1e0000400000
  | 1, 11 => 0x2807fe000affffc00000000575abf030d75d7f801fffffc0c2aabae1ffd75ebf03ffffffff80a295000035d75fffff9e7cffff00000000000003ff00a28a01ff800000000
  | 1, 12 => 0xd75d7f87ea2950003c00000000000000fcfaaaeb87ff5d7afc0feaabae1e0575eb00000000000015d60000000000001fd75abfffffffffffffffff3ff03fff5fe007ffd40000
  | 1, 13 => 0xffffffffea2953fffffffffffff9e7cf000bae3b67ffdf6ee38ffffca95fffff800000aaaeb87815d7affffca28a01e0575abf030ffffffffffffffc0ffffffffffffffcffc0
  | 1, 14 => 0xd75d7f800a29500003ffc094007ff800fcfd75025001ffeaffffe0830e000575ebffff28a2800001860c0000a28a01e0061830030aaaeb87ff5d7afc0c0a28a01e0000000000
  | 1, 15 => 0x28a2807ff5d6afc0fc003f6bff800540000d75d7f801e79f3c003ffca95ffa8a000000ffffff801e79f000035d75fe0079e7c0000fffffff81fffffc0c2aabae1e051468f000
  | 2, 0 => 0x28a2807fe1860000000000001f80000000ffffffff81fffffc0c0a28a01ffd7583003fffffffffea29f3ff035d75fe1ff9e7cffc028a2807ff5d6afc0c0a2800000061800000
  | 2, 1 => 0xfffffff81ffffffffc0000000000000000f555147800a28503f03fffffe007ebff0000aaaeb87815d7afc0ff5d75fe0079e540000ffffffffea2950003fffffffe07fffff030
  | 2, 2 => 0x2807ff5d6affffc000000005142bffffff5fff801fa9fc0003fffffe007ffff0000ffffffffffff5c00fca28a01e0575abfff0fffffff81fffffc0c3ffffffffaebd40000
  | 2, 3 => 0x7e000003f3d55451e1fa8a140000ffffffffffffffc0c35d75fe007ffd40000d75d7f801e79f3ff3ca28a01ff86183ffff28a0000015d6000000000001ff80000003f
  | 2, 4 => 0x3fffca28a01ff86183ffffffffff801ffffffffc000a01ff80003003f0000000001860c3fffffffffffa8a57003ffffebd781fffaffffff2bf6a007e07f0000
  | 2, 5 => 0xaaaeb87ff5d7affffca28a01ff861830ffffffffffffe79f000000000000051428ffcf000000000000003f03fffffe007fe7fffc00000000001860c00fc00000000575a8ffc0
  | 2, 6 => 0x15d6afff03ffffffffaebd70030000000000000a3ff00a28a01e0575abfffffffebd7fffffaffffffffffffffffffffc0fffd7f801ffff3ff000000000000003003f
  | 2, 7 => 0xfffd7f801e79500003ffffffffffffffff0820c38001451a3ff000000001f800000fcf55514787ea28503f03ffffffe079e7cf00028a000000000000000a28a01ffd75800000
  | 2, 8 => 0xaaaeb87fe001000003ffffffe07fffffff0fffebd7fffffafc0fc000a01ff800000000ffffffffffffffc0c000000000061800000d75d7f801e29f0000000000000061830030
  | 2, 9 => 0xd75d7f801e79f3c003ffffffe07ffd40000fffffff81fffffc0c3ffffffe079e7cffc0fffd7f801e79f3ff03fff5fe007fffcf000aaaeb87815d7afffc0000001ff800000000
  | 2, 10 => 0xfffffff81fffffc0c2aabae1ff861c3003f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 70 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 70 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 338 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 338 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 338 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 338 then wireAt i else 0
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
  | 3 => 5
  | 4 => 57
  | 5 => 711
  | 6 => 2998
  | 7 => 2758
  | 8 => 584
  | 9 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfb9972d1f732a388ae104b5138b5f65330f40f19
  | 4, 0 => 0xffc98e77ff862781fcfaece6f80d78a0f77cc0aaf4acf706f2942798efad83d0eedaed9ce9615686e4c44c9ed98cd823cd8f4ba5cceb471dc696cf80bf47ce01bdd99b3ab9ee60f5b69e6129b6781e39af410c50a7145cc9a20ba5719e469daa950356d68d73e56b8901851485d04aaa84008fcb8345100f7c85b662793612e278c12a347343935f6965dece6488ba0c5d507537567260d1551e50b75466074e530033ae5293161c51daccb34fe831f04d9ef8b14d688bfb4d5cf75549612f3f45e31dec2b7c8ca129e0002927c5d6372754c58e1cb44b7c136cd74510e19caa048f6706
  | 5, 0 => 0x10595f761057c3530f6f83bf0f6ab7a50f51f5360f51576e0ed28fc70eb8e1bc0e47d1130e1363ff0dd5794a0dd1c38f0dbb40d30d943be20d890d150d3d5ac30d067da20ce449240c8daae20c6c08110c47552c0bca2b500b83323f0b6653c20b5396680b2ce3230b13e2bd0b0901470ae2f4df0adfadb30ad169740a5ed6ed0a0cdcc009f7490409c863e60994468b0946aebe08e056da0854731808458b9907d12020076fb8dd06d1f4e40693b525063811ad05d67009056dad17056d3fa5053ded1c0489e39d04892957046cd64e0429a75a0365726003225c7402fe241502c735aa01a1823b00ef6ae300ddfd2000d12ab3007d1ba40077d8ea004a83b8
  | 5, 1 => 0x1f42a0941eecc33e1deb60741de2e1c11d5cbd5a1d2b135f1c78c6b71c3b10531c3021631bff00361be0d5fb1bd779471bc771ce1b7ab8991b016b421ac5fd831a9cd03e1a7d01261a7ca0ed1a49cdf31a3c32851a014ac719f3f5aa19cd7e3a19a32252194c3eac18fd07011836eef517fc289017f1665217a897ff178c78f4177a500416fdcac5167970501657aab915ecff3c15a18ca6158f767c156844c81562a131152168b814eefaf11467bfce144fac53139ee90713351773130b1de812d7669612bec58f1280fb1c127b3d0f126f982611f1ad8a11c471b810e4deb310e0573110d6df4b10d30bae10b5f99510a274c81081dc3a106463d11060b3e5
  | 5, 2 => 0x345002da33c6f8b033b5844933a1b93832eda4d132dec13332a1ab94326392b331c427c131b2765031650a5a311cf38930543ac430519d992eaa17d92e9948322e79b1652e565d1e2dfc03df2da648752cd629712cc5e9532bb7a9cc2a9fba6c2a839b6129d6bd97291da91b28e2177a28d7f3c0285ef2ef28147fd127f941a8278a8f87273fd0af26db423826cd805a2679c6f22609cb8625c9b93325c770c62594698d2514eba324836ae123d80b912360e6f6235faf6f22a417ea2289b108225bdcf3223d52c521f830462120f63f20fbadb820d5ac5b20a9d958208d50e52040901420240fad1fe7f7f51fc896c81fb661fb1fb2182a1f99005d1f4aca13
  | 5, 3 => 0x4488cbb5446778974446ed8543f95d0b43bf2db643907bc34356a71742fbdc1242b7d2e841e837d541dc3dfc41bee6244125400440bc2ef8406437a2403953a3402d8cae40112c7440054da53fe0d58a3fb70d3d3f71ddd63eaa989a3dfddfd23da210e43d9d6e923d7a130a3d559aef3d5294173d2fe5a33ce6a33b3ce5000c3c115c3c3bde99bc3b5912d33ad7ac493a57de1a3a37c47439b11ea639a508b6398621a138cdd83838b4733e387bd32c3856e564384b8ec137cca37f37b46c4737aa589f379bdfef378e3994377d550c37726ce9375d47463725e40b3712dfa736ef272736db3d7536c182cd36a563c23636144036197045348824eb345b9780
  | 5, 4 => 0x5af1e82c5a595a4f59e8686759cc495c591a65bc5914ca79589377ad58913c20585b60b9585630c6574d77f3571b1b74564f1859561b30e55614004e550b82845479fa165416dbc553cc18dc53c5bcfb539c2ef2538ff64a538124725342e4f152a994f151b7b362518c94e8512ec3ea5110f4574ff287534f7727874f6cbda84f2c78c74eb0d7904e0c854a4de058a34c6946584c1db6894b7bc5914b551e084b2027424ae2124f4ab15a1c4a96d38c4a53c00d49a888d8498be6204960cdb5495382c8487987ae48686edc48107e48480b98f14744d68b471f2689471d4e3d471406504703077e45fa764a45db20cc45bf01c14583274d455e640845090009
  | 5, 5 => 0x7041a692703bcc646ff490996f7273166f2983856f27cd786eefa68a6eeb7b5b6eb321426e64d6836db091c96ce117a76c9c92dd6c9b42126c2dae076bca09266ba4e6b56ba29e486b8100b86b2747b76a7ea99a6a583cf36a346ffc6a1f99bf689da0ef688fa17d6805131267ffbdcc67f2165567d4b4b76798ee256692c58b665dc1596642d50c6615ee1c65621e406524164164ef6f3464d3502964c18d6764078af064032628626434996248158e622ee77b6225862f62093294617dba6360ee9db460784bd060650cf06035058b6030562a60291e675efcef655e6f7fd65e6d37695e3b627b5dca34205d02784f5c930af05b6a4a265b4476f25afa79e9
  | 5, 6 => 0x8b3e18d18a77cfad8a659a1b8992074e8942176988965d108882b1d688808be78811645b87ee9053875ab04e86d81915865a4983861cab6c85f639ef858629c08576d1178563dee0855566308539a92f84fa4f6e84dc0f7684d7ff678475cd35844f9c24840bb98c83d1c83b83b5a93083b31a5182bc29d2828b92ec817149dc814995938102abb080f1d27e8030ef37800843e87f6fb60b7f20a29f7ebe5af87e7771157e754c007d770d717d2d17a87cfd00e17b34b64b7aa1dd0d79df81877937d76d78f30f1f78c1362078add1b178ab1448785940ad771a354576d28b9376ac9cd2761fd9ad75ce061274a2be2f7482ff3871fd1764718af5d37176b5f6
  | 5, 7 => 0xa5c5b138a4d10b4ba4c6f396a457bc08a3c8e15ba31ca0d3a2e453dfa2dda5d1a1d06206a156c9bea0d37b74a032245e9fc0dae39f388c2e9ef5933e9eca7a989e4840d99de3759c9dad847e9cad51939c9636929bbb630f9ac1a95b9a481113996a7844983440f7981ccd3797bbc1ed97ac44bf96ec3aa996d797be968acf4a95ab923095a8e3a595a83ef29556fc4c94d8acca94ccf13194b752e0943f925093b5b28693b253e393a0408c9394a70d938935bd933066e39321ef4f92a44bd99241b69691c02c5f9087caaa90374baf8f7904258f694fcd8f2557ab8eda2ac18eb7fc128e9c17918e07684e8de6d1c08db82dd18d2b64178c9a876e8c684b5c
  | 5, 8 => 0xc58c3c9dc5742922c5060903c4f4402bc4a8c8d2c3d7e53ec388404bc2a9e4cac19bc8f1c101a3e8bfe3446dbec2720fbe6e7004bdfb2cd3bdc8068dbd219976bb97f9f4bb61f075bb49ebd9bab6bcf3ba0171eeb9a87253b8ec5e45b8d6b5dab71d37b8b6eed59cb6bc39b0b6aff80cb63403c7b53ee7eab43b3566b420ad62b3de52a2b3a80448b36bfad9b2a8f575b08cb7cdb01dbadaafb10a50af9f0a7daf01003eae3867f6adf57aeead8b155aad1b0a31ad13cfe2acec583eac75c5a3ac140401ab9a3ccaaaf44421a90f022fa8b4002aa8b174cea89bd242a87eebdba877a507a7a1eea8a6e2f6a3a6d3ebfda6c0a56ea6af0372a6ae7092a656e7ce
  | 5, 9 => 0xe0233e95df5efdf0df53c2f4df008425de405f1addb3274adcfafcf7dc93b102dbb5247fdba0028bda4b0e22d9db3479d997a8dfd8e7a6bfd8e74686d81032f2d7f037a0d7a50427d79999ced6a2b0a4d67f50b8d65c0bebd5f71e8dd5f3fce0d5cdf921d419b946d3676ffed2f4be8ed2edd7b6d295a124d2007e2bd1ebcbf5d18b4e7cd167161dd1248595d1229d43d0b09886d0a81fe3d0618890cf46ef28cf1b824dcefd421dce255debccf41b71cc8b507ecc13f7f9cbdee48dcb4b24aacb33bfbccb3093b2cae69de9ca447eddca15cceac988bd5ec8f5a49cc8bfea0fc8a88521c8975754c848ef92c838367dc7b423b2c74c585ac633749ac60c1cb9
  | 5, 10 => 0xf9e3c136f95a800ff91757a6f8eff3e5f86a721af840f009f83dee25f802d501f7c9a10cf7ad8201f6cf4574f6c11d8bf475e576f44d0067f2938245f1aa1159f0965aa5f0283a86eff9f299ef9bef23ef5ada99ef5acfa3ef5a6f6aef2c28a6ee8d01b5ee6959b5ee273f15edb91ef6edb49552ed6eb7feed1dd46feccf34cfec6a4771ebd55a84eb295ab7eb195a2beab89cccea75c282ea6727bde9a6d003e9887367e978aee4e90c5ceae908ca08e8ee40fae8b67f94e89a7ea7e87b2f9ce843caf9e7ba4c93e77e490ae6beefcfe6793306e60f440ce5d4af69e5a060d4e4c1dff5e3edf86be3d23a00e270d921e1b0c906e1725455e159c6cde09cd6dd
  | 5, 11 => 0xfff04ffeff6169defdf1e109fd195da9facc2aa4fac98d32fa2f4be4
  | 6, 0 => 0x3a4bb7c039d96f9038050290374fe840373dffe036530c5035a2eed0358da5103303d270311604103112e43030f894a0304b6b402fccd2f02fa71f902f46ed902f20bbb02e71ddc02e2050a02e0c91e02d8c23f02d7ce7402d3e18002c59488028e30ed028b5b67028870050284ab1002818963026189b7024a85670243c04f0234b0ca0220f75e01eb8f3c01e19bb301dc496401c7ad5d01b90908018fdbc3018c2a5f0183f5ca016fac720168676a015a57ab0142fabc013e372b01338a9d01309c58011d83fa0107895300fa238800f5bfc200bf18a700b29abb00a745c90099bc310068a47a006195ab00558e8300517073003c7bce0017dac100167d70
  | 6, 1 => 0x7d0354107c0dcdb07b72316076d84b0075cbbe207339b990728c5210725361b07209bd50716048c07029dbb06ef847d06d7c17106d501c006c1e39706bba24d06b714f706b6b95906b2606c06b1ddd306a3fb03069e671e069b67ec069a9a4e068f6d4d067a67d20671585106233fb40602a89e05faefec05da620605d8722905d7ed8905d6700905cbc1c005bf75b405bb94a905ba50fe059b44d60589db0f055f662c0551d73c053e844e053c57c70535a2400531bef8052be87b0514ad12050cfcbe04e8562204e1376e04aa9937049ff95104793eff0452d20c0440b35e0434951c04272651041b0d6004187611040225c903f55f2403f28df403d0daaf
  | 6, 2 => 0xb32febd0b1396f80b10de740b01469f0aed75130ae213d90ad6fccf0acf70320abe687b0ab40a4a0ab374270aa04d2f0a768cef0a6d865d0a6d209a0a6ab3100a66a0040a40b3cd0a3f5fdd0a184f5609e6871f09db244609cd579209c419ac09c39e2909be471009bb812e09a47d5209a3343609a1468a09a141bc09a0797a0997236f09929e7409845a6f0951d2fb094ee87809436975092973170927f39d09213d85091e9655090d56fb08eb3bcb08e76a0508e5521908d7408508bba7df08a84dda0888a82208796cd708779c74086328240861433c084ab04f0842b102083686f6082060b6081d241a0816162108140c760802b44207d8f05607d12020
  | 6, 3 => 0xef68bd70ee01be60ed28fc70ec3fcdb0ec202290ebbb7100eb9c6450eb51e960e956db60e8e8c840e8929410e86c9d20e751b5c0e6b748d0e6564200e59a4180e551c960e4809d60e2abefa0e28d9090e1808e10e14d96f0e0f50970df6a19f0de7e8170d8ba94b0d85211e0d7f6e300d777a300d69a5870d67fd810d5f6bc40d5e473e0d3eebf80d35583f0cfeb3b40cf7ac960cf448420cf0fc3f0ce4534d0cdeca3b0cc02ae70cb535260ca848ff0c9c2e970c64db4c0c5c11760c47552c0c1655be0c0632370bec8a730bdd0d960bcfc64e0bb21a270ba7f0c70b959c870b8d32870b7de1e10b784e8d0b7676660b7544fb0b74137b0b6834c30b654288
  | 6, 4 => 0x128e142212653cad1263c05612623bec125a34fc1233e391120e687412038fde11d86e0811d3517d11a98a9f11a20178119f5e2811975d251192c5f111809af21178e1c01176a6e6117558af116b3cc7115b6880114f6c781136661c110055f710fafe6d10d2de6610d1641e109a8b321091cc1d107b763c1061b645105ea15910516ad71047a0261046232b10405a301014a7030ffe1c2c0ff622b00ff46ee00fec46f00fe0698d0fd7ae9a0fd25da70fa6d9f40f95e3890f9030a00f7f57400f7a79980f7855430f7370530f7366200f6a17a90f6338350f6008ef0f36ff990f2658dd0f14202d0f113ba80f102d700f0d450e0f09eb1f0f078b560efd143c
  | 6, 5 => 0x16063b6715fdc31f15e1962a15de820015ceb1081596568b158875e11582f96d1570edf5156f069e1519e8a315136de8150b18b9150686ff1503e47514f6a0c214f3930214ef0f6414d773f714d4583d14c746c714ad999714905b4214849d07146e7276146dd6781467bfce1453b0fb144fac531443b90c1429475b1422bef6142255fa14223b23140a689f1407b54013ffc75f13cf9b8813c52b3d13b435db13b0974713af887b13ad16691394783c13799b171377e44a135cf0ff134b12ac1345f387134260411336183f13351773132ef3a1132cb73b130bad1113048b4b12e9dbf412e6d71512e3cc0312d5b2fd12cab80a12c523f312c2ea6a12bec58f
  | 6, 6 => 0x1997ab3d19937562198a02b619848925197e5ef61973c59b19569e38194c3eac192f7463192781e5191738b41915d361190f5cb619089cf71901711118f7d3f418eccef518e53c5318d1504618d128cc18ce05e818b8434a18b509c118a05fff189d1a5d188f539d18879a6b187a49cf1867ae0518622273185fe5c9184febc518224ffe181e0eb717fb637317d7207a17c7c83917ba43fb17b483d817890433178028051771ba8b176bda91176b08451767b4611753fdf8173cfb711726a8691725f1231717e7b71710162e16f204f816deeb9616d89b1516d8727a16a4ede91678d054166ec19a165af21c16597d23164e746c164bb69516345c86161d4e51
  | 6, 7 => 0x1d0c7bca1cf366801cf0fe341ceb88bb1cc9c8a81c89f04f1c5e13e21c297ba61c1f20861c19d1641c1582c51bf8eeb21bde10421bd106d81baf80ab1b9c1f8c1b8eaca11b85b0591b84a2d31b7a5ef31b683ffa1b6025d91b5332c21b41608c1b3f96601b3f504b1b2b9a9a1b2377551b2109c51b0b1cff1b0a0df01aff46051ae554351ad13e031acab2af1ac99c171ac2e7691ac222e51ac0ba401ab7c75a1ab4cb981ab18ba41aaab5181a89065a1a869e0e1a685b851a59cb571a4c893a1a4a46481a3b6fe61a2dd2051a133cc71a11b2fa1a10620119fc448119f58fc019cd7e3a19c1c11e19b5e46c19ab60f219a967ec19a587bb19a4c687199a0529
  | 6, 8 => 0x20a9c4d5207f2ed520792fbc2062739b204e4d2a2031d262200e5ec51ffe9df61ffb7e621ff887041fe7f7f51fe1bb661fdf8d241fd5e5c61fd0a2581fbee5f51fab40131fa929a91fa64db21f8f9bdb1f6675a41f5ea4701f426cc81f41f6fe1f041ac21ef948cd1ecf772d1ec782ee1ec094d01ebe44cc1eb6f3d41eb04b891ea9381d1ea0bd601e9f23691e92021e1e8d52c71e8d19121e77ad911e6f71f01e6a5b301e45f14e1e3320791e26bd6a1e1f51601e1e9ebd1e0a14101e06cafd1e00bda31df2ff351def7b3b1db48e521da697c71d98d5121d986f471d8757d01d7e9edc1d6b38c51d5cbd5a1d4e22041d33ab5a1d2f3b941d25e8351d0dc5c2
  | 6, 9 => 0x2462082c245c0f482448a6742435e1a1242eb236242addd923f3db8423ef3fb923ee8c5723ecf20523e613a223d80b9123a8da9423a5e64a239bbb6723942f7723865e02238210c9237542c7235cd1f7235af793233e7e982333eb5f232efd7c2326333c230c5b4723088dca22fe4cef22f8eb5322d1a54122cbcfb622ba62c922b9116d22aad83722a34287229820fd22935b7e22866bb0225b2588224e8192224e4f0b2242c639223476c12232300021f8304621f40ce021c99b1521b289ab219e4ce621867c3321655f7e2161b76a215ab1c82152bd89213b8624212ebcfb212cd0ff2121f572211f07f9211d3cb920f7d63120d5ac5b20bd7cfc20b288c1
  | 6, 10 => 0x284c165d2843cd57283f99e028147fd1280f6f562805e8d72801900927f860c627f4a9d727e6cbe727c31ada279d13692782c084275719b5274ee93a273d2d46272e2aca271192f9270f683d270aab2727073faf26d3e10f26cc277826c342f026bcd867268dfead2686980726714db92644f191262f0120262b4d272611ef1a260439b425ff640125ef5c9d25de2fd825ccfd7725c887c425b5834c25a4e429259d9ae0259c0b72257d8068257abea92579241f257877e1256a6b3c255f1fe72556d9d625361e55252e0a0b2520b628250a57c22501510124ff54ec24fac72624f7fe9d24dea81b24da8a1d24ce7c8c24af3b7d249061842485808f2467591c
  | 6, 11 => 0x2c0e0d972c06fdb92bedc5d12be73d6c2be663be2bd4cc3e2bd186ee2bbb50b22b8754c62b81c94d2b7611c72b68c9342b61772b2b5c24492b449a4c2af4cc4d2ae53dcb2aa9ffb52a8de0aa2a86a9142a69b03e2a4ec3652a4daa472a49b29c2a43a14b2a42a40a2a3aaeb82a03abc829e78cbd29e3b27629e38eb929dc747d29d0850a29be1ec929b9656529aade6d29937ac1297ae5af297038fa2963dc9e2955cbdf295419ef293ba98829350a98290e94f528f93afa28f5115328ec1c0e28e7a2da28e6f68b28e6e35128bf1ff028ba367c28ac1a0828a70c75289e17712893ce48288899a12882113c287b697b28696a732862464e285fec62285edda1
  | 6, 12 => 0x307ef1a5307d36dc3075f8ed3057d3c3304628eb3045aaf13022a0473007f3a52ff59bfc2fee784c2fd95a432fd300682fbdd6b32fbcec2b2facb59f2f8bb0982f7cfbc02f75038f2f7187642f2e04492f2c347b2f2076692f14a1822f00a44c2efea4762ef87c342ed9cfbf2ed25dfe2eae418d2e7256092e6197242e5da1e52e557d982e4b8a7b2e3cd0f02e1b7d192e12320e2df613032de5c3a92dda24db2da4eae82d88d5f52d6cb6ea2d58ec402d3db9cb2d12adba2cf2bcdf2cf0a47f2cdf49de2cd8103b2cd2c1d22cce2c512cb20d462c9120732c6eed112c6dd8922c6417b52c51aae42c41d9ec2c3d84832c2a2fcf2c281cdb2c27dd472c1fb768
  | 6, 13 => 0x34582b11344d014e3445cab23442fe5c344000e2343211fd34318e40340c4cd43401f58a33fcd3a833d88edc33d5eac833b5507733aad9a533a178b23390e857338e35aa338e231a338559a7336981e9335eb19f3342c7353335537b332e7013331d137233001f7732fc7e7c32f5f61732e30e5e32d3e77032c872ee32b257fd329bf162329081f83288d06f328253af3263fc8c3254e90a3244d95b322d1dd1320ac9583201d58531df935531b8b86031b4c647318fbc1c3189df113188f54a3187207e3182f72a3173bc373116c2b731163e173113416c30faa3ac30fa1f0c30f06d1630e14cbd30bef0cd30b359c930a5ef79309db6ba308665ab308197af
  | 6, 14 => 0x385963dd3847452f383a6f583830191b381aa4aa381175ca37f3e04537eec16337cca37f37bc0ff337b81e0d37aab5db379e482937968dca37951e56378988a637870ccf3744616a373db678373a708c3729a2383720e907371b197a37169c6137002d3d36fb6dbf36fa936636d7270736ca224a36ba6212369a6943368c01d836880e43361b13743611a26d35ff83bf35f486cf35da475d35d69a9a35d43b4135bbe5e635ab712835a3e315359f8186358f521d3580053235730c47356de35d35611c63355a4326354b899b352931ac3513d4da34f13ce534ecaa6b34e2166734e1ff9b34d20cab34b3a39334aa1878347bb6a3347a6cf33463ec8c345b65d3
  | 6, 15 => 0x3c07c4dd3bfff5903bfe8e093bf844283bf5a2c63bdf81b93bdee3f13bc898153bb8d1233bb6f4e63b8f80613b7d95173b72a5373b61aaa73b5bb9f93b5afa503b54835d3b4eb98d3b10ae353b0eb8d63b07c79d3b01737d3ae5329e3ad0dbfb3ac7597c3ac5a9f33ab8c8803a6457583a62d6b33a5f50123a59c5713a57de1a3a4f5ce13a4670b73a35f07639c6875239b6939d39a6541539a2cbe0399d65ea3997891a3993b55c398e3209397d950939535f2139529515394305cb3936e897393630d93928881e3923ceba391aaf6b39050c2d38f9949438f727af38f2d42538c37ef238bc441338ac30aa3899d7873899abb3388a2f04386174d03859f731
  | 6, 16 => 0x3f44f0793f313b653f2998833f1fdcb63f1d1e263f171ef43f0e86a13f082ffe3f07cde43ef1cd0b3ede91843ecec2f53ebc875d3eab7c853ea8d4343ea244e43ea0e4093e9f4b2e3e8f31d03e7f22823e7297a13e71d0323e7071653e6db27f3e5979943e3f136a3e3a6dfc3e385ae33e1c498f3df477883de17b2b3db9a0933d85f1d93d7e70f03d6089e83d5f3eb33d5edc7e3d559aef3d50f2493d500e023d34040e3d30014b3d28982a3d27a8d53d205b183d0e3c6a3d070bd33cee61983ce6ebf93ce6a33b3ce21c7e3cd8c88a3cc45c933ca7ec6c3c99adbe3c9854973c97b1a23c7db1e63c641ac03c394efb3c27cb643c2130953c1d2ff03c167018
  | 6, 17 => 0x43aaa5c443a66a4d43793af44365e5c3433288b4430c66a74306fcd3429cf5a8427dc56e427a8bbf426c6921426379794258c6434253d0bd422f19294226a3c4422026df421d02ff41f8c43d41f0016441dc3dfc41d9290741afd3e341aef53b419edb4841954386418260784181fbe14154e6d74151d7db41438b6441340ecf41004c6840f8ed1a40f3f45540d7643140d4a71940d2f08e40c54c4840bff086408272664060a2a0405f3699405376eb4051be764045e45d403b3ec5402d4a3c402c7bae4027ee41401833614007d5fe40018cd03fd752243fbc7d5a3fba8d273fac66243f98aa6b3f94ec443f8490033f8447a53f71ddd63f68898f3f6081e5
  | 6, 18 => 0x48d2b0b148d1b80148bdade648b2fbf648766c384864909248354be1482ef4eb480b98f14808451c47eb2a9e47e1a93947d0bcfd47cfeb4d47b5f41347b3649447a57c4d478598e947538a06473c02e74728111047224d9e471d4e3d46f0c46c46e803b046d75a7646d1b22e46ca3d1146ad5a5f468ed74a468daeba4663920f4663534a46354a22462e9561462a82554618959f45effaea45df6ccc45d9cb2f453b8559450926bf44e3098b44dbe6ee44c8593e44b7d63944b34f70449ae13244876d53448224df4463c8cc44564fe6444b943b4446ed854439ad3844362482442ace7a441a057743f2d8c143ce3ade43b89a5d43b78a8843aebfc643ad89fc
  | 6, 19 => 0x4e2006d44e19db2b4e0f96b64e0c854a4dfb2a0e4de848a44dde692f4dc97f9a4db0df5c4d924b444d720bf54d6338de4d61e28d4d50ccde4d1add684cfc75144cce1c974cce0d4a4ccbf8324ca97dc64c697c764c299de74bf1f9864bf0d94f4be06fd64bdfae7f4bd4ba444bcbec6d4bb8f89a4bae6b5e4ba56be84ba0e51f4b94cc394b93743f4b9154704b8c9db84b707ead4b0b17e04aad0ff94aa6ee894a899b9a4a4335604a3041234a2661954a1ea8634a17fdbe4a0f85304a09d9c24a02a3df49ea49dd49cdbb7649af844a49ad8839499cd951497eaf16495151f34949c61249355c6f491a314d4902ce4948facd0148ec5bc548e7bf2448deb892
  | 6, 20 => 0x53c061ca53b5768453a442bf539d9afe538ff64a538b1ad8538997d1535b0cdd5317f38e52f24fdd52ef2881529758095282703e523a04325238001d5221f6105221123351f9fb6a51f2b8f651ce2334517a3dc851571d3a513a82605133ccc75110f4575107822d50f5b26850c466e550be3cf550b7aa56508664a950600a9e5047810c504483b25041cd864fff84ba4ff9b60e4fd4c1084fc9927b4fae404d4f95d7984f82ad024f5833ba4f4b158f4f2c78c74f1ab7ae4f1954484f02fe524efab7354ef2c9514eed922d4ec7f1b04eb6269a4ea9cd5d4ea389c24ea1575c4e85bcc94e8071884e7d9bfe4e7945ae4e7101ef4e60d6a04e4daff14e391b3b
  | 6, 21 => 0x584a2bbe5845364f5844402c583d9387581f695f581ca86c580c95a157e8dd0557bfaa5b57a5cc03579aabdd5799d4a35790a73657753dd05773dc675768d5d557640b6f575cba775733196a572ffc34572ac26c571021d357096eef56e7df2956c83b3b56af333a56a4c20c56a2d3ee568dc2785684440c5677b06a56644a1a564852af562a24d65606018555b8669d55ae2da655ab359e55a559e1559cc167558ae97c55815b06556fa3fd555da26a5539e955551ea5695509517954eb5af254ba1e2d54a32abd54a20c5454878533547fc18d5479fa1654703f9a545ddb0b5450a76b5423f89f53ea6a9653e55d0353d56f0253ce4b8b53c93df853c31599
  | 6, 22 => 0x5d423b595d38dd815d2407085d0d1fbf5cdf2a1c5cdba8445cd103b25cc8a0bd5c99a2275c95edba5c8bda455c8700505c6e931e5c64fbb55c41e2f95c301e145c00be365be4453b5bd8f0a15bce5fb05bca1a7e5bc8d6d85bb17ac95bb13e4d5bb027e05ba8972e5b9b44de5b963d7f5b751ae25b5cbaf05b4a66d55b18a40e5b128d645b0879685b02ba3b5afa79e95ad414f15abaedac5ab6fb955aaa94f55aa82dd75a981ba15a94907e5a7982ae5a4ae4f65a33d4f85a20b2e05a1ac1b15a00786b5946b8c85926402e592603b25917b22e5902eb05590061ee58f9a5e358c2049758bcfd23589e4da758846efc5877f80658633570585c0cd6584ccf0e
  | 6, 23 => 0x61e2cd9c61d6683061c466c7619c4b5461982aa4617c2f26614f3a466133d3f0611a176d6114df04610498ed60def3d160abaf7a6099c7036097b24460548533604310cc602ae2f2601109495ff7ae685ff4afdd5fdbf52c5fad6ee55f9327a75f7b31545f5dfb255f5b87b95f4c4c325f392c2c5f16df6a5f144f6f5f12f2935ef5639a5ef11f365ed4c7c35eb484ae5e9d022d5e87437b5e8227d85e80e3225e6363195e4002d35e38f6c15e2b19475e23d2e95e1c8c5e5e18279a5e0eaccb5e0d40ca5e04e68a5dfe18655ded11355dc597185dbeadc75dbb12b15db952925db7baf65daae2ad5da7c9925da5e0ee5da51b8f5d9fa8575d63ed505d51cea2
  | 6, 24 => 0x659b139d659ab93965989c4f658ef831655405b365497a1c654610f56541ffc1653d59ad65333af365264bab650d843964fbe63564cfacd264c57e0b64b84e5c64b5915964a7d00664922156648d040f645f5be8645a30026451371f644588b2643ca5286437e52264296c726424ceda641e30f1641bc617640b2d1163ecbe0a63dfec1463de78f063c80c0b63b79a7163b6134d63a7c70b63a7508a63a06c2a637b9560636bde7363509ba4634fc6586336a23f6333a74d632970b7630e45bd63045fa462c7d93462c5b20362c0505b62abba2962a9fd89629bcf41629b7e6d6280cd08627c8b2e62450ba162252c89622194426215ff9d6212a1ae62093294
  | 6, 25 => 0x6b2e97126b2ce99c6b2a527a6b102f356af3740a6ad97fcc6ab009b26a471a206a398aee6a2f9d6769e3277269d5343a69d4f48f69cf090669bd722669904ec969742fbe6941c3d3693625156933e5346919ac1a691459f0690d33ab6903acae68ec8dd768c4a34068a6e34f688f45006872549c6856359168428c9b6840244f68348fa468253b71680c850067fd8b1f67fb8a7767e4de0367cb50356772863a676538cc6749b9f4673b858c672c8809672bf6446728cb13672731256720363c671b1a08671597f666f4853566f1511e66e2979366dc71ba66bd33c366a96b8c66427f57662d62456613ae2465dafa0365d3b48665a9550965a4166365a2b675
  | 6, 26 => 0x6ee05a216ed9bc0b6ec6ae506eb769106ea54a626ea436516e8817466e84585e6e67adaf6e59f0176e44329d6e3780196e14bfde6e043c1e6df20a266dec5f236dd94f3a6dd8f8606dcd19236db824376db673036db2cc876db091c96db00acc6d4fdf1b6d3c1af06d2e51f26d2a16bc6d27af256d21413c6d163e776cf1c4256ccb80396cbcbcb06cbb19316caa31976c7c8de06c6406636c62be5e6c5f2b586c4499c06c43e4996c3133d26c1a0fc76c0fc5076bfba9976bf3ba266bed5af36be56bc56bd99be86bccfe6e6baefc026ba594bc6b9657ee6b8557b36b79b3fe6b785db26b6e14936b5219e86b4442246b40de116b3a64e46b3a4d696b38251d
  | 6, 27 => 0x74bcffa474a0e099749e0acb748915c97480e9ed74297a2b7426b7fd741cfe84740af5e673e2401773d2630e73cc489a73cb755b73aadac07397d8a37378f9e77350eb8f733e728b7334347d73314cef731067d272ed4f4d72b44d6772abf46b7294105e728802cd7268ad4f725c5a40723a57bf7212d0d071ebaaed71e8cc6e71e8387771cf8be271cf2f1b71c03ef771989ac8716240d5715b19237157057c71566e6a711cef4a70c44dfb70ae795e7082362f700f07a4700793bf6fea03766fde79db6fcf68db6fa6d5216f8968956f7273166f7032736f6a54516f6504126f1b3dab6f13316a6f0977726ef797e06ef5db166ef50c656eeb7b5b6ee19bd8
  | 6, 28 => 0x7a7510fb7a71c6467a4c46487a3119df7a28271b7a20f4487a1aefef7a1a268e7a14fad47a0fc3b079d9e75c79d869c2799c3e7f798a4b0079815b517978b731795d25937954481879397a9c791d5b917902654d78cc18f478cbd24078ae8a1978ab430c7897347c7863fdf1786385f67835084b7834aca77825e58a7812db4477c1904d77c10bad77bd320977488450774801627722e2de771d62df7714506476e530e176ae568176a4948e765f673676234f7e7620850d76201624760f7a5e7606508b75ee5a3875e68dda75e10f4b75d457e675ce061275ad3e6175a9720c7591241c758c4baf75723239754545f27534f99e752c0b4575287fff75071431
  | 6, 29 => 0x7f1e334d7f0919ed7eedc62a7ed9e4ec7ed048f87ecfc4587eb871127e8bbdff7e8640437e7970a27e5f75ba7e573cfb7e3df2d57e3597117e303b297e1a216b7e0089aa7dec37bd7ddc6a427ddc26887dc5e7107d9e80da7d88c0da7d7e179e7d56a1c67d33b0a67d2d17a87d24923c7d1c2ced7d17070a7d10bcd57cf054b77ce78a8a7cc5e10a7cb51e7b7c9e9db57c9301347c8013d67c5486697c1b805b7c0510bc7bfb05a87bf8dcd37beaa3f87bdab1417bcc9cb17bcbb84f7bc4b5377baa5c767ba8962c7ba536437b94a8d27b5e87497b425c367b3832d67b0d1d457acc33fb7abec26a7aa145387a99dc417a9957a17a87b2927a8545fa7a7c6e17
  | 6, 30 => 0x85cfe93e85b8b9ac857836468574ea85856d49108550f72f8542e463853123e6852f651b851dd0d884f6f72c84d6812184d49fbb847e4b1f844cde7a844379378436091c8422bf1e83f53ec283f2221083db047683ad8fdc839020db83894217836aff54833b880d82e41c9182c7fd8682c1c91882b1945882ae6e9482a42a8082a3617d826b3931824cc4cc821fa691821f453882023bac81d91a448198dd1581807ef1816ed6b8815afef3813fee138105b89680db11f580bef2ea80b5a6d18059a55f805659048031bc2b801d82cd7ffe4cb27ff7c44d7fe5adff7f91c11f7f8fde6a7f869e297f7a8a777f65268a7f511ba57f3a5e7b7f3721747f20c0e9
  | 6, 31 => 0x8b868bfa8b83e4228b6da7498b5b97258b2f1e8c8b2eb6a78b1e784a8afce0bc8af1bb1b8addc6c08acfa0688ac5f68e8abdc8dd8abc48878aa7e7d98a9a1b638a8438388a7db68a8a78f7058a62581e8a5f1bc58a529ffd8a3680f289f2d53c89d75f6489b103748989ed4889821e56892b2c068913188b89029c8688e0df4a88a17358889eb8df88933daf889105a088808be788646cdc883bd00487f27bef87d2037587cf432087bc5e8187a1cdc987a061e3878cee2787872d38877f74af875d8dfa87565b2787524ebb86fc8c0c86f83bb786f69df186e6e6d286c8948686b2a3948685e3ee8653be1786535dc8862f153b861cab6c85f7773b85e3a905
  | 6, 32 => 0x90b22092909f0e84909335a3904b92a690454f50904526f4902ed64b902d5b0c8ff45d758feaab478fe7b90c8faf35928fa480538f863d568f78b4628f7368a28f46bc1d8f0cf17d8ef724938eddd58d8eda2ac18ecfeb798ebc73fe8eb9d2a98eb312b28e726a4c8e614bf88e5963538e581f8f8e3429b78e11c6958defc3d08dd2dea68dcd1b348dc503cd8da20ef78d989ecf8d3e1e638d2b64178d2a7eb08d1b75208d0c51178cf87bd08cf299738cea77e38cd11f428cc772578cc7234f8cc2920e8c95ff338c716bc98c5b102b8c54c7ce8c46384f8c3c48f08c0f4bcb8c05afd78bef7e488be2f43c8bcb32e28bc416d08baaf3938ba822828b8a7be8
  | 6, 33 => 0x96a6ef8a96921602965c17ea964c83fd95c9546a95ad875f95ad355f959d96e7959bf4a1952b2d729516ce65950fb74294fe3ff494f1f4c294e7c2b994e7a99c94dbd3df94b752e094b58ecf949f1482948d4a4f94744d30947308bd946858b2945d8b1794410b819439375b942f376b94171e0593e02aa293b8540793a4b7de93a0408c9364726f93505b989339811a93205795931e703e93070f8692fe36f3929ba6e592572c7f922c1845922bcaaf922926f19219f14592096fd0920073c691fea33d91fd7abb91efaac391e3354d91b457b591aa87d0918be36a9180cfe5917110c99164b0da9162a4fa914f19ea9128101f9127194890e35a2a90c910c1
  | 6, 34 => 0x9d6878679d664bc39d270f4c9d15ad7a9d0d7fa99d00bb7c9cf1609e9cd7ec099cd767699ccf33159cb4b7839cafae499ca8896e9c887de89c789fed9c69ccfd9c63d3279c5de9f29c3aeccb9c392fb39c37e82d9c0552589bfec9f39beebc129be4d7fc9ba1cee59b8305db9b5fe02e9b46d4199b4457929b35d2b39b2801b49b15ac699af8e2ae9aa78c4a9a95382c9a3df1479a396e7d9a2473ae9a19c9639a0d2d8c9a0afbf799e8035799d99a9399b66e6699adf51899aa5f90995ef2299919600c98e2a45698d8a48698bb3a8a987d81e0985795a998572bde984d828098386ffa97cbf5e997b4d43a970c361d96d3b78e96d3b2ec96bc0ea096acfba5
  | 6, 35 => 0xa3d71293a3c6684aa3b7432aa3a24d32a38105b9a37f466fa37b1ab4a3728bd2a36c3009a2e453dfa273e9d3a264d053a25b9295a25778d5a245d0b0a2212569a1f2f0f4a1dcf61ba1a3f0d7a1767260a1622476a1416e8ca125e6cba1117e77a1108bbba0f5cb1ea0edbae6a0d93454a0d37b74a0d22b15a0c58f47a0c49042a092acbaa085c277a024915f9fe3e0619fc06c7b9fab2f849f94addd9f8c37719f8bf6179f64b6dd9f62a2049f4babae9ef9f1849ef25f219ef0f43b9ed629319ed328e89ec34d639eba0a269e8aa3e79e79f6ad9e2bf3f49e1e9cc09e18c1099e1882569e00170b9df9cc569daf45359d9956c49d958e829d91f6ec9d7ecd8e
  | 6, 36 => 0xab2f3335ab19f5d0aafc04b5aacf1568aa96a80eaa0d52e8aa0499f4a9fa93eea9fa2fb7a9d7867ba9d4b1ffa99b84afa97e3c7aa96e8bb7a9544001a9035e4da8c1652ca8aaf25da8a44028a88a64e8a877a507a863e541a85738f5a853450da83be35ca8237130a8220029a81b25f4a81899aba8007765a7c59178a7c242cea78cf08fa7742927a76f72faa72f6990a71f99c1a6eece34a6e3ee4aa6d3176ea6c767c6a6b9e82fa6a27bfea67ebf03a666cda1a65a6459a628c58fa6236137a5e3a278a5916871a5628353a54ec2a3a53d2172a52e65f8a51367b1a4e2b370a4cb4275a49effeea4951d35a43dca4da43b8d1da42335f7a414a4fba3e18211
  | 6, 37 => 0xb1c36065b1affacbb18ba5ebb18023b8b171d96fb1699bf9b125bc33b1094c99b0ab89f4b066d250b05c2166b040025bb02e50d9b0273dcaaff88bd7afee4af3afb10a50af9e3166af7e939aaf78d4d7af71ace3af6e968eaf3d9a0faf3bfb17af1d2232af191f6faf08769baed44a23aecc93a9ae9ba93aae987a12ae703569ae4fac10ae4601e2ae0f68e0ae0be712ade65322add1febbadd0e6cbadb134a9ad7f5f01ad62c647ad326fdfad176ad2ad13cfe2ad120efbad04b3d6acfb4bc7acf145b3accf40ceacc1a20faca8b24eac75c5a3ac1ec08aac088fc7abd9fb20abd6b0d3abc6c10babbcfc62ab86bcbfab605eefab59dc4cab46c420ab3614db
  | 6, 38 => 0xb96bafdab9688243b9653685b9542769b931e345b92ff49fb92813f1b90cbf59b90a59bdb8e5e38cb8ded77ab8bc3eb7b876e661b8514463b83e0d52b8337211b82a88e1b80d70b4b7f6e248b7a64cb1b784fe0db72ffacdb729f53db70866b1b6fb4a14b6b3a359b680658eb66badb3b634de2eb608cd7db607cb72b5cfa3ecb56ba7adb565cb16b5566316b515120ab4eec3deb4e25154b4e0b766b4aad75fb476ba04b44e9b00b4458a1bb4354a0eb3e83cd1b3d91f88b3ca0bbab3c10c0db3b99ea3b32bd6c5b3149f60b2f20cebb2d6fc0bb297ea32b26f179ab2657d1cb258c940b2557ccbb20abd60b2040f72b1e2f2b3b1dbf0c2b1cc8574b1c62e7e
  | 6, 39 => 0xc0b1ee4cc02c0825c02773cac0223390c01eaa2fc00a36f3bfe44832bfbde806bfa252afbf73810ebf39418cbf108e56bf0d57a6bf038a8fbed967d6bec6024fbec2720fbebdfd26be76694dbe69df7cbe413a45be3eb378be100c40bdd1526fbdbe3072bd9c392fbd73db13bd6c3623bd23b1d2bd15572dbcfd84ecbce70865bce2082bbcc4d832bc7e2c95bc79a4f1bc784ff4bc6660adbc53567fbc19044ebc0690a8bbf6ea75bbd9675ebbd45215bb9d8ffebb89e334bb6dc429bb67b744bb53d174bb4c1c2cbb458895bb3a18c0bb29a414bb2650b0bacfc4b8ba982d26ba965edbba7642f1ba6cf930ba4634f2ba45ba54ba361421b9e5b4b6b998ab29
  | 6, 40 => 0xc7e568fcc7e3beeec7da7a89c7cd7579c759e7a7c73d1a81c720fb76c719e3edc718ef9ec6f300ddc6c61d47c6c2f478c6859f35c672e1d7c66232efc6119418c60ba4fcc58e69b3c56adef0c5336a9fc52c4927c528e917c4bdf887c4ab0999c4a702d7c4a02e0cc49544ebc48293bec4494e70c44097c4c43ae2acc439d142c40d57c7c39fb363c39781bec389b97cc379c72cc32213cdc32126e1c31b995dc30a8ac6c2e8ee87c2cc7662c2c0fa54c2a83004c2a5d33ec27bf6a5c27ace68c27685e5c26f82cdc2649b58c2564ef3c24922a1c2489278c246d71ec1e03e3ec1b675a6c17a2ee3c1562d22c14caaa3c148bce3c13e19a7c0cfb8e2c0cbc1de
  | 6, 41 => 0xcfff686fcff24427cfe88866cfaa2d56cfa98b19cf8d8a2ccf5eaa03cf36d67ecf10efaacf01e5e5cef695b4ced3b9c5cea3cb33ce949836ce8145c0ce73d085ce5f90d1ce3f9766ce3db480ce0128bdcd736896cd67098ccd5d0c97cd594ec5cd32ab86cd2ea274cd285468cd024f91ccd7b98eccc7baeeccbf0faccc9047b2cc8bf855cc7bd11dcc60f605cc13f7f9cc09d104cc083addcb7e5050cb58071bcb46c2e2cb26f192cad5cd5ccac5fa03ca93027bca3b1101ca1c25c8c9ec5b43c9e19e31c9b48be9c9ad0417c97e3b78c96ed764c96d2228c9523107c922488ec904ae78c8bfea0fc8bb8847c8b4286fc899a799c8655fdac85b634ec827eabe
  | 6, 42 => 0xd7bfd387d75288a6d7492560d70c6e44d6f01ce6d6ecfe1ed6daf888d6ce6476d6a28907d64d7aefd63a5543d63a1228d61e3638d60f57f3d60d4d8ad5f3a9ccd5db2326d5cdfaf1d5b283ded5851a87d584f857d5525430d5317f5ed5263942d50fe168d500dc88d4d1b38dd4bdb632d471a893d44cdc8dd4416431d43a869fd41e6794d40be62dd3f9036ad3c24054d39ab100d379f10dd34fe88bd34e31f1d34de61cd308334dd305ddc1d2f4be8ed2e47451d2d271fdd254d884d2533dbbd24da9f0d1ef8f5dd1e66df8d1aba851d1a195ccd19189cad188ff24d15d60e1d127fc7ed0fa4a1cd0e5488bd0cce89dd0bb0498d0560f8cd048ea2dd0028737
  | 6, 43 => 0xe3135133e1cc7ee7e1880b62e166f028e1471e0be1457adae12aff00e0e43c13e0aeee54e0ae39e5e0a41ba4e087fc99e047c621e03fb521e010b2c0dff85ff2dfe59e86df997e90df6f2f44df4842a1df4282ccdf3a5626deed0097dee33d90dece8c32debe095fde9bc1cede3e6321ddfed591ddf92d8edd90e4f8dd51bd20dd490deedd1e109edd1a4450dd13709edcbde499dc93b102dc742200dc319178dc11a5d0dbe06c38dbb5247fdbb32886db7500b8db1356f0db0d514edad4fb61daafe432da389aacda18a1ddd9b589c7d9b46e59d94db96ed93d6a63d937de56d9319a63d9035226d8a19084d881c8a2d87c5893d85028f0d7f17251d7ed57c7
  | 6, 44 => 0xeaf2aa69ead97b2aeac705eaeaba41bdea907e38ea7ae9d9ea7135e0ea559310ea420429ea1567f9e9f12f9ae9edab6ce9b226bae9296f40e896c40de82d6231e7f2f4bee7d7785ce7c7aa71e7a6f49fe7a0bce5e7702729e73f9043e708bd0ae6e35b83e6d17024e6ce4ff2e68b95f1e67bc465e677c55ee66e4dafe66c88dee663065fe65b076de6547563e6140be5e5f31d6ae5f1f63be5e21d9ae5b8905ee57b0ceee579eac8e53c6fd6e4f30e6fe4e4ec8ee4c2e4bde4b8ddace49e80bde47a24ece46075cbe44106b2e4222949e421daf6e3ff321fe3ec8ac3e3b84d3fe3ab8912e3a1cb58e382daabe359783fe349c633e33d848fe3334b7ee31da06e
  | 6, 45 => 0xf6628f44f619a1b6f5b2b38af583311ff4d3412af4c4cf14f4794bc5f435e2f0f41fc57bf40d93ddf3de4338f3d754a9f3bcdc91f3ae3ca2f36ae78ff32ec30bf2c1011df2bb3c35f2983835f27c192af25b245cf2490742f1b6759af1683875f1355ad9f0ea5489f0d50640f07a034df0344cfcf019594df015cccef00145d2ef66d4d7ef654945ef4dd44ceeef8177eec36741ee47e186ee0b200aeddb106deda233b8ed9cffebed95334ced86c0aaed824bb1ed7de504ed7ae8daed6eb7feed639ac6ed2b1d32ed18daa8eccf46e2ecac36b2eca6bcc6ec7ee62bec66d2b0ec604b2aec23bed0ec200a60ec01c71aebd4abc8ebba6603eb435d5eeafbfc87
  | 6, 46 => 0xfff3e510ffa84f46ff7fb4bfff6baf27ff232da7ff05b4dbfeeff785feef3415fee471d7fee1139cfea02e20fe8c8c2bfe643048fe55a71cfe15a7a7fdf4a2a0fde7d71afd7be5eefd5c72a4fcef1513fcd62f43fcb2b0c4fc55acb6fc167543fbee1dddfb6faeadfb154970fb05166dfaff2079fafaf29efaa18026fa2822f8f9ca721bf95a800ff956a503f94eb06cf935c741f914f3bdf8affd96f88a0ed5f873e5def870fc14f85d004ef854dd09f840f009f83c36fbf819914df7d7ea38f729834af70ffe7df706eefcf704514cf6cf4574f691e11d
  | 7, 0 => 0x3f28e3f03f17de203e0152903ddb4b703dc30aa03d6b1e303d42f3f03ab0414039a82b70399fac7038d424b0371beab0363f2ce036394a70351d420034d66840330158a030734c50304b6b402f239f602dd3e2d02d65d1402ac58aa02abc2bb02a6845d02a36d9d02999ee902942bf70287f765027d80ed0278bbde026f38e5026a01040255fcd302463e47021d0a60021a491a021284da01dfe0b301c5918801c2144801b3c5c5018e690b015f4010012e2fd6012d94cb0129179e0106364201036d8600fb7f9100ef500600d9f62a00bcc88900a8eff100868fed0081be0a00807cf40079882c0066d120005dac320048bc1c001c26400013b8c20002195b
  | 7, 1 => 0x748e96407333c7d073325e00725abfe071ae8d307160721070b6e2706d5386706d1977a06d133fa06cf00e606c9089806c6272f06c3addd069778ef0694c235068d4b13067b59e4063be09b06233fb40600312105edbb3105deb16905dba0bf05d69ebf05d66d3505d44a0605d36c7405ce81c405b2eac505a7c7630584e5c605840eaf0583d1110560aa7205564430055358370538fcd30535a2400533fba60529ce7f04e9d97404ddb57304dbe27c04d700c304d1814704bf68b004bc825a04b2361a0499b2c104715e16046a52d90468c59c04675516046369b1045b4cb6044d600a04473e9b0436d7c9042355ae041efcd4041cbc310418f3ba03f5a318
  | 7, 2 => 0xaeb10c50adcc2e60ad79ab60acc9fe20acb67d20a8cc0a20a86ba110a75aa570a70a1970a684e4c0a5db90d0a5730a80a5222730a4d74f50a3643350a2fbad00a200d4a0a1e717b0a1c88f40a0eeb570a08f3f709fa490409f9e34e09ebf6d809e4d8df09d41c9d09c1d21c097f4255097df190097b206e09691cef095537f9094b711c093db6800931d2630921977509213d8508eb3bcb08df212708c73dae0895d519089420c9088ec9d5087c5867086df8bb08443597083f66fb083884a1083381a5082f180b0828fed70821c880081fdc840816162107da1e6a07cb813407c6446507c11b0807b8fe0d07af114407917b04078c5152076287e4075ab255
  | 7, 3 => 0xe7964db0e73d9ef0e5db1a10e5b61820e5a0b6a0e56b56b0e4d53920e43f7ac0e4303120e41de8b0e3239d10e29a17e0e26dbd90e2540ef0e1da1a60e0f50970e0a73350df47cab0de050250dde4b6f0dcf7c3c0dc35cb90dbe00ce0db766cd0db5e3d30daeef0b0d8247cf0d5f06050d5e473e0d47c3920d42f2870d3c03aa0d31a8270d15a31b0d0aa8ee0cfdf2310cfc73dc0cdf0e9d0cd494d50cd3e9650cbdffe60c9e3f430c732b090c71a01a0c4cdfcd0c47552c0c3025590c20d2270c0ba82f0be15d200be039f20bd00f4f0b9888780b8d32870b7d8ddb0b7a8d1a0b760dc10b6fa0600b6efc470b6542880b5c18b50b5513b10b4555b20af1588d
  | 7, 4 => 0x1231c29f120fa99e11d9a16611a20178119bc9621194d57e11930a70118773b51180154a117a73a1115c58781150714011466a2f11418fe4112ec5f511161ced1113b4a110fafe6d10b3791810af677910a9dcd810a850b910987933108dfb0010873aff107e292e10716baa10709f97105ea159105a4bc710494ce71039159510338af4102f57db102d5d29101cf310101b3e7b10185546100c90470fec467f0fe4caca0fb9a7030fb89c5c0fb172a50fa0aa040f9f8c4e0f7def450f7855430f66eb650f52f7e70f49ff2f0f36d8dc0f2e5edc0f27c0310f27162b0f07ff480f078b560ef2837c0eeb6c4b0eeac9300ed4fd100ec0af850ea5f8f20e99c4a2
  | 7, 5 => 0x1666fa99165fb78c16507ac01635ced616211972161dea57161b607615f9d19d15d7393d15c5698315c20c2115c0800a15bf0bfb159715631585bdc91585b98815613a261548cb761514a82314fdc99814e20fca14d57a2914baeeb414b7c4bd14ad9997149a4ea11497f66d149019341468a35c145fc26f1454aa95144fac53143e0bed14393080142c65ed1429475b1419704e1410a821140467c513fda56313cd1cc613c55acc1396498d137288841357233a1345c7c51344b6691332ca01133297bb131ae8cc131100be12f372f412ed65f812e4725112e220cf12c4927312c28da81288b0461280a9ed12766d0912491da212461ce1123e02a0123241fe
  | 7, 6 => 0x19f1274919e4b47719df655b19d6e25419d02ae219c8956c19a9e0ba198525b41978807019729319196c97d4195e4838195708111937e4e01929eff6191c880718fdd4dd18f4e10a18ad96e318a05fff189eabce189b54ed1891a67c188d1cdf18847a2a1883ea011882c7a118828941186b8f5c1867f91c1862384b18469b1f1846036817fb637317c89cb717bee38a1798af28179785341795353d1782dbd41779713017704261176707ad176408fa175cc03e1747ce401742439f173eb51317345874172babbb17221cf7171e0abb17173f3b170719671704b1e116fec81b16f8c3a616c7550716c4ecbb16b303a416b0e23816a0d74d168319a4167ebc1d
  | 7, 7 => 0x1dca328c1db188931daf8ff81da432d71d7f0d5d1d73635b1d5b21981d5797851d4aab2b1d430e0f1d33ab5a1d2a12ce1d1ff9bc1d0a11ed1cf35bee1cb356241c9476741c933acc1c5d27101c54452b1c3e9a191c1582c51c0377111be4486a1bb5e9021bb5a1481ba9074c1ba767941b85e2d71b7a5ef31b6ec2281b6db4001b67a0b01b50f3c41b506aeb1b3b1e981b350e5d1b21b2e61b0c122d1aeeab4a1ae7f6a81adb9ef91ad413771ac9352a1ac1d9641abc89fa1abbc8c91ab708871aa6dcee1aa51f3a1a9a638c1a98ac8d1a8db47d1a89065a1a81412f1a812e9f1a51bd241a35d2ba1a0fd8341a09085a1a08755d1a0397ba19f656af19f32afc
  | 7, 8 => 0x226831e9226708832254b62c224536c42240400d223fc74c2239762221d7edd5219fa33e2185dc37217bcd7d21677a512161b76a21525b97214cd0f62142686621125065210d89bf210940e420da045020d1d0a420c36f7320b6d82820a0bf66209af8a120814bc42070a08e206d00e3205bd93620466aa6202b40b21ffe9df61ff7f4871fcadddc1fbc4f8e1f99b2961f8d88901f8a507e1f7674491f5480551f2a40481f0bc2ef1f020d2d1ed593121ed4ff221eceb30c1ec782ee1ebc9cbe1ebc945e1eb6431d1eb4212a1eb04b891ea89fbe1e9a33da1e9229861e30d5a21e2e0ffd1e15d2121e06048a1e0058df1df73b821df5c4f81df4fadf1dd9276e
  | 7, 9 => 0x26ab2cfb269da52c26931444262d9bb0260f3a9b260c457a25fb5ca025ebd67325d52d1425cfd12925cd4ba525c7b42e25c353c425bbaabe25b7586925acd12e259918d0257aae3c25722e072563fe19255eaa50254c1b39254ab82f2547df0e2543845225321eef24e67c9824da8a1d24ce7c8c24c9c37e24bc32c924a13d9024842701246a0b8a245634cc2448a67424456284243c8046242eb236242cd30824236ae3241ab45a23efb98523e0ad9723cc8ef023cbd40f23b937bf23a8da94239bbb672394a64e2391ddcf237b121b2354fc282343251b231f6da022fce12022d42c9422c74fde22b80d8922b12ef022a39c5a22957b8d229453032272c853
  | 7, 10 => 0x2a8f35402a5f79ad2a58f1482a525ffd2a42670a2a24bd872a18cbf32a0b99cb2a09727129fa197129ed257129e9ff2729e6997f29e3d32f29e3b27629d6088929c23bf529bfe79b29b4905c29ab244429a451e0299ac61d2990012d298c43fc2984acd3297400f82963dc9e295f74a6294ce4fd29368a86293016172920d6ee291beca4290dc98628ed953f28e8dcd028e6e8b028d581f528c3a7c328a401c6289b69732898daa028874da7287e885d2879f0632853d837284cca4a2817f98f27e6ffda27d9aabd27732c8a276e0430275c72f527559cfe274bb6b2272f0ca9272e2aca2726dd47271f873326eccb5626eb1c2526e77b1b26c65b7f26afb6da
  | 7, 11 => 0x2eee21292eea7b052ec3c8822ea15e5e2e8624512e802b212e7b90e72e762c442e6f28362e46958b2e281f2e2e11824d2e0ca6df2dfd8d012de7e42e2dc79c922da2fbfc2d9765ac2d7eac952d5b5aee2d4ca52a2d3f3be32d31b1902d2b746f2d2855a72d217b042d0b08af2ce31b062cd278512cba5f7d2ca567442ca409f32c8966e72c8171932c684dc82c53bad92c2a2fcf2becfc142bd7a1ba2bc790652bc0f5082badbb732b93415e2b8962062b7c4dba2b76f1cf2b6d142c2b6cd6e72b68f2ff2b56d4512b4b38f12b3e9fc02b351a482b3290202b28e70a2af1bccb2ae3339f2adb479b2ad101ba2abf74ef2ab68aa92a9ff2af2a9db1492a9ac7da
  | 7, 12 => 0x3491d9d4346829bf3457b942343a2d1a3431931833fcd3a833cecddf33c1281c33b962c533b8069c33b2c29e33902a3e338d14a9338667d23376765633757d2e337449243344a17a333fecef3326806b331ca96c32ea1fe932db07dd3263fc8c3247dd8131d4878031cee67c31c1c6b331b98de031a6d762318f49d1318301a1315ca60d315c3807312a15dc311656bb30f28d1230eb3bbb30da716d30d3ff1530a899e3308a8d7e305bb16e3057d3c330445d78303b15ee303247ff302f8f99300ddcac300d73082fe666d42fc80b732f9ebac62f8a59b22f81fb5c2f6f918d2f4888ea2f403a662f3410e02f23f8c02efea4762efdbaaf2ef56d762ef4d836
  | 7, 13 => 0x38c12eb93899b8e13893beba3872f20838605392385d52d1384ed6f0384ac5ae382d8f77382d8de5382bd02d38212d1c3805db1037eb4e1037e0dee137bb361c37aab5db37951af1377c24393749f8bd374100aa374075b3372e116b372dd9b2371f939c371b197a36fb12e036f8386a36f2504936ccec6036831daa3675d7493651a62f3633b77b3630c0b9362ed30d362a41203622fc1e36202af7361b13743601d83035fef46935e011cf35b7831a35b6ff9a35ac22d835a81d1e357fe30a3578c84e3572de9c3570a7833564cd083553e2253551ec533551a029353f3678353190af352a1748351634a53502a23b34e9db3c34c4137934b6848e34b1b4a7
  | 7, 14 => 0x3c7df5013c7bdb083c6f81ec3c5fea2a3c4b2c0a3c3635793c2cf4da3c1fe1e43c1d75233c1d2ff03c08061b3bf430383bed95723be695973bb3e5603b9777a23b9517d93b8304d03b6671ed3b51895e3b4f8eac3b27fdf73b22fa393b2187373b1c19073b1824c83b16b5c43b14ff883b0ed6ec3af510bc3ae7309b3ae2a9193ad5b8b23ac39a043ab84b7d3aa882093aa265f23a9bcd543a95207d3a8927f03a8916763a842e223a8301cf3a75749a3a56e1e33a21ad653a0cfab33a0506b339f7320a39ecf84739eca8dd39b6488b39ae5229396ea30739628f2c395f96ae3935d5823929bb1a391f6c3e39111793390d0b5438e99df938d07f5e38ce58da
  | 7, 15 => 0x4046e1d340424a12403c193c403aa2ec400633023ff414543fed7e433fcfecc43fbc80243f9217ce3f8c9eb13f73c4e33f71ddd63f685fa33f5b35893f5640f53f313b653ef2c9303ef14cd93ecd3bd13eb850c93eaaa3bb3e6db27f3e686bb03e66e7ec3e5d39583e4c29963e47b5f33e45de773e4191e33e2e4c473e294fff3e24e9a83e2424c43e098a5f3e066e433e0301fa3e0108f43db3cd263da3be843d95df733d80cdfd3d7b3eea3d6e699b3d5db2783d5b51753d1f58a03d1bf2473d1bc8603d0c03803d0902bf3d089ab23d084ce73d03c2b33d02c2463cf90d0a3cdef75a3cd54ec73cc5c4433cad01233ca9a5383ca233863c8fccec3c8ba8af
  | 7, 16 => 0x451526ee450d58f64508ab2444f53a8844f291c144efaef6449ca1364488eff64483390f4458557d4456962d4442105b4417128d441595d643ff470e43f9671443e26e3743d08ad543cd94af43c40f3743c2fb0343b78a8843b434ec43a5743a437f917b4366279843619ea34328f2a34308e94642fd434042fc4e1d42f9159c42b870d042b7c1be429bb670429ba2b3426c0e834266f78e4257cef0423d725a4226eed84224a1e641fe7a7841fb84ed41be98b9418b272641842d454166f9f7414e7062411de7c5410a22434109dfad40fd5c8940fb618840f9b32640ee005940e13d7e40cbd03b40b04b7940afe27d40ac8d69407d5bb2405d280b4058957e
  | 7, 17 => 0x48f755f048c2b9b348b86baf48b7e811485e935b485d290d4851f9d2482d66fb480d16eb47fe60ff47edb25c47d40c8447cfee0247ccdcce4798a982478f50af478cd288478abdc9477676ae4774ed2a474faf684730886947224d9e4716f7b747119eb6470552fe470414ce46f8474e46f5e80846f3f1d646ebb0a146da15bd46d7d2cb46b09930469d19a04668c5dc4667ffa9465bc5704658c422464f4da1462791ac462101e546090c544601521e45eb319d45ea640945e42abb45d6547545bd00e645a4de7d459ded53459ce939459706d3458efd94457a5b784573eea7455b926b45566e9e4544b0b2452fe808452dec82452aa6e04525c93d4516de6e
  | 7, 18 => 0x4d4246854d4015444d20604a4cf834144ca9aba14ca36c064c9d082d4c980e0e4c87034d4c5e2edb4c5b78404c36b62c4c3481e84c184f274c1021324bf402274b8a38f44b86d5504b814aaf4b5a26174b550f714b4480574b3dd80c4b36c4a04b3476b54b2cafec4b1c33ac4b0e98b34b0db7cb4b053a144afcfe734ae934054ad4adef4ac781234aacdde34aac3dc34aac2b404a8e4a264a74d1b44a55ee204a42026b4a29adc44a1e432b4a07ce474a00efde49f8341a49f0e48f49e657db49c3fc9549c137dd49b6757949b374b8499b5245499a82bd498e89f24980f303497e8ab7495375d1494566c64926880b491a314d4915aa84490932aa49037e50
  | 7, 19 => 0x52490eca52084b2c52083abf5206b0a25206046452040edb51da1f3f51c818e651bb968e51ab0636518ce16f51364a2750f4e59f50e99bcb50d632f750b78e5a50af34d550a37433508168075080dbd3507c18da5073a02550628ac0505fc9a25013ea85500f9d4c4fe884164fcc0b1b4fc7e39a4fbc89ff4fb35b3f4facc5824f9e052b4f961a4d4f91fc8c4f8d78814f4f048b4f47ef4c4f469df04eef032d4ee29ddf4ee201a54ed160d14ed052bc4e8b2d6e4e85bcc94e5727984e40162e4e38bd404e299b034e1341c14e089b954debac594dce2b674dc97f9a4dc436814dac947c4d97cfe44d8562b44d6e7b734d64dad34d6338de4d5ffaea4d5a0a50
  | 7, 20 => 0x56cfe99c56cdee4256bb7e2d56ab938956991cb856711b3c566f09b35668c3645618d88a55fdc57d55f8209255f1982d55eaa36555e1a67255d365a655c1947355b9059155b8ba3555b258ec55abb4085586c77d557b22cb55784b9c556897855566d6dc555ab9345547c2ff55440dc25539a68b552ba3f4552b4f0e552a8b9e550f9dbf55003ca554efd2d154db85a954cd56a454a20c54549be3f75450ff30544a0d4d542a9fec5423f89f53dc75bd53d8282e53c070b153bbb74d5396906b53934cde536efbcd5359b3fb5350cf735302d08c52f519da52eeb51c52d27e1452bc8da352b8d9aa52a95e5d5291c637528cf084527ce9205271f78f5270f6e4
  | 7, 21 => 0x5aef23a75aeb2e685aca5d735abf541f5ab8a9c85a39c8685a2d9af35a1effc55a1ac1b15a18df4059d8d2e559cb464e59b750da59af078759a03a3d597460c8596cd661595bb8d4595387ac594db606594c9aea592d63445926402e5916f36a59100a43590061ee58e9e04758df376758cb110658c7bcce58c2ef5958c2049758bf9fd358b86a8b58b5a95e58a0de18589b9a1a587f17d85874c9ef586f3f4e585f1371585ccce35850979058431eaa58039e4a57f655b757f1606e57d72226578258d0577541b4576f398c576ee2265717228e5709bca35702d8b15702132956fc166256f73cc156f51c3656f3747f56ef7b3656e55a4156dd0efb56d12dce
  | 7, 22 => 0x5ff7ae685fdc99455fda65555fbeddc55fbe902e5faa9ff55f9a1b015f8a40015f83829a5f7df7f95f71edf25f6459b65f6173f35f4b2d955f48864b5f165cf25f0fe0325f0cf0095ede2e6e5edb65df5ed265de5ed1d7c75eb550515eb49bd25ea899555e9855db5e9261925e2074df5dcc475b5da9bec15da3ca9a5da0cdef5d98136b5d97a0135d763cfa5d6ed9405d4631575d10e5535d0c7e285d0ac35f5d0385705d017f515cd337745cd04d1e5cc111975cb2738c5c8704475c842fa15c8048ac5c7255935c653dbe5c64fbb55c2c90b25c0102275be51da25bb9c0fe5bae02ec5b8ebd535b6d16815b675c425b3254e55b26af105b1c8ef75b1ab9a1
  | 7, 23 => 0x64ef015364b5915964a6cc16649ecde5649bf68a647c4de66472a5f86459fc476453c4ab6451371f64499c766438425e6426bc2b63e3603c63e20f5463bbea6463b72ebb63b6134d63a3550a6388fa42634fbf686347ee95631c8f1c63198e5b6309a47362d91c9862adb27b62a89ff7629e55bc626b3d6b625042ee62415fa3623567bb622d0e096205d88361f7222a61d9161e61c7627361b1cdef61a38c44619f0674619450bd618ce7c6617a36ee615f992e613212d3611ac3e2610ac7bb6108687260e5b79460e222f960dd91ac60d6c195609c15fe609ba71060995c9c608f820d605f5b23603866286030d05e602a80b9601ec2ee601bc22d601b56c6
  | 7, 24 => 0x69706efc6966550d6941c3d3693e0e7b69273a416925337d691974e26912b21668fa1d1868ee796368c6df4d68b557e768864bfc686b0ce2686279fb68562498684e45316844816968377a74680e2c44680c1f1067f8c41b67ce1d7a67c52b9a67b1fe6f67a1484c679c45596793b30d677efbbb67796d5c6772bf216754e5ff6727312566f87fdc66e751f466d5e2bb66af1a9a66adcb0366704cbc66606e58665c40e96658320f6648c29f6625159d662141df66207dff661bbe8c661ba8b465f7ea3565e93dc065e0eba465d13b1265b7520065b4e9b4659a57926584b432657250846549d0966539ae466527640a652738366523238a64f2021464ef0a7e
  | 7, 25 => 0x6e0368886df347416df20a266ded6cf96d8340c86d75416b6d163e776d10ae496cefd97f6cee2f236cecc31c6ce7387b6ce4f7d86ce3180a6cba08316ca5bfe46c69d1ca6c6660156c6054956c4819aa6c391aa86c2c2e756c2278c76c1a0fc76c0ecbaf6c020c5d6bee0e686bd27cfc6b9ca6a46b7f598e6b6c1e076b2e708c6b2632006b1521056b0fafc66af2f3f26aefe1a56aeee7da6ad9b6196acc9fed6ac5e7666a8a91266a8773836a7bb2e16a68939c6a5e2e496a137e5c69f621f769f1534569ef6d5469e3277269de091c69dd9a8569c1909169bc6b2669b624ad69b5355869b2fcf269a7bc7269a49fdd69904ec9697e2f56697bee1b69742fbe
  | 7, 26 => 0x73ff5c9c73c42ac773b59d937394db89737e50ef737e297e7357c994734f987e7347d353731d845a731b3b3d73125d12730d940f72f63e0772f0dfcd72ab5f4f72a62222729b2e07728a2c6b727d876d7268ad4f722f62307228d63e7206812871fe46de71d23d3571b9021371afb552717fbb4b7166f2237157057c710c958c70db175f70c1f59770ae0adb70852d377060cb4f70383247702759d97008d5c36fc55a3f6fc070c16fb6b01b6f9d96116f7b151c6f7674876f5fbdb46f5cfddc6f410cc96f0b51f16f014b916efa45886ef105fc6ee652c66ee52c866ed9bc0b6e9fdaee6e94d94e6e6d63766e66b58a6e5da7876e3d60666e22d0096e09f0ed
  | 7, 27 => 0x7a20f4487a13631a79ff987879ef6f1079d01c7179c53e6079b62842798eb26a795f695d795984b5794f76a67937c4ba79227995790cff89790cfcca79096e3778f708f978e7729778c5301a7881e2aa786246c7785ddb12783bf7e1783b9ab0781ee0f377dfd53c77d8b58c778e15127776ddad774eacc1773a9c7c772ed44576ed7c9676dd16df76d0c1e376cc466276c90d7d76bdcda676bbf7e376ac34e6769d11b37690306276772ab27661e72a7639f57f7607a4ff75daa95075c014537590c5d1758c4baf758859847579e84875603d34755f4484755ca37a74f44fdf74dc14e974ce1061749df1ce745af8cf7440f117743129e874303d027419a07b
  | 7, 28 => 0x80e326de80c929bb8077f719806c43f7806943d1805bd80e8050a21c80430307801d82cd801826e27ff4bcee7fe4eb627fd5afdb7fca39d47f6c93bd7f1dbf9e7eee8de77eeda02d7ee843c37ee39c1d7ede64a67ec9c7b37e5eb0787e4140607e1ad5ed7de5e2f37de371ba7dcb8fe07dc564247d9e80da7d9429127d4536d97d0f38987cf70da37cf5445a7cc5e10a7ca092e47c9f7e7c7c8e74367c791d0c7c6e41527c02c2c77bfb05a87bd8a2127bd5540b7bba054a7baa5c767ba844317ba6e0cb7b8055d47b5c0db17b50ebed7b3759e07b31925d7b0dfe0b7b004b347afe8e727af265c07aeaecf37adbf1c57ab47bed7aa767ae7aa1dd0d7a7f38a3
  | 7, 29 => 0x8761e10587565b2787448818873a6b2d8728a8e587070f3186eeb15286d265e386b04920869ca7628687ddf0865df7d086453eb98643cd1886412037860171a285e80d2885e12abf85cc507f85646c2b854ff90b8511a84584f0c1f384eb872d84eb660884e9995984b1beab84aa34ef846da0c0845b963e84366cf784283860841531ea8401ad4183f6625883ea46fa83da331583caf78e83b31a7d83a3daa08396fb72839170d1836af12b8333613283324e8f831e5887831b4efb82a8ffa1829bff3582938e088292963d823fe56f8236f38f821875ff820ee789819c32b2819b4b088166e7758147aab08130b7408128f3f38113c9b0810cd4e880fe077c
  | 7, 30 => 0x8c8473f68c823c608c764e5c8c5fd6378c4cf9f68c3afb688bd8ba188bd60d088bc6b8af8bbe4dfa8ba351498ba1dbf28b99d0bb8b793b1c8b6341d58b6254468afce0bc8af0ef9c8ae0c1b18ac1d3288aae01628aa5b41d8aa2abe88aa0297c8a8858d78a7a9db88a65435c8a5a819b8a32a81289f179d389f0a80089d75f6489bbbd26899aac428966f558895e90358957b9a1894e9e1a8938dc35893046f889272eaa89148cd3891430ee88fc1fa188cbf04488a96cba88a7d8db888e4ab98871d1be8869664f8868402388528c25883db46388086e3787f8fd9d87f27bef87ef3f0887d4a50f87c5369a87c248c387b79bc787b698fb8795493687872d38
  | 7, 31 => 0x935bb2a1935241a4934ff48a932fb4fb931d74079315947b92c9bc5892baeec892719c20926dcf8d9231a2e6922c1845921368f691fddc5f91e9129591e1923691d7069f91d39d7891b5d0e691b3d82e919eb1cf91971182915a2b249145dadf91355c899129830d911fadd9911a9092911505f190ed9f7390ca31ab90c68510907751c8907147ff90454f50902b7cc1901c386b8fc42ec28fa77c5c8f7368a28f648a5d8f4ddcde8f2eeee18f295bc48f006ca28ee1a5988ec5868d8e581f8f8e4b49138e26e5f78e12a5468e032ec18db06d608da850658d9225708d437f5d8d3aeff68d34061d8d258eab8d166cbc8cfc787e8cf0a16a8cc137f78c9e95cc
  | 7, 32 => 0x9a2473ae99de926299ca079099c9a77399b4927d99b1d5d8999ca1e9998613de99590cbc994476689937be1a9933d002991be7ad98f7cb4098f75e4d98f04ae198c6f09498bec05598a206619867286b98386ffa9805667197c7f16797bc239597b2b6ac979e95799781008d977ee2ed974e5ff89712bbba970e481796f5e57696e4c09796c7177196a6ef8a9666e3d39662c0bd965c958996444fef95cf505695c9546a95c3b19895bf9f2e95a7389d95522fc3951fd244951cd18394f0f1fb94e3c21494b2c7f494ad27bb94726a8694603ffe9406db67940012bd93d80a1593ba148c93b6579693a98caf93a32479939c8143939bbdd393892e1893702416
  | 7, 33 => 0xa116a24ca10e7670a0f40bd4a0aa8b07a093fe70a0855b69a04acc1ea0230024a0195ee5a006866a9fe8dfc29fd830da9f7bf9f09f444fe89efac1e59eeb37c59edbbf859ecc83fe9eb1c3c19e9958369e4840d99e33d4ec9e1d00c29e0d47ce9e0b42d69e07721f9e05ebda9dfb72369ded70949dd97e959dcb0a669dbd5f8a9daa7bcd9d8276e99d1ff4e99d12b9ba9d0fc2b29d00bb7c9cee05e09cd1e6d59c9c94279c887de89c778ff99c5cf55e9c3461a49c2d39779c0945a09bf290959bf197029beebc129b9703f59b8d866e9b6de6a49b543ad39b1e61149ae77c9a9add3dcc9ad9e68b9abd173f9ab8455a9a4f11f79a43ff869a3d974f9a396e7d
  | 7, 34 => 0xa9fd964ba9faaec3a99fc019a99e4958a980e1fba9744f92a956783ca9536d8da901ecbaa8fb8224a83bc868a837e8f9a7ec13cca7e1a131a7c2c467a7b59551a76b4f4da759c07ea7220cd9a7153f15a6ff52c9a6e937f9a6a8cd61a69011bea6668c93a64713e2a63f4fafa6365dcfa6350d97a5ecf5e0a5cbfe5aa5c7071fa596fabaa58feb59a5753ccaa501b5f4a50155e6a4dee14ba4c294cea4a067c7a48b55b1a46f45c9a447dcd3a4426d47a43630a4a42ead94a3569a00a33be304a32cc526a317fe4ba2e4d54fa2abd7d4a25d3cd5a22a3555a214873fa1f93736a1e0c371a1d66814a1b60c82a19ac5dda18ed7a9a1896a60a13b2dafa1171297
  | 7, 35 => 0xb24a1316b247dec4b246462fb214482ab1f1e989b1d69c67b1c6f412b1c62e7eb1b90588b1b0726bb1aa0f73b1860e00b1838f47b1687043b167703cb135d172b10bd7a2b0e3adc5b0da6afdb0d4a9b6b0cc2747b03b1c5faffbd78dafd5efccafcd8ea5af8fd243af86754eaf78d4d7aef8c5b4aeda514faec114e0aeacd1bbae882697ae7f97b5ae7c8ff5ae7a07f8ae78eb10ae448bcfae368c74ae0e0b74ade2d898add0e6cbadcd7a96adb4c7c0ad9e6328ad553e74acf145b3aca5b365ac8550d0ac106e9fabc7eafeaba7945fab8b7554ab80ac77ab7b52adaade7facaacb7f58aaaa4cddaa86d460aa79c440aa7278c6aa439ad8aa36d687aa164d5d
  | 7, 36 => 0xb999dd9ab96cd53bb96bafdab961ac86b954fedab954afd2b949177ab9357e1fb9238bb6b8e55512b8c0e191b884954fb8448a1db8388016b811bfb9b7e923a8b7e1be95b7bc432ab7aad986b76f2b79b75d2cebb758a4ccb74b5560b749d50ab73f04dfb735745cb7068388b6eca848b6e70703b69745e2b63e8ff7b61336b6b60faad9b603fb2fb5ff4747b5e54624b5e0fc76b5c4dd6bb5b77e2ab5b2d2b7b596df42b5902909b587a3bbb56ba7adb532a2ebb52c4562b50569dfb4ef7ac0b4c95c87b4868a20b4800872b4325b0db41a7aaab3b21b31b3842a74b3686ebfb3562109b34d471eb34b9406b32a9fbab3156a73b2e14a9ab2e0ea4bb28503be
  | 7, 37 => 0xc2239949c20855f7c1b50b87c18d7171c1732924c12326f1c1009540c0bcc3eec0b1ee4cc0797384c053985ac0324461c001b137bff1fef2bfedc349bfcb1458bfc70d9dbfc68abbbfbde806bfbd57ddbfb0bb14bf949c09bf53aa01befa3b98bee4b902bee0634cbeb9a4c8beb2df0cbe8ef73bbe7de424be41e438be408743be38e2a8be381453bdc16ffbbdb59ca2bdb4a5cbbd6288aebd5d4066bd569d44bd1bc22dbd17c943bcff855dbccd3c32bcbc62cebc58e120bc3cc215bc373774bc1d1430bc0c6984bc053431bbf5f8aabb67b744bafff6cfbae6efd6bae5ac12badcba32ba606b29b9fb3ed2b9e855d2b9e15606b9a901a3b9a8b51db99b2aae
  | 7, 38 => 0xcd8357a1cd67098ccd66c0d7cd52d7cdcd36b8c2ccff62c4ccab9be3cc5b6dadcc223a60cc13f7f9cbf80a39cbb5f042cb877e07cb75ee22cb60b56bcb38938bcb14e67bcaea07e8cad5cd5ccace142acac05273cabe2c2bcaac2943ca8da38eca8758d9ca464d6fca3cd1b8ca231b05ca227f14ca00bdbac9f0a725c9a1b16dc99664fac94bbf5bc93615f1c8f98b0cc8f15faac8c574b0c88c5676c872647fc861da35c7b58e37c7a338ecc76aca4fc7434bd8c6c6f66cc60e6cfec5e00c1cc58fd823c58ecd53c5663109c54f3feec53063eec4f2c099c4ec3913c4db0f03c4cf2a05c3ea553fc33a8828c2b7e569c2a83004c2a10e8cc23e14a3c23b13e2
  | 7, 39 => 0xd7e831d4d7e768cfd7aa2e41d7899138d7806269d757e5f3d687bc3ad5e404bfd5e2b58bd58c732ed57f7a4cd54ef1afd5387ee0d4f171c4d4a6262ed494c8cad478a9bfd464e24bd461c383d43a869fd430d163d4177e11d40be62dd3686f31d31e59f0d31a5496d2e7866cd2d79b92d2d4b27bd2b65212d2a644c3d284a6cdd23e3544d225fb81d21d77dcd1d0005bd1cce4d6d1c7e360d1966206d18f4277d14874ced10f7665d0b92cb0d0b0c27ad06f0e94d06983f3d0649f16d0473762d0153ee5d008a737d00843b7d0001855cfb40ebacf8f9fa1cf3dbcd6cf250ce3cf206db6cf017656cee27a34ced35d33ce9c234ace4016cccdefb0f9cd9f0afa
  | 7, 40 => 0xe2e12962e2b90f08e28ec4fbe21e4bc5e1ff6e59e1f93430e1d53b30e15b1b41e1560784e11b8fede0bf8fc1e0b90e13e0b0c46fe0a810e3e046da1ce03aac16e01ced4bdfb96348df64888edf4e7014df4d0df5dea7bce3de9849e3de590178de49630fde3d874ede379bf6de19326eddbc8b86dd6d2557dd27bf43dd22f5f6dd17834ddc8e32f7dc6a6cc4dc5802f5dbff3966db96031edb739af6db592861db009f62dac68285dab95c9ddaafe432da5e734eda2d7999d9e0ee8ed9c9159dd9c499a0d9bffc62d9bc9de8d98f9349d9799befd95b107ad94804e8d9035226d8deb906d8d69c0bd8ac4d0dd89dfb22d8961c4ad84a88e5d825c4b2d824a997
  | 7, 41 => 0xec5925e5ec455874ebbca6ebebb08963eb9e1ad9eb8c79b5eb75c9ddeb538ed2eb4b89a9eb09f8b1eb03f5d0eaf2aa69ea7c630aea5edef2ea3af949ea0294cfe9f9c2a6e9f12f9ae9e77a5ee9db9815e9d5108fe97494e8e90be174e8e0e302e863de32e839fac6e7e5fb45e7b6c98ee77fcae3e726ec1fe723eb5ee71eb1b3e6ed781be6d3c175e6a87a56e6734139e6432783e63a1ffbe626c786e5f3eb6ae5f2c308e59a4bdce567ba23e54e6e14e542f83be53c6fd6e529538ce4c8cbf0e4a63fcce4794144e46f4b18e46bd641e46a05bde42f4a4be42ad462e3ff321fe3e31314e3c93ac8e388d697e366bba0e356e2ffe3501380e30df211e30980c8
  | 7, 42 => 0xfd71972cfd48911bfc64bceafc63f97afc2dfd0efc14f385fb8a6d0cfb842237facd23e9fa2822f8fa00f519f9f4960ff9bc2ef7f9b5e0ebf98e8cc4f964d1c6f9554771f94c9c2ff91dd435f8e47412f86fb803f8195c5cf80bdcd3f6cb6a68f68e4a3df5fc63e7f5faaeabf5e8eee2f5afd511f5994511f57d0e18f54d7692f54caf9df4e8efd1f49e48aff47bb461f4714b71f42414a9f3f82decf3a77070f2efbf72f29b5bfbf248068ff21bf636f14b850af1348f5af131a1f6f0b5398bf01745ffef767b0aef6d81aeef66d4d7ef35bc87eec42ba5ee1be106ee072dd7edda3726edb699ddeda233b8ed95334ced604626ed5d4565ed080e8aec8a08b4
  | 7, 43 => 0xffb86463fea85002fe971ab2fe88393afdeaed64fd9d02e8
  | 8, 0 => 0x12fd05a512d88d1712c7ac7e12a036a6128177ed126f593f11f546a611c9fc5911c471b811b6e00f11afac1a111d5c611106cdc710eee49c10bcd6ce109989db101b3e7b0f970d4b0f49ff2f0f1c517e0f16c6dd0edbf9e70ecd7e060e9187990e62c7b30d359d660d31a8270d2e3d660cda57470cd4669f0cd29d6b0cc838990c11c00d0bedd9ed0b5d6d290b15b6280af1fed60ae68dfb0ae213d90a9f6c030a4a180909efeca509c8d28f0907828d0901f7ec080127790790ca2a07852a5a07695452075d3abb07540f0806940e5504e56c620402104d03e5727603490f6b0346c6ec02cb099501c0cf2f01737d8800f26ece009cec3f007bfa2a002f4827
  | 8, 1 => 0x24fd448624f1d90e24ba3ed62492319723fc0e4423d4986c23937e852358f6eb225227cd224f4f82220a9a9b2209c1492205790021da3c2021a9023c21a3779b212bd5322085ba6f20321bce1feb40ca1feab86f1fbe639e1f505e561f28e87e1eb180c41dbf2e791d42c60e1d0c61251cc1ea541c91f0b51c7f660e1c02e4e51b96e8611ac1d9641a52295d1a4426601a28899f19edd2a919b15e6819959b0d194eea6e193ae9061917953718b98c20186b8f5c18097fbf1803566017fdcbbf179ba5681703b38d16ed45d516c885cc167ebc1d167506e116629d12147387c814445611141f8fdd140ddc3213ec0a3313b478a21387a9d5133606d9131d3b54
  | 8, 2 => 0x3e0800243da3a9703da141243d41059b3d37695b3d0bb5b13d084ce73cec2ddc3ce7d84a3ce6a33b3cc117773c79d3023c05e1c63b9517d93b8c25f93a9cdd1a3a97ffb839983571392a12193889bf72386dc675382614fb380b1a5e37fc88ca379672ca376a4f6936aa15773578c84e34d1c21a34bca48e33e83ed833c0c90033513a6032c96d1e3263f9b8325ea0a131c32ec331b30d7c315f0dca313507a630a6803d307f0a653069bd2d2ff1212a2f21b87a2f1583e82ee5f83b2ea7d59d2dbb214e2d6782ad2cf45da32c4612372b7a0cc62b5379482b384c9529e93d172990644b293de18528f2496d28f185fd27928aca276f815f2639e61125720095
  | 8, 3 => 0x53fb90b353e9ff7853e3298153d9433553ad13b6533d435d532b31af51bfab725111b38450d632f750ba5f8b50a840dd506e3a1a50637a81505960925046c4424f4e6d214f2308104ef5be6c4def43ed4dda5d794dcff4e94d2e4be94d2885244cfebf194cd3f7294be20cd84b550f714b43cfa04b3e44ff4b36c4a04a93910d4a0c99e049e5240849d837ae49c137dd48a30f484749554c470ecdb2465f78f845c5716345a22c60458b616044ea489044d38feb4488eff643fdcee443dd8b4143cfd02243a4cbbe438c549e42ed440f42de074342a809fe412582f0411da5b740f62fdf409e34a4400015073fd242ec3fc0243e3f521ef63ed6aa253e0da1cd
  | 8, 4 => 0x6d7b8cdc6bf5ec266be3cd786af4746f6aeac5db6ad542766a8b03dc6a314b076a0e5a8069904ec96986998d690b81846874221a67dd590167360e8c6722ad006716b47367108e52655e0be1655be55d64bb1a686448c29f6438425e63ce023662a89ff7628c80ec620d6f8d61fe340661c88a10611f665760c081b76013f4556001d5a75fecffb25eec2d245e6214035e56e85e5e4f53365e471a635db7a25f5ce560465c5597f65b919bb95b7badac5ab5abb15a9a33625a24f22f59bf3e13595bb8d459428c4e58652e3d572b3dcc56cff38d56a65876567ab1f456752753564fc878562852a05619d07f55da718055b00d5b555e780a5514da2a5400b90d
  | 8, 5 => 0x86ac8c4885db428985b3ccb1859d96c685776cca84fccbd184d0ab2d84cb208c84135e958402ce37838f9fac836a9b7e8355f02483490ab082fc96368260f229824f20f6824ebd768246921481f4635f8129707a7fbb0c1d7f82a65d7e67abc27c40e7c27c3a52057c1b05047b7c8fb07ab727867a7938dc7a6a09bf7a51c30479fc07f67985c0977937382478a5dbaa780ed732779b444e7795b9ad76cf8eee76b73a4776abcfae7651891875910ad37584e273748bed82740279ad73be14ec73a4843a739f2b397391a15173793d247278be2071e3fb2171cfbe34712a2db970e422b070c45de3706ffaba70519bba6fef2b266f9675c96ee55b736d97aec6
  | 8, 6 => 0xa1ea2ffda0bdc985a08ce91fa0643912a022680c9f9b20929d3b975e9c08a19f9bed4a379bea8a5f9bce994c9b87d20b9a80d3c49a02cdee99fd434d999e3acc9974c4fe98b9baf897b3be8397ae33e297a2ad88977c745d97181da9967edfc8960bbbd995cf505695cb9afe95ad355f95a7016595546bd094dbd1b49452b81d94213f90941bb4ef9406f9df92a935379244de8391ffdd07917f8e9790dec3a2909436918faa1b9f8f9730f68f66a91b8ef8c9ee8ed4acb68e3118c78dbf9f568dba14b58cb80d3c8cac4f718c27a7848c0b847c8b9a7c8c8b3625d88b2532c58b1d15ca8ae474e18a713de3895dd9a188f2ca41881c49d687a8462486bb2776
  | 8, 7 => 0xc74aa3c2c66c1ee5c6579413c492f2f4c3dbec7bc1ad5ec7c0edcc81c09467eac016ba9bbfa320febeb9a4c8be769f18be435d69be2c3e52be26b3b1bda29274bd541193bc00f525bab4727abaa031c9ba11faf3b9c192a0b93140c9b806c79fb72db5ffb71d7a82b5f481dbb5c668b8b536f93db535655eb4800872b40c0b47b3ef6d88b35ff266b19f34c8b0316723b01efd54afe37ca7af3bb977af359018ae6ff2a8adf473f8ad70b361acab5189ab7128a0aa70fe3da9536d8da92e1f67a8fc3611a888922ba837e8f9a7de7870a7697e48a72f6990a70cc526a64e8b36a643b4c5a5c5513da50f6f2da4c92733a404d723a37b0919a304b735a26835d3
  | 8, 8 => 0xf98cef47f9392866f8037aa5f79ce85df75ba0adf6b00b97f3f2f90df29bf981f26d989ff1dccc71f179c596ef2e9b0feecba126ed070007ece24713ece124ddecdb9a3cec4ae460ebe13684eb406b8feb1c83beeb16f91deace13c6e8c4c3f7e892c0b4e680a6d9e5d6a3fde4386609e3cc9162e1f93430e1c02f6ee03fa7b4decfe0a6dd91b2b0dc1c8248dc06615ada5e734ed9e2caf7d992242bd80e38fad71460e3d7000549d58f793dd45050ead41e6794d358ca24d2b37aa2d2598addd202c94dd118e234d0c3bd27d0bc3a17d0ab1f49d05c4bd1ceb7c1d8ce16f6e3cdc8ba32cda49f1acb78c448cb694c08ca94fea2c9ad816cc98e47ffc988bd5e
  | 8, 9 => 0xff652815ff33d146ff123350fe7afba7fcf71076fcd4c3e5fbadfa39f9f4960f
  | 9, 0 => 0xf61649e1eab44034c68acfd0c43bc065c0a94172ba47a138b158ad0fa42346308302b3d677cbd18269904ec969742fbe4e31041e448b58423e51fe3b3ba45360358f846f242a74e0196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x64b288201c80c000008502080e02c00a228203604c9410c0406e01920b20880cc963105411019800302c64a033241a4100e406ec20a0b20880c1e264d4411018000d21007182f64c0058c94062a9926002480d1514016325018000000040082764c405908405002a042980602000000e20081000600244298080000048c0201002a062014601d4605040090183aca210072028000005908202e21b20b21080a00000152408080000000400818000003880203caa106201c80a0010016420c08004282460180e5480048c4400
  | 1 => 0xec9800b20880dc0364164110183ccaa1062202b2504300064062e0320b20880c000008001880c00822280118300108058d03056c9920b20880d1d0505004901baa600aa09203654c9300124068e9922818080c000000000840d3a8602c28203140580541240600000480244041d4601614101992600a809203760c9410c0406820040b19280c000014542080800c0a08011830000012408203002106201c60a1941114019019928602c28203000d535108305e0232648a080c000000002040c00ca21007182c3050058c9406
  | 2 => 0x1b08418860a0000085008805b88202c64a03324c005904406821800b19280d18644411010182ac2a10032028550400806406eab008200c80d8114150325018000010001101c74c91400e4064e9800b20880d400694141101b3a0922803203075944100e406ac9920900c80c1924016415016b20702405202a74d441006406003288201c60c000000802880c3cac824032031044005904406000008401c4040000816410c18328202c20a033501a35508405649b20b20880c1941006039019882c992822036550101812406
  | 3 => 0x208348201c80c0000000030404b864a0860203304c0059044060002a8401c60b5930012019018b8c8992602030000005890202001b042a1060b846011501901b826482c822030010415002306001204a01c60b413241641101bb2a002c82203654c930006406a2034a2a1080ac531016421017802c9928220307406059084050e834a0a0880c193001632501a3a648a001203764d0058d1405002080b19260c1d068d5411018000010204101e559432504406002100301c60bd94101641501ab20302405202974c105904406
  | 4 => 0x648980b20880dd56045004901bb26a02c82203474c935050406ec192808a080dc1650c9411018b8ca980092033741a35504406e020a0b20880c00240d0038c14000000000000a74d8059044060000040900407040694934101a08a002c64a0300000000000026a9928200c80c1914012039018006202c84182801953100e305208040b20880c1d651080190142a649aa09203001084500e305a0a000b0a080cc935016411018328202c64a03000002400e202000000400c406000000002840c3c2c22a602030019531012305
  | 5 => 0x2e9920b20880cc914054039018b22c02c84202f650550504406a0a080b19280c000000620080f828202c64a0317595325044060ab022802480c0036016420c15b20c82c822035700205904406a0a08a020a80c000000e4208082a64a08032030000000090102003288200460c0063109420c143c8202c64a0306402059044062e0040b20880c1e6550430101baa64898822030000042508202caa086000c80dc0654c941101b92c620a8220300000134802032aa08a019280dc1141140090183a0d2080720300015214c0301
  | 6 => 0xec9820b20880d0431016325018baca2100720293104058c94066a9922802480c153245004901a08ca192012035054005904406ea9822802480c0006941410c1bb26802c68a035640204806406648040b20880c0606908039014000010003102325044500e406648820b20880c0000055240808baca98009203760c95050440682300a899280d5903812019018000000a40101b501a35504406ea9928200c80c0014016404c1a000d28880a030000003808203649800900c80c1e4605530101a3a2082c822030009034006305
  | 7 => 0xec9800b0a080dd93000604901800000006008080090350123050ca080b20a80dd532416411019b20102c82203764c015012406a09800b20880cc930055049018002aa1007182b64d805908405a08320b20880cdd06904039018000000000002079944100e4060c8300b20880c1942094019017b26488282203174c9410c0406648320b20880c1932416411018006c21003182d7504500c94060c8a00b1a280d040641632501b2a0c80c0920356440048064066e8320b20880dd51010401901bb28202c82a0280108320c4305
  | 8 => 0x281800b19280dd5304164110180000024429008010835006305eca000b20280d053250430101aba8202c64a034045045002406ec8800b08280c0054485300c040000218481010081a4100e40600000a29204041d65104009018008c19264182800000480c201ae8300b20880dc14150400901bb264a0860203764c9505044068e8828201c80c194101631501a32c8192602035058041504406649800b0a080c00068d4420c1400000aa841010551831406406000000aa10404414101632501bb08482c84202c1191324c4406
  | 9 => 0x3022a82460c0042016424c14000d2a020983000c0058c930600000002102040010016104c18000000000001800190180a305000b26482460c0010504038c18326a82c822034119441402406e2b22608a080c1d06945421017aa649a8822035040205904406000006a210405d93241641101b020d2080720307898454c4405001b0a2a1060b593041201901bb28402c84a02f64c941002406e2a02648a080cd93601641101b3a09228052028649025006405ec9928201c80c1e564120290163ac299282203274d405904406
  | 10 => 0x144a02460a0010016410c18008c0aa6018300000058c920600192808a060c00644c4410c1800808240718300098454c43050020a4801c60a0041016240c140000000030818018032406306000b20b20a60c000008d30080400282a064983000c94100e306001926a20860c0006454048c18008c12a62182800000000e102001922602460c0040416140c1800c888209183001944340630600208a019260c0034548414c1400c620a82183000003240c201001b20b20860c0014054008c18006a9a8821830005040500306
  | 11 => 0x2282000c60c000000003840400c22a2609830004141002306001a88200c60c0032412038c180082a0801183000d94200e305001922a82460c0006412018c1800ca980031830011932508305002304699060a0062115310c14006a9a803183000003000a2010032a2000c60c0016416344c1800c020a82183000c935504306001b00b20860c0000090340814002c02c84182800000000a10200192860a060c0061508018c14006ca82821830018114100306000a00b19260c0046541140c18006482c821830014005904306
  | 12 => 0x288200c60c00654c9048c18000022801103000c9410c0306002020102460c000010542080800c4988031830001a4100e30600282a020860c0041490018c14002c99282183000d5311043060019220a0860c0045015018c180064aa06298300000130802030023020a0860c00464d4028c1400a2a888418280095140c0306002820b20860c0040544344c18000c02c8218300000008062060000042a104040021508038c14008c98a48182800c95050430600132860a060c0000000000018000722a051828019542084305
  | 13 => 0x22a2818060c0035016410c18000302407182801040080e30600192868a060c0032441048c180084a100718280050150123060000c0b21060a0010504100c18008a992031830000035108205002326a92060a0000104008818008c0822018300104058c53060020a64a0860c0024016344c1400ca0a2091830019132108305000b08a98060c000000204881800649a82818300104058413060022a8208060c00464c5410c18000a8a00918300118314063060032864a0860c0065406048c180080aa0209830019514012306
  | 14 => 0x28aa219260c0035541410c1800ac80c09183001903140e306001820b20860c0025504300c18002a8a080183001590480a30500000000042020056412018c18004c82407182801814100e3060020a8201c60c00054d1048c18002c02c8218300195141003060021a0b12060a0061115018c1800c21a22098300195140c03060002a8400c60a0021508018c140064aa0209830001915002306000000000000a0015490048c1400c812a09182800000300e201001920102460c0046085038c14002c98009183001080280e305
  | 15 => 0x1b20a82460c00164c1410c18002a82a091830011805850306001208a00c60a0041114038c18008c10a03182801080180a3050032a8218060c00304c0048c1800a6aa020983000003100e205001922620860c0032514018c1800ca192011830009913104306003284282460a0003915018c18006a82a0918300184454c0306000342a98060c0041114018c1800ca920091828001945006305003028208060c00604c9410c18004c9a8821830000042006202001926200c60c0015500048c1800648a060183000c5420c4305
  | 16 => 0x1c0900c60c0045500018c18000a9920318300006058c93060022a0a80c60c0041541410c18002aa0860183000000300a2010002a8200c60c00000d542081400648a0071830019532504306001928600c60c00000550388140020082091830000030085201001828218060c0035504018c18008c28a649830005850504306001b2a08a060c00000d134081400a8aa0649830018943050306001aa0b20860c00000c0008804006482c28183000c4058c53060023242a1060a003450c018c1800ca210031828000014002206
  | 17 => 0x40900c60c00640c9038c1400648a0011830001a540c53060002a0900c60c0000108038814006a9200918280190214843050032a8418860a0000108028808000722803183000590480e306002b22620860c0023508038c14006402c649828010942006305000004898040200654c0048c1800000a801103000190590430600000000042080000085030804000122a031830000e25012305001200301c60a00324d5048c18008c82c48982800c905412306000000002420400264d4140c1800648a009183000c115412306
  | 18 => 0x232648a060c0005490018c14000102c64983000000540e205000a00901c60c000010c2408140001228031830019423412305001b2a2a1060a0046416324c14002a804091830019441402306000004801c40a0023508018c1400ca814091828009913012306000320b19260c00644c9300c18000010a60100801181040e306002000b0a060c0006944404c1800868a007183000c005904306000006818840a0014054038c1800c6a02281830005905901306000980b20860c00000c1300804006802c649830011530406306
  | 19 => 0xa00b1a260c00001083108140020a828218300000230122050001c8a01460a0014002048c1800a882c64983000c9048063060023220a0860c0003812028c14008200c07183000c934050306001820b0a060c0065504100c1800c82926298280118104023060021a2800460c0065041048c180062aa0209830009005905305003028218060c0065490310c1400000140710280055104123060001c2a02460c00464c1140c180064918091828004d1310430600000400804060032514038c18008080c091830019510012306
  | 20 => 0xa82a82460a005648c420c14002822801183000580541230600322648a060c0032515018c180026a08071830018550504306003028200c60c0031441410c1800c09aa821830001945006306003202088060c00000d5028814004a92809182800c934012306002304281460a00000000204100003024051828010400806306001180b21060a0004914018c18006a992821830010d1050430600130869a060a0045441018c180064a080118300002150123060013262a1060a0000090310814006480c071830010040406306
  | 21 => 0x21a0b0a060c0035416420c14002a9920918300000234c8205000808200c60c004614d104c1800c49888218300019059053050032a8401460a0045508210c1400ca9880518280119354503060009a8200460c0005050048c1800c08a007183000020180e306000802a02460c0030012018c18000a882031830014405908305002026482460c0024094018c14008c08203183000d535012305000320301c60c00164c9310c18000a02a091830004105904306000346aa1060a00324c0018c1800c2a10071828000035090205
  | 22 => 0x20a60a0860c002348c420c140082080091830014132504306001a2a220260c00264d4048c1800c812a621828010040412306003106880c60a0041016414c180082920821828009930006306003226480460c0042416420c14002ca8282183000000180e205001aa2620860c0040450038c1800828a08018300181140023060021aa220260c0016501140c1800ca98882183000150080630600192a21a260c0041015018c1800caa0003183001883440e30500302a819260c0050540140c1800c8992071830019524104305
  | 23 => 0xa0a019260c0000108310808000022807102800020585030600132a2a1060a0061101400c1800ca9a0481828011805890305000008419040a0040455048c18002682c82183001084500a305000b20b21060a0061508310c14008692007182800d535050306000b26aa0860c0025508310c1400c2192601830004135504306000342801c60c00464d4018c18008aaa020983000d551508305000320b0a060c004604d310c1800001a84290280181510d1306001928200c60c0065412028c1400808a0011830000e05406306
  | 24 => 0x208a219260c004350c240c1400ca19280983001944240a305002108a00c60a0061508210c1400001a0071028011905851306000b0a899260c0005406048c18006ca0801183001190280e305002320a80c60c0001895048c14004ca180318300140058c9306001920100c60c00354c9018c18000c824071830011540406306002322a01460a0006945420c1400a002c2818300000240c4202001822818060c0036504038c180086920031828008505908305001aa6812060a003548c420c14000712a091828010510504306
  | 25 => 0x1204a02460a0046054008c1800c828a6098300101141003060022a6000c60c0051416420c1400c022a03183000060589030500000a621240a00624d0140c1800628980918300185305043060019226a0860c0024006048c14000d28868983000003100a205003282682460c0046416314c18006a9a84818280181135043060030884a1060a0051540324c1800600aa09183000c145006306000344801c60a0040415048c18004c9a8031830000040485201003126812060a0045406028c14004802407182800d514012306
  | 26 => 0x1aa8401460a0036416420c14006a9a8091830000005901206000346aa0860c0050544344c1800001a0031028009834412305001b220a0860c0021550324c1400c8992091830010550104306003002a82460c0032454038c18006002c2818300141058c9306002180b12060a0015454048c18000d22a6218280190154c0306001a80b21060a0010514018c18006a12009182800060280e305001300b21060a00604c9140c180064a8228183000c505908305002300100c60c0050540414c180062920621828005905006306
  | 27 => 0x1828200c60c0065050008c1800ac8140918280019058d13060020a8218060c0060550104c18002800407183001884540a305001326202460a0064055048c180020a02281830000023108205003122620860c0006949340c18006202c64983000d53241230600082a818a60c005650c240c1400649888218300184344023060020a0b20860c0036416140c18000d02a091830018014450306001b28400c60a00610d1038c18008202c82982800400480630600300a899260c003550c240c14008220a051828010805885305
  | 28 => 0x1b22082460c0046441038c18000d22a60183000c045006306000820b19260c0010450048c18000c82c8298300115240c4305003226498860c00304c0018c1800c49a0091830001a540853050008264a0860c00604c9018c18006298805182800064500a305001080b21060a0041416240c140020a080318300104501053060030a680a060c0046545240c1400c2982031830000205406306003288280c60c0006494018c14002a210051828010145006306002320a00c60c00654c9104c18006a210051828018540500306
  | 29 => 0xa020840c0000016140818000021003102800004140e2060000084a1040a0000016410818000012082102800000480e206000008600c40c000000031040800001928210300000500c9206000006498a40c00454c9104c1800821800318300119514c93060021aa08a060c0030412018c1800001a8031028001901812306001928298060c0026416414c14006482a0318300002104123060032a648a060c0060450300c18000d2a0649828000e10412306003008200c60c0060505410c1800c020a031830018141402306
  | 30 => 0x6480c40a000011531081400002a2621030000035412205000000b21040a00001454208140000098821030000013412206000002080c40c0000144420814000018a621028000024006205000002802440c00000c9038818000018228103000004200a205000002000c40c000010d34081400001224810280000434d0206000000018820a00000c9018818000002a031028000015412206000008a00c40c00000c141081800001a2071030000041504205000006480440c000010114081800001aa82103000004100e206
  | 31 => 0x648a040c000000604881800001826010300000514d0206000000000420c00000950488140000024031030000042084205000008681440a0000105008818000020a481028000054041206000004290840a0000148414814000000c071030000031508205000008a81440a000008542081400000240710280000324d020600000a0a0840c00000d024081400000240510280000540c9205000006482440c00001140188140000280281030000043050206000000a80c40c0000016214814000002c481028000000085101
  | 32 => 0xa292040a000010c02881400002080310300000324d120600000a49a040c0000090048814000000064082800004500e20600000a21a240c00000d4410818000002c629030000035050206000008a98040c0000151324818000000c091028000043490205000002a02440c000015110481800002a26290280000000d0105000002820040c0000101018818000012a6210280000514c9206000008000c40c00000c502881400001aa281030000031012205000008218040c00000850488140000082821030000041504206
  | 33 => 0x2080440c000009401881400001a00910300000254c0206000004882440a00000c9104818000020a071028000005841206000006a82440c00000c524081400001a8091030000041040206000000a82440c000005003881800000040710300000134c4206000008082440c00000060288140000082201030000041440206000006882440c00000553008180000082071030000013012206000004281440a000011501881800001a028103000004500a205000006498040c0000051140818000028228103000003440e205
  | 34 => 0x64a1040a000010d140818000011a841028000005909205000000001c20a00000c501881800001a00910280000510c9206000006a02440a0000000018408000021a03103000004350120600000a220240c0000141324818000020a0310300000400122060000064a0a40c00000c902881400001a2091028000054085205000008a88040c0000055048814000020a031028000030006206000002082440c00000503008180000080091030000052505205000002a81440a000014834481400002a0629030000025012205
  | 35 => 0x4202440a000015130481800002884810280000514c1206000002a01c40c000014d404818000010a07102800003240e205000008480c40a00000c541081800001900510280000321082050000026a0840c0000000028404000020a051028000034450206000006a80c40c00000c931081800000a8051028000002812205000004682440a00000d4028814000010805102800004240e2050000080a0040c000001634481400000006488280000540c9206000004a01c40a000014d4248140000182031030000032501206
  | 36 => 0x1c20c00000004104180000282829030000050105206000008298040c0000101104818000029a8290300000504c5206000006a92040a00000d10188140000292681028000051501206000002888240c000001401881800002020110300000414c1206000006220840c00000d1240814000002c829030000023485205000008081c40c0000151320814000020a0910280000524c4206000008a90840a00000c5008818000021205102800003140e206000002688240c00000d1104818000002c689030000034402206
  | 37 => 0x10820a000000040041800000006288280000000c4106000000012220a0000000410414000000062883000000001210500000001a020c00000003004180000000208830000000109105000000008020c000000032441800000000508280000000d1106000000020a20a0000000304418000000082883000000000610600000000a020c000000021441400000008088300000000d1105000000012020a00000004204140000000030828000000012106
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x200000400000
  | 4, 0 => 0x1a0040200c00802c02804014010020090100040200500e010020040020100200100c0100000400a01002003
  | 4, 1 => 0x110080100080c008014068050200300780d0020100680d00a03c0080e0100100080c
  | 5, 0 => 0x560a80282905009c1302504808c1101f0420800f81803c0740e01b0340640401802e0580a80802801009812
  | 5, 1 => 0x8a110218420820e82003f07c0f40383c05e0ec1d0390700dc0202006c0d41a0330080c81883005e0b81682c
  | 5, 2 => 0xb41642c05007215c2b055086150298520a21402784e06e1340204c0961282480809011c1f00405611804807
  | 5, 3 => 0x8e11c360230d60200286a0d20100f8040d019c33065034190218630c4034238610c017c2f05d0b80dc0685b
  | 5, 4 => 0xfe1f80407d0f809c020080f60200207a0081e43c00802a0303b8050ec0e83a8740e61c8388700de0303706d
  | 5, 5 => 0x7c2484883f10a2400408f0a02384688c0081ec2e88b0182284488801821c3d80810c214420831042042e880
  | 5, 6 => 0x1827c0209e13a2704a04707c0104d89a00a2644c09712c014100950080544a0930100f8410340620040403f
  | 5, 7 => 0x1582ac550041482a4540a70382983a0a5074290518a208e14c5087810a1443a0040a61305082f13e2802485c
  | 5, 8 => 0x170240268b616e18c020b60740205300816a2d00288516619c590b101016c580af15807c318ae034010310ad
  | 5, 9 => 0xa3242e85d00c0146401814c31c630c5154310618081842bc1d09f182300408040742fc5f0bd1782ec5d0b9
  | 5, 10 => 0x683606b80d1ac2504a0851423544a0940741ec6a0821a6348688d019e0142a804010118110ce19a330658ca
  | 5, 11 => 0xa010060e410838c320e21c206c700a51be3782d8920d80406e8dc1b63680280c1b20d0368be0a41f0048a1
  | 5, 12 => 0x1e63c86d80400a3247886b1e03bc7704f0f021433847002084768ec1d60100401c0023a8748e810a39c730e5
  | 5, 13 => 0x1fc0a47e8701f81c0070c81f20207d8080483287d0f91f020c110f71ec3d40d8221e8310040c815e010318aa
  | 5, 14 => 0x20e4188290400a0fc2681b008020278930180305f01e07e40c3e02b2044046a8461f64000400c0743503d8ff
  | 5, 15 => 0xce1705302601011c888dd0fc440878fd0383ac0490e1ac070488ea10c070028781de4348610b21424884908
  | 5, 16 => 0x7e2a0080041ea0100607815a4608b89122c454868671b60207e80822844c579120100e8170050b60142e0e6
  | 5, 17 => 0x742b49011f0180604891e0081186b04f0f60881385c0100107a89323a10c8e00406e46c8d0f503846429891
  | 5, 18 => 0x8450940050101989380c02a0500405024c4942e8e507e490698a4246488428e207e01c0e0080182a090807
  | 5, 19 => 0x2580e80403f00811c410462560100c00411a1902180414c05c3383a02c0dc2d8a800a16c0292a0f03649485c
  | 5, 20 => 0xb64749705000211c350671ba09c150d910c0a8020050b84149680907c0102d8090740f8818d20c80706988a
  | 5, 21 => 0xf61c41d1342660e002085010498358040a40109313215a48004027148190219312600305681625c4bc7a837
  | 5, 22 => 0x684300426a0544282b
  | 6, 0 => 0x44524a414728c20849945094510a193b284084580042822b8a013927e4f89e93c2764e89c82f2704dc11136
  | 6, 1 => 0x2ae0149d87800a558028052aa5501114f2a6014a9150008544a800829e2c02594e29a5300293c120084a594a
  | 6, 2 => 0x2d65a8581692d059cb30fd2ca590029632c4584880900440c8b015f104578ae93b276570ad95a2b256058005
  | 6, 3 => 0x2fc5288816802a1ccbe97c2f65e8bc9782ee4e4bb1750e65a0ba1732e4090579711600a4b816f2dc5b45816c
  | 6, 4 => 0xf0544c518902a014580b031061c0293b30c014c28f130860cc107e2d6014b489028e358c09802fe0143f13b
  | 6, 5 => 0x2f6670cd87e334608cc99809465ccb1953181f8ca02200a530c99920fc644c818f31a638c6824044630c5805
  | 6, 6 => 0x35a088d6082276208ce1ab05e6a8d49a834e5ecd316200a694aa9893382c0d21a3344684d000429867ccf19d
  | 6, 7 => 0x3782c0a51bb3064409d9ba0446e49d8053706dc9d93b36c5a0029b53681d0d99b22766c49c9b035e6b823005
  | 6, 8 => 0x44734e616d38872ce5022044724e4142276584e388238c714e21c3384704e00220445740402a3686fcdf1bd
  | 6, 9 => 0x12076ced13c044584ec9d83ae2c0b41d63aa0883c1d43a66f8028223a4554a79d13a0020b41cf160670029ce
  | 6, 10 => 0xce4ecf40223ce798029e52d0790029e33c4208f08052b0780ef96126c4ecef13b3ba2c0a19a03b82c02a815
  | 6, 11 => 0x3e8020581f33e47c4f81ef33850cb18af3dc090150fd2767b4f61db12a240239eb04475c7e9ea3ac088f49a0
  | 6, 12 => 0x40e015030222766f0caa0540880cba005404805001cb3fe7f8fe9b93f87ecd59fa3f27e0fb9f63ea4ecae18d
  | 6, 13 => 0x27283cb09542fc015070050c656106a0c00a7dc7e93c00a82c1120a0ce0c9048083b40a4bc964410578f2832
  | 6, 14 => 0x43e5790f21d0084ec7880543886d0d1d60188647ea1842e0150b2154284ec4802236e50909a122765c908a10
  | 6, 15 => 0x181d03f167044088581f42768a4d9a2844e014b196844c088b422544872d11a22330884041980fc08910022
  | 6, 16 => 0x40c73c7e98946867c7ea3300a7ccb2022464798112314608bc3f08216c6111714145a505160040fc8ad151e0
  | 6, 17 => 0x2763f4ae93b3222d8029d84764ed160112765591d0c40448e47ea3834e75d1b9f7220700cc2361048d41100c
  | 6, 18 => 0xa0c8c693b3ae9052000508c6305784600a8fcc300530885d1f1c53300200602200a8f4a39891fa0151e193
  | 6, 19 => 0x49a72c17a4c34492c1124a41e76124a4812a1f9239f048c4ec029821600149da45008088e324400a90c02a42
  | 6, 20 => 0x4b42a0d28464b29612b9554ac9552a1740fc20ce213b4a66952924b0447789b13b3046ad289c74a093d271d3
  | 6, 21 => 0x368988571b43046613094f40c4ed301fe16093c49a5f1fa014f3a5e1fa1e0110224ba5751ba5c2b496cf0188
  | 6, 22 => 0x4d80540226b4d4534fd2694cc7e8ae8051fa541341543983f5338050ce998b08672aa9953224408c98c48168
  | 6, 23 => 0x2f80853b2751204f53a27343688cbca723569c53826f104750ea13b0449b8a08a832a014b20224da7387e93b
  | 6, 24 => 0x3e00889b22a09612d3e9972a09f0a5a7b4f43f53a1580449e49d93b28a4ecee8fd4f07ccf92774149dcce223
  | 6, 25 => 0xa9d0f216250c01402285508a0c3f2824463100228100a575400af4fe088230220102913f2231fa3f431a42
  | 6, 26 => 0x368208179ae42683cb3822338898ae82902a4ec0428b2d0089452892d61f8b616b160a2143a430180150a965
  | 6, 27 => 0xaa0553aa9202a92c259e500a5889d02136e60cb5a9149aa40b5a8f2ce0880608251c01546a8c2948e858021
  | 6, 28 => 0x294118cc07831a62c7e93931a4ec48063328a5c581f405e800be16d0444ed4b2955288e942a2304419c9da93
  | 6, 29 => 0x2822c0b4aa053e61127088286a783f1bc53aa711e8d62f6a6d4d13b5320894c1e7064a14028903483f52e99c
  | 6, 30 => 0x44a2c0214d044a911baa3094220e5aa23e63c40293b044a851795d3ce9051d1d436e64d138fd35e11858236
  | 6, 31 => 0x550014042a74d8a98788052fc0894a0b000a5a0dbaa25186dc3a1d91faa94d90053e65a52195832ea88ce143
  | 6, 32 => 0x3b44ed580fd55e2c0ac27e3a09740282208c311571cb55a6c9560b0044aad550b000a790ac2a949a014e81c4
  | 6, 33 => 0x340240d48b000a934cba232767983399756a77c062a3044014061e100a030f2ab41fa088c52b356488cd5ab1
  | 6, 34 => 0xfcafd152be272660112bd57883d5d9970fc2c06b1ee276ae8d40050521f802ab9044ae0dc2943307595bab6
  | 6, 35 => 0x27601402274054015642c70ce674482c63cc79562ac43a2b0c152c20e804522ac100ab00190821605555600c
  | 6, 36 => 0x59c2c0110053581545813959a208db8055983f4b22cb28ab28029802d00143f11d3ee4f0581a50fcb244121c
  | 6, 37 => 0xce4ed699585a4795548222765707e84627662c152b753a088482293f4b4457947368b40b189359e4749da22
  | 6, 38 => 0x85956f0b03225f95b9a32bc1296eadc35eb6c02ada42e8b16ca34548010259505b0b5c060225acb556a1d7
  | 6, 39 => 0x8b8ca78153122bc39ae25343f5708f10e68b91682238eb816f8463c059cd580559c8f0c9aaa0fc97c0624b
  | 6, 40 => 0x5d25a17400502a0891b0225ce8b8a393e32a014ed16831a91973181300818040735ca1cc9d82249a2c1720fd
  | 6, 41 => 0x276541322440449e09daed5d88a9709f446e24175a5c5ceba878aa2330014f993b4ee94c191974aa014c4a85
  | 6, 42 => 0x6488ca807e3105313f9a9160bd0aaaf344677c022f25e2014480055e00881915d472bbc1116134a998b0aee
  | 6, 43 => 0x3aa970b08082760157c2f3312930a8a0d53c584f98223e40155eaf74a60153aaf62c8bd402a4d2ce3f40424f
  | 6, 44 => 0xa5a18119860265d800055fe4eca0afe312bf50e0fd2c2bf17d8045f4020eb0055f287c9da812762c15c998
  | 6, 45 => 0x2825f9131af4b8724b38a8044a28ddb072766818318d1600144694246ec15820043648540230300884cbb832
  | 6, 46 => 0x74c3910a702d40150a16750ac358630b446851462360104eca60634d69b9851f73ee24184822326030a3b08
  | 6, 47 => 0x624020fe0c600808904198346504028052c2240583116200309d96f1260893bb0f49e634230043d475d4e995
  | 6, 48 => 0xa08934997630c5d8b13928290d8aadc3766103f237446358d42f11ac011079b512a4ec49b144be4ed89846
  | 6, 49 => 0x46e7cd8f0290aa83c1131d0645f9332013ee08911a856388e98dae34466095a31a1fac649c89502a9049d992
  | 6, 50 => 0x45851d908083b6c8149a39304bcd3b0051603f4eb0b02cac7c11022326afd000154080144aa4346e8b0e014c
  | 6, 51 => 0x5e6dcc613b05ebac9db251fab50481b25e6c159218230454191b22396778d59ab5ee0140624d0fc7402300c
  | 6, 52 => 0x28e0c8a60a808c4ed032f249e0147e96a29e8149db2904451c041c4160ca19396064c5f9691a500a6a0a6a2d
  | 6, 53 => 0x338b24c19610f05a93a21429e969981e1276cbd6895d65c015969b734c55402b2c4463f43f32b412bc0d132a
  | 6, 54 => 0x5f8b3ce6297308634f29b366c6999a8222764ec06005668ccce31752bc31002a3a66465c9f2816620310b808
  | 6, 55 => 0x16012d0eb3f3e087d2f2d657c73c9e005310cf99e8a8678cecde13b674ce43f005670b419b8220440889d805
  | 6, 56 => 0x276020028051fa6d9a434768c614113455ce2c1a234361e93d52342682014cb80800ad01269e7520b698395c
  | 6, 57 => 0x6982c0042460647618b98348cb99a59c9044bfda516104281cc498902a804a7ae75a094da48054fc02039a03
  | 6, 58 => 0x15e6f183b513f6d4041005044bec5718b69ed380298940c625548150742091f88d1fa014580b00f024da693b
  | 6, 59 => 0x40256cad23700a011aa1f7608d4c7e8054b4030cbb525f411c1200426c6098f93b00a4ecb08785d401433aa2
  | 6, 60 => 0x36e9f8a393b5ac575ad8050446dc021bc44c2c0d4a332aaa95ad3596b08cdabb565fcd55a485e008670aab4c
  | 6, 61 => 0x3ee0149fa1e2d89f50e35e458580bc26b2f860c9db5d396014ed00c6b86607e9be4280841124c6b601535a2c
  | 6, 62 => 0x6c86c8b5822276504c39b26c6d89af19c50419cd01396c27604a8052ead809cb5f00aad4580fd330660089e0
  | 6, 63 => 0x6bc3f4190fd018740b59c12768153b8050746f0e59f76740309db661600e54e87e160791b280500a81c31a6e
  | 6, 64 => 0x3f44d8028054a6208230b03966bc7e8f1064934029da4c46e50404b4547ecd1a376ce750c58fd490cf148090
  | 6, 65 => 0x6d6045b51c93ac65c582800ce679b4ae30fc79534ab431a534f102236488caa8fd4b860d161da3686adaf368
  | 6, 66 => 0x2c279802b6e3c2da99002900a72d1d2ff1fadb5a60fd57e2c08e96528ebb9031686d8810e124f6784ec041bc
  | 6, 67 => 0x3b04413c18c3d4671002464d27c4b40b03ee88c1116c2f8054028956a4054028956de010111cb2203f402a30
  | 6, 68 => 0x4744ec9d822008759b9a8100a53cb01616e65a40280c2a8014d313c3bcdc89d9da3444edb8b700182c012147
  | 6, 69 => 0x57cde5359cb044de0e613b0104e579008378b899b1db2a01f99596958cddd0cb766ea2bcdba376e858cb2863
  | 6, 70 => 0x69ec691637e62266002a946fa2540421f4ee7dca682200a7819eb7c3ac65c9db4b49e19c2ab7b458654f2b7a
  | 6, 71 => 0x42e0541908d5f0814de2852762c0f982a272bccce1f32824ec113443608ddada4d49ebd0c69e63162c10c14f
  | 6, 72 => 0x2ae101115c3e6d3911b27552119700057068fcde0b01045a01938262e621c0af32a0030110fd7006712437f
  | 6, 73 => 0x70a8cd24805346091c300541eb28122d404465c110b00cec7c9d8b02766b8ed9e52c2e14150040445840aa4f
  | 6, 74 => 0x712a8cfb9db4ec660b03886e04ec1d35b160020f235b70e9e0112a20ce2a15b2853e43f433b4b4f6ad8cc13b
  | 6, 75 => 0x16c769c6385716848fe805064020061603963c50a0051fa3f46b38a3720303f26b044b40029b742a6dc028fd
  | 6, 76 => 0x50a5b5c90fd4583f4230224002d9c8a0730408802aeb2ca790b80082a04e1c813b71e11937b8e272781c6b5b
  | 6, 77 => 0x5a21f96b0ae2d00c92e13b27695d2416d72888cdf3392f00c80218400aa851ea693c889d1839332ebc1bc9c7
  | 6, 78 => 0x1209756139c0181f833a9c736a914736b734088e498827662dccb9872ee597e0213380c99d2772aa11942b95
  | 6, 79 => 0x3b011c5b1392ca750021e500a4edb380519203002a7e2c29f8d90901fa59983ad63682d9832104aee58120a8
  | 6, 80 => 0x1ac7789d83a6e40142513b27219c1239d276618c69e500a010cb95e010d10a0a5e00a53c02950160660ce015
  | 6, 81 => 0x446e4dbb6f15e4ed0c9e0052030b586340264c9db3000a18d1b80436e3f43380550abfcc231573c65cb5982
  | 6, 82 => 0x330505d09d84d21d13f3a0458010c105e276c414013b29e728cb80c50a72cb006705485d161e54909ad42b9f
  | 6, 83 => 0x1fa0201114c054010a1a4800a65cce1415420889dac21fa5409d8157447691b36b60c6ec7e8044029211d23a
  | 6, 84 => 0x3107dc1114308c635af13c484208259db49eb480295c12072d1600c160a89c19bc00a014c1237396014121d4
  | 6, 85 => 0x2a024c33a7e3300310793b39650c58005492e907ea056bce8cb309300a0144680536e908e9ad44580158a9ea
  | 6, 86 => 0x44ea1090b041e6c92dba73c85e402b5e74cbfc581cb3ac9f98821c00a0147e9413ee571b83a54287813c14f
  | 6, 87 => 0x2ac80bc02227685178198346c407e96d6d6ea8e59600c6090ed3a90440c926aeb50aa389db5e08c54033815
  | 6, 88 => 0x29e090df1f7396bf1a599c048eb4e71d40084ed788fd7586dce087e5c6750b08b03806edbcb2b7568480a805
  | 6, 89 => 0x4a66f03f1f8276bfc0a9f436e020cc0b03b665db3a4d08c848eeb0a4000101d06728a0157d02232e584c5805
  | 6, 90 => 0x3ac5b185214044010339683b0794ec04b3c0c9ced13b41e0849d82a3041f811205330eb8a80293969347ea5c
  | 6, 91 => 0x2865b002a4f316ec4120053ee4eca3943010020cfa8576018c578af46e5044aa032760a9d78951fa01588198
  | 6, 92 => 0x286014ce08d008841160153c8758a1a2c010014f300530801116306010c191d1da368020db8460086bd16067
  | 6, 93 => 0xe98fd62a750f8a0f08c920a19f7558a851d1bc018ac0e58673ccec8a7805
  | 7, 0 => 0xaefd11bbe4004e49cbbd5402544abbc12aeecc43ba276254483b9770edc9cbb600a5a002822304ed5da3b3
  | 7, 1 => 0x79c1f84a89079a571e62163aef2c11090794f00b40b0792ee9e413b276f1de33c576af11e1822784f04113c0
  | 7, 2 => 0x798f75ee3db7b4f65e13d87aef59eabcf7a88e9da3d377467511895120240da1b47a4f45e83ca79e0c83f139
  | 7, 3 => 0x7defb9f6bec780fac9cbea770fa5f43e77968e83f1887ccf95f23e300af01e4be27a0089f0be07a0f7c193de
  | 7, 4 => 0x7fa2404abfc7f60150b3fa7f2fe1fbbbf7ecf01fabf47bc6c9f982200afc9f79aa7e2fc1f81390fcf55e4a7e
  | 7, 5 => 0x2726c9f9c067ad015e91d780a0160240379c24201401104572001d7474fac410054fcf39ffbb8364af0c13fe
  | 7, 6 => 0x12a8e9dac0d3650309cabc816f25683c1814f0968409810255de9397dcef87ebe012b01de119d7863f51d139
  | 7, 7 => 0x82904c028953043c5fa41276b044111b200af292d4107724e4d53ce4744e5fc4097f09a44abec81ebf44840e
  | 7, 8 => 0x4750720d882836fbe07bc07cecc1dc09042d0689cc1a8350620cc1882ef6ddc3f52764e60b415310859f5bc6
  | 7, 9 => 0x121089e53ba0445a1f04216e83f5fd090840240411b21fafd2083ca76b07c9c9aa83ceed003eb83a4ec48269
  | 7, 10 => 0x7a04e5e93fa121001f40322aa088ae13b7f2fe9ecc2716100e134012724ecebc258480c9e4bc078d08dfc401
  | 7, 11 => 0x826eec029aa8170be1742d85888c483f578ef04b40958570a9e13ff33af79f019d1210a5e027e7dd0a0483ba
  | 7, 12 => 0x8683f47eafd0fcf6e19c0986509618c307930b9dea827e85f9e00907dc94df63b52726a8bf3e84464e4483f1
  | 7, 13 => 0x7fa8b52d43b8748b4481b27c30e5ec3b876ef921c3ed8070dde913b3aefe21a07e1610d89dbdc86b04de4bf5
  | 7, 14 => 0x7a84e43f3c37bc1fa16c1b774fc43f3f1854dd1003de7defa04a95c83aee87ec3d7c8089ea9c7878f0048005
  | 7, 15 => 0x12071c9cc43806f6df9c017726d0112233af10a20bc4064f21edc334470411193b880f8e1f9c77d8fbc1143e
  | 7, 16 => 0x848255e1c267caf297e8b03aef8623beb88d05c9d982276f42228fd4d2609ed1b200af51eca9288b110413f3
  | 7, 17 => 0x773134b43f827224200988817131e8082835122018223643c49cbf48964e6253f000b126241aa7d6f6608bdb
  | 7, 18 => 0x474f88480b084c94ddf40b44608a18a7e0442c1f709527308a279397d0240ae1398830ca20c3989d02c02be8
  | 7, 19 => 0x8aafe2260b01211509cc53272fd4483f58a4af217426880f022317e8a2eea00c5038e08a20be138f0f1ff40c
  | 7, 20 => 0x790f341909578e088eb9398630d20d00582cfe9e50950fc3f601bc24b502e00c5600b0989dc0f4a71049c8fd
  | 7, 21 => 0x88316612beb77af21f71392b871e0ec527d4f120ea004fd125f44587e4fba0b87e12b15d34890044fa1e8a69
  | 7, 22 => 0x364ef03f41b120089e33da272f6dfec54272ef511a828a6015ea16876efa43f45b8621f9fcc188b471c9d895
  | 7, 23 => 0x8160c89dc30794f7a1a41f768241ec8958baf3916bc8272015fcbbe8b8ef8114320fc016010901605f89cc29
  | 7, 24 => 0x8bc5a1dec61860efa130328c115cda3c278117e1cc2e1204e49cc5e2724e5e93d2848ee9dac09276dd1ed3d6
  | 7, 25 => 0x4b494df8a007def08481c77e0fe61fbf64a6f01df40f16118e313fe7c8859e3c0c7d90d1e823a47502dedbd0
  | 7, 26 => 0x7e8f949cc3c8a701a321b28bc6ca123fa120242123d91204e49d9c71610043f41e0650920dc167b6ed1f5939
  | 7, 27 => 0x890f5e19a6978d08d983d3848f65e540f7902407eb7400aefde446589296a134088650044a97e4a70ea1141d
  | 7, 28 => 0x8542409cbc0304f50d93bb8ce608110907acefa0ac4f8cc4e529bf882c8e9f3bce87112c4840912a609de93b
  | 7, 29 => 0x1611ac3f22d8d4ed511c69540fd0e38224d23f49c9821204ecc441c83701c9cc1d8d0f68483b57c705c4842d
  | 7, 30 => 0x12b10e363bc83af51fd4101faf92180fd7fcf8c483e9272f1a11bef7f3185e03c0120fce10bca8422560a3c9
  | 7, 31 => 0x7a71749c9398ce4e5e8bd58522421344077517a368b01211861e4267acfae2f07e7b30d10b3c08a6f1100168
  | 7, 32 => 0x8c30c9f1c328dd1b5debc8860f06119682d04ec4abef2d05311d41778ef51ed00578f131e415c4a6ef629401
  | 7, 33 => 0x7ed0f4ebc1b7a6f3de0095044015dec0886efbe221c74b4f84583e48a705de49828d0f985842d868242173ed
  | 7, 34 => 0x7c71c6123e1816f841122d7c0ff6380f17770d2379395a0241ff13985425478be42b86c9f58fd1210f1e017e
  | 7, 35 => 0x7e020a3a46d2720c9e9bbe7f50d1e4bd34b4f9c484531202c219be412100200c7300b1a49d890854f8d1d472
  | 7, 36 => 0x8a719e3c0828a51de264264b5178d941138e2c20bbc27d42543f3e07aa6d21322d12a6d23b4751fb02e00c34
  | 7, 37 => 0x450e84abf07760c89c83212071c583dc3644ec4ac4b2769a51d2231204e44a895446255dac217a0254c13fa
  | 7, 38 => 0x77f128581b28162549cbc0310f1c9cc3c00a2423c9391208e8584424fc969edbee768fe84aa3a7a84e5f4095
  | 7, 39 => 0x84d189e00952aaf9df73f57bea0a14a53778f24483ef8d2f5c9cc517faf160bc018f62404813976b1e87ec32
  | 7, 40 => 0x86114078c7d1fa241dc87e84d1f2399397908e84ac17782f289c93982cfe1df182770f55dac0c1210ce23895
  | 7, 41 => 0x369075004547de255e141d7910623fc347e306201bc076af6c9dbf47a5095349396e9058ae0958fc57100446
  | 7, 42 => 0x6e8f18c13f987ef09f8bc07d91320f3d07ed14e203ea9004edde8227de3f5e793b8544e60317e1fa24002c08
  | 7, 43 => 0x5a025614805770fe9f84001fafea171aa7903c44ac272722421227e8e6089f71b200aee802c6e81cdd1dbbe8
  | 7, 44 => 0x4a6089e44828910a89cbec8ad0289c9b200af32170057d20887ebc88ce2c1eb481273179ffbcb80088df2bc2
  | 7, 45 => 0x7c6fad0b4168543c63b2533106ca33bb838e4ed5e09038e015ed4407d90d61a13b78108c02bb5790efc48095
  | 7, 46 => 0x104b4228abc87e6a802c5e7822c0584838b7075edc3284c255edc7f8ad040ebbfa2722420dc537f0015f03fa
  | 7, 47 => 0x121091ea168774bf40289077d17a21431277122123d7909099003c37b2255e3423364fe1349887909fa13467
  | 7, 48 => 0x774fa611c102fcfa04109012a75c9c9395fa6d1e48fd854af2373ff3643f44845b2770e89c89589ef6811467
  | 7, 49 => 0x7fe2409dc0087d0761a13b4a6efdddbe0784efe151398644e6180057df0dc5807e829184c13d090aeedfdc6e
  | 7, 50 => 0x83a8e9e8c2685a0150b13990d17a3fc4777c0ca1e45336509848330796fd217139273059dc805304fc1e4982
  | 7, 51 => 0x784f4200a5a120f41df3c67f4ff5e7c34044f58484381fb03de0c88160ed4c10b01046d243bc87e3148ae139
  | 7, 52 => 0x88a3f5debda82e2409cbd47fe089dd42a7f03f5f820078c572298057c714a29c1706500e008f180b1e8e3c89
  | 7, 53 => 0x8003f60c3f07692309cbbe0fc5f8483d3868f4e459889150f629890120fe62c8954d2fac02c3542c2c208434
  | 7, 54 => 0x76b2384844c783115ff44f272f8d1d3ba7c3075fc4677e2f5e46bc42b8241fc45182119c3f3be7de20a2f139
  | 7, 55 => 0x7b711a48c637cafa49d8057d72412d3d312b0ba47a3a7ab17df0a7e8749a6094765789a4b413b0fc6d1f7c33
  | 7, 56 => 0x160fe9df005806620584013642c1f71c784d0207e9398791ee0580512b132319b47c0015faa7e7dcf29da8fd
  | 7, 57 => 0x78c3f49c96878f1fa04bd2272ef4113bf00a2421726985cf31e83bd120f5e30c3281e4e5debb580a60a23939
  | 7, 58 => 0x12b1304a9397824edf8bc07e2f003f0fd2723f5f63db7b6f49df8908e4242124927983f6101397e30d1f8c16
  | 7, 59 => 0x806f6e49c0100aeda479b28990d5e08227fd0920f022044ee9f5c224004ec48139821220bf139774f3c41464
  | 7, 60 => 0x82713decbec7d64e6018fd272ff5ec89077e9f8110902725a20bbff7f6f1ded0fd7d0f305809082d1689dbc8
  | 7, 61 => 0x2d03c44ac2d8652504842e78ef023799d27300205be7120f0e1518876a622491b24a6b41fa3c1874ed1ea0b0
  | 7, 62 => 0x12a089dd1b466107134c5e88f081dd3fd2d08010013b857001ec9687c2f6c9cbf2882ef4028b077cfd1e0890
  | 7, 63 => 0x401131f48fd8faef5e39397ca24134a3a7b4f191d1397fa25402c7e7a0f51f7bc38b6609f33ca76a0144a9b2
  | 7, 64 => 0x7e8255edc057f725a0bbd2865256193c9272fc1f04177e8ed03f4378001f9ee3eb272255dc458311121f843a
  | 7, 65 => 0x276f19e00950451320bbf8768fac4844c12aef44a89588c25623bb477c8ea1c09000a0c84847d76b25e193d9
  | 7, 66 => 0x93303de03da120f4111c35120f6c9cbb3894f4134c5b00af4e2e1b484706dea40c42c254111aa8172664c3ba
  | 7, 67 => 0x38f221ffc8d77cfa49c8328b2242008227e288e05bf08064ede6beb7d7115001c784296a1126912a88e4743d
  | 7, 68 => 0x474015daa3a85a2c1e59c77810a929bca0fc6c8c140d7ad0b9004928264ecc40050fd175fe97e7b100d1d27e
  | 7, 69 => 0x2720ca3395c8c2fe5dd4318bc6d0580951e2f2a01c324d22550b1391203f5dd3db276014b41d74a6609e3095
  | 7, 70 => 0x864ffdfd42e160f31e51398e83f618bbf7904ede3bbd82eef611bc778ef19ee8058185a09d94c1faf1e13458
  | 7, 71 => 0x7910749ca82578089df3c13ae089e093b7f3119ff43283704048416868fc607be97f0ee9eb3f5796ed1dd982
  | 7, 72 => 0x272014b43eb3af249f4c16400b4011005780fededc2612071dfdbc62b88e8e3bf9524fdcebbc77822404a8f1
  | 7, 73 => 0x89f10a008052730f2003be8d0089f5c4840119c580957b4608d9432929138aac3177af24480907fef6e2b3eb
  | 7, 74 => 0x27671c9dc67120efa26431369178483d3120f29e53b5902f59e013b7f706e1e0907c1060410fd7c2f25f0c26
  | 7, 75 => 0x4fc2c1f2bcd8991d89cbc97b6fc20ec7742d149df4347d03f49dbf086f0dc9dbeb79305a2dbc07a0801da23a
  | 7, 76 => 0x7a107e18a697a4f8e1549a85cb422da1677eefe018fd8124ee4cbbd0fcffde043c064efdda20000aef5e3423
  | 7, 77 => 0x8484ee29188310f1a01c36272f6def13b9288e89cbc183a5a0c1400788fc44815c1e325e4dc08820f01edc16
  | 7, 78 => 0x76b0849ca533108e9e423a5046c9ee4238c2f18c13bb5410c6173c37ff01529bd61fb1b8194237e64ecc13e0
  | 7, 79 => 0x36471dea3c5799041febba8bc089f895c8b11989cbba774f007ebf97e20889dbff3ae859f0c007990c53f3bd
  | 7, 80 => 0x1fa622194328d04e4d93e52768e9ddbba12a1f9f4895828555dfc2e81ef69e615c7a8ef4483bd90e570193ba
  | 7, 81 => 0x8069a60ec2188cf0ddebba31105a0f87e12a8ea2f0227c3159e9405474efa403c00650f1e0c9c800efc19485
  | 7, 82 => 0x845252083c342d00df89b291a240d93eb7d3075ddbee4d2f19ed095276ef49cbeb7d705a2b2003685a23b805
  | 7, 83 => 0x42d1d8028fd272f060ebcb796f6dfda530452362f4167c0f01e03ff780241df15c7ad1791d3bd7f4f1a118b0
  | 7, 84 => 0x276f0dde8058d0efdddbd5121005f5ad02b8f0c9d9b22aa571f0bba1204ed3f3ba7a4ef5edbdb78d08e0848e
  | 7, 85 => 0x7d6f24d9403774f587ec237a4eea4ec3c8382550b3c489116ce3a7e474f05e593b780f0de4bdb2b8f58d9182
  | 7, 86 => 0x200005780efe189b2
  | 8, 0 => 0x3052a64f4ab95527cc14659524e4c14a894efede5ca094d2962dca483271e524a338f28a50ca093e2424f095
  | 8, 1 => 0x12b282594b17f64e5fdca893d2c04ac199552be50ca91204e4484a893d2ba56c6594316c4a89094b2b251139
  | 8, 2 => 0x8182404aca19512aa57ca49692ce524a012127a5449e94b2be51cac93f27e4fc5b9432c6501829552ba52090
  | 8, 3 => 0x8b72a22dc9e9652c65509027328dfd89096c242544a738f2c09cca295e242594b195a241fdcb527260a0ccad
  | 8, 4 => 0x38f2cc9cca294b2b62dcad12a2565bc9f273296543fb9612d84aca59412b65a4a895f278c14b28182544abcb
  | 8, 5 => 0x12afec4aca495d2c2544a812127a2dc9f9682404aca496d2ba514b49432984aca594efee54890304fede5ca6
  | 8, 6 => 0x9652c65b095948fec4aca296729e5949e95e25659ca394329a574b02732b64fbcb94d2a4484b81212ce55419
  | 8, 7 => 0x94b0325d4b11202565d9398b62425d13979729c484a693d2ea5b1c79644e65c9399412e04809095b2884acb8
  | 8, 8 => 0x1212b4e3caf94516e2dca194b2b2514ba3051944813912127a5509094329a5449e7972984a9399452b65a4b2
  | 8, 9 => 0x2732b0484b895f27e53ca496660a4f89012b29e4fbfb9604e6508909710649cc0c7f6fee5c09094f03256c9f
  | 8, 10 => 0x8b72e65809038f2b65140c958fee064af9732be59ca996a4e44845b960fee53c9f94329e064b31212be50c5b
  | 8, 11 => 0x952f2e5313927327e56ca29502404813993cfee52cb293f2b65741996d28a5dca612b27dfdc9f8b6f2e53ca6
  | 8, 12 => 0x95b28a580957f62409ccac9412a9fdcbb7972a2564a893d2ec9ccb57f64e64fca394528a53bfb12b2b252cb9
  | 8, 13 => 0x9772b254c9e38f2be50cbb972fee5513995b2b6514aa95f2ba5449e8b64e6563fb97224254ca795f2c24f895
  | 8, 14 => 0x964fec4849f93e60a53ca893c256554a29432849ccb29512984a9397972b84aca8121281e5cb59452ba2dcbb
  | 8, 15 => 0x2732aa4fc5b95d2e6548909732862dc5b2732b6514ae7f72b254cb89412864f4a97f728e5c4b27964e44aca2
  | 8, 16 => 0x93d28e539c712a2424f182120256564b295127a504aa95d27c4abfb93d28c484b28b6f2e5ccb238f27e56ca2
  | 8, 17 => 0x9552ca2dc9e3052925118212b2864fca19552e651ca893d2e44849f95b28a2dcae93f29e54bfb9424e64fc5b
  | 8, 18 => 0x95271e50c9e30471c4a890
  | 9, 0 => 0x38e71ce398238e608e39c730471cc1182304608c1182304608c11c7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 3 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 4 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 270 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 270 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_960 : ∀ i, 960 ≤ i → i < 965 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 960 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 965 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960))))))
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
private theorem z7_928 : ∀ i, 928 ≤ i → i < 935 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 928 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 935 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 194 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 194 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (13310661444292348159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126654__k11_aux

theorem PEqualNP.Outside.V_meta_126654__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310661444292348159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310661444292348159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126654__k11_aux.upper, PEqualNP.Outside.V_meta_126654__k11_aux.lower⟩
