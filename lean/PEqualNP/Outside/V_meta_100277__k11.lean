import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100277__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffff000000ffcc000000000000ffffffffff000000ffcc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00f000ff00000000000000ffffffffff00f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffff80808080cccc000000000000ffffffff80808080cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffff00f000ffcc000000000000ffffffffff00f000ffcc000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffff80f080ffcc000000000000ffffffffff80f080ffcc000000000000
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

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 50), (24, 56), (24, 88), (26, 58), (26, 90), (32, 96), (34, 50), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 50), (48, 56), (48, 112), (64, 96), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106), (80, 88), (80, 112), (82, 90), (82, 114)]
def r1sG : List Nat := [18, 24, 24, 26, 26, 32, 34, 34, 40, 40, 42, 42, 48, 48, 48, 64, 66, 72, 72, 74, 74, 80, 80, 82, 82]
def r2sG : List Nat := [50, 56, 88, 58, 90, 96, 50, 98, 56, 104, 58, 106, 50, 56, 112, 96, 98, 88, 104, 90, 106, 88, 112, 90, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [81544691069536, 90272431628376, 90341589409842, 52889608794680, 81476237549656, 79337078010464]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8a981bb
  | 5, 0 => 0xefd8dc5f95745bd494313c4089219d1864925a5d30d0535024ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a080808080808080941400001414000014140000141400020202020202020202020202020202020050005000500050005000500050005a0a0a0a000000000a0a0a0a0000000141000001410000014100000141000028002800280028002800280028002805050505050505050000000000000000
  | 0, 1 => 0x500000005000000050000000500000000000000a0a0a0a000000000a0a0a0a0000000000000001414141414141414000282800002828000028280000282d040504050405040504050405040504
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x36c505615b05a36155315905368105361705365405
  | 6, 0, 0 => 0x361505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc66cf81c07f3219b3e1f0e1003ff0600007c3c1e3dff8000
  | 0, 1 => 0x1effc00f801fffc3f1fc19f0fdf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffef7efa9d57f3239b341d0e1aafff5ea8d57d7c5e3dffcab4
  | 0, 1 => 0xaa251e55000a000d52c2b1541bf3fdf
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
  | 4, 0 => 0xf40aacc1
  | 5, 0 => 0xfdd9de2f53eefe433175902120cea5fc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 71), (18, 50), (19, 51), (22, 54), (23, 55), (23, 87), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 116), (53, 55), (53, 117), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 102), (80, 112), (81, 113), (82, 114), (83, 87), (83, 115), (84, 116), (85, 87), (85, 117), (86, 87), (86, 118)]
def r1sG : List Nat := [7, 18, 19, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 66, 67, 67, 68, 69, 69, 70, 70, 80, 81, 82, 83, 83, 84, 85, 85, 86, 86]
def r2sG : List Nat := [71, 50, 51, 54, 55, 87, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 50, 112, 51, 113, 54, 116, 55, 117, 96, 97, 98, 71, 99, 100, 71, 101, 71, 102, 112, 113, 114, 87, 115, 116, 87, 117, 87, 118]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [58374331260978, 91427359371872, 93558165102663]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x254f94a3
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00cca000a000a000a000a000a000a000a0ff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0x3e0f83c3f039368dacccb2d400003ffffc0ffc00ff000fb1cc7003cf3f300c0c0c80c7ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8fa3c3f039769dacccb2d6b7adfffffdeffc00ff514fb5cd7157cf3f721c8c0c80c7ffffeaabae1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 48, 50)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 71), (12, 76), (13, 77), (14, 78), (15, 79), (18, 50), (19, 51), (22, 54), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 102), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (86, 87), (86, 94), (86, 118)]
def r1sG : List Nat := [7, 12, 13, 14, 15, 18, 19, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 65, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 85, 85, 85, 86, 86, 86]
def r2sG : List Nat := [71, 76, 77, 78, 79, 50, 51, 54, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 96, 97, 98, 71, 99, 76, 100, 71, 77, 101, 71, 78, 102, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 88, 112, 89, 113, 90, 114, 87, 91, 115, 92, 116, 87, 93, 117, 87, 94, 118]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [58408691000370, 81734626002764, 82580128287832, 93661244710988, 51811455621176, 81561953710944, 93661244317767, 58400068743736, 94787063996466, 76189823096908, 58408708092472, 93652286648928, 82691530437216, 91393501978712, 82665761419873, 91462592782898, 94687741960524, 82648579329120, 94743207298912, 94756832633138, 38839914346592, 91488529113138, 77163908313696, 76060101718624, 93592524841031, 94692036862039, 91445412782130, 94756093244256, 58408691327032]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 23
  | 6 => 402
  | 7 => 1570
  | 8 => 758
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2107e83c
  | 5, 0 => 0xfcb59c90ed0ca16ee8d62167e3603057e0e96985c9d7db84c4151349b16ec3909ff6b1049c868c7a9bf1279591144d9e69f9a2ce576a32635260936f4f2c2f8740d436533ce1eebe3a7b22bd1f890da41191b8a10c108c7502a46f63
  | 6, 0 => 0x24d2b3922493e81a245df2de2401ef6d23829747237276cb2266ce1e21b7d72221b00887208579ff207ec37d2063d3311f8dc9211f4685191e5763c31ddcf91c1db758761d482d211ca7590f1c76351e198019ee18391e3617f6bf5a17c7785a177d525a177abfd5176e0ed4175c635716fd0001152a7a9c14ebf92514e27a061491b37f1414e1fd13b3dfd612a23573126c8cbc11bfa1800fac0e470f126c620e39f7ca0e35ff9a0c5747bb0c3c65bc0ab928630a8d9c980a68b7350a5d5f720a27e45f09976c810886f93008175e0207f456e4064a656f05d3103b0504ba1d04ff16db04f9c76603fe9eba02f1a66201d4260801823c5401219ede00a0ab02
  | 6, 1 => 0x4ccd16c84c30a11e4bf1aee64ac4a97c498c88fd4939700a4909139e48db986948599ce0481a4f0248089ca847fa3d7847f24bcd45200160443993f5442c062e43f9a17f43cd43a14256378b4223cac241e89702418dfebc417a3d5740fd4c3c4028763540189f643f9ad2333f77e2873f1527283e26bdfd3db75edb3d0805a23c82c37f3ba3dcaa39bcc43239492d1c3936352a382b188f3701c371362c13cc3615742b3482503133a30ef133437884326d984e31f9a16f31f0c4dd31940a9d31194ce02fb5ab6e2edaf1e62ea38a832d405aef2cc378632a62f90b295748b1294fdd3f2907977627cbfe8b27c999c827853c9a267d235725bc5301254a48a6
  | 6, 2 => 0x6f4b39326f1c74b16ebf33886e773ab46ddacbff6ca8ab946c6544516c54ebef6b4a15b06b08397b6afbbb9b6aedf09d6a85457d69a7b6d1692da23368e349af68d7193f6874f8036815865f67c873b3654e72d26540eab46513863962dac77062aca871615dec5e5fe8e1f85fcc23d65f40440d5ef5568a5e29367e5dbfd8925da493355d64004759bba87a5955289f5947eb40594311d458e4915258cdc2e9587d686b57c693c05723d66d570b5ef656e563c456e3107a56b4a63a55cec6bd558ecf5e5482fe1f53c3761953a7f16d52af5ce95202d89951fca10451f84a4c51b553e751a710c3512f752150817ebc5024290a5016a4144ed02d884cd7147e
  | 6, 3 => 0x9ec47ee89da491449c318bbf9bda566d9bca1d949a26668999d53a099946918897562f5296cb0e9496c66ed0969f313392641cbc91db5893915510a0914badec910f91e990ec19bd90c15e3b90635dc98ffc489b8ece144e8dd8c2f38cdb9e198c1a463a8b740e4d8b56f8df8b063fe68a9b56bb8a4b7a8489ca0c7888590ac8882324b4881da49e87def62a87cadba486bde13283ffc6c983a32528815dfc68815143c7812cd781802b06ec7ef33d4d7ee0332c7a5995f87a589c577a36ad8178880e217883d66f786ef1a8786cfc717795e5497609b3aa75ae73337546423073ea215673b6ad6073b5b23572af46fa71ab4fd571679c60705b54e27009635a
  | 6, 4 => 0xd029aee0ceedd792cec1fe42ce1f9fa8cdf75e25cd491dc2cd411398cd3a31edcbfbdae3cbf5fb4fcb4976ffc8dd2c5cc7d0a09cc76f8662c6138815c5de3362c5840c4fc567611dc4f09b3ec3ad75afc311118bc25d2c3bc1d9edb1c1ad3afdc140dbdec11ed75ac00193fbbf944eecbd65b263bd0476b3bca7cd84bca59625bba3e683bb431585b96108cfb89c1280b7008ac7b3a87088b346e508b2dabd56b1785ae9af16e2a5af1630ddae8236b9ad9ee7dbad44a758acfed262ac982308ac8a16eaabd19c9fab85f4c0aa684679aa3bf8e1a98f863fa9100776a8c8525ba73edb99a67ad22ca43ac078a3bbf8c0a35fac38a28f87e7a02df88d9fc2c79d
  | 6, 5 => 0xf463534cf37d4be7f246bf21f1e0daebf1b5900ef190c2a8f1880c5bf1334fccf0b0f64af008be4cef2f55cceef51199ee774700ee521863ee2f01f5eded1784ede46e1dec9c6c0dec0073adebfd9657ebd6f890ebb7bcdfea6b7a82e8a01bbee704dad0e4e29818e487995ce3ecf5b4e3320c1fe307f2fee2cf6dd3e2744099e21e238de2113404e10368b7e0a8043edf7b3e98df666a82df4548b4deff8572dea2c776dcebeaefdbd0d86adb9423dcdb6ee088dafb0c80dad070e1dab9b538d9d60712d8df1580d8b1abe6d8a0ecc4d8317976d4a4528ad458f8a8d391c1cfd3043c17d2ae8cd4d2ab1080d2a0adcad231abc5d07fd519d043bda2d03587f3
  | 6, 6 => 0xff28d048ff1b5272fdb72b8dfc607739fbef1b98fb280890fb1ba7d3fa7dbec0fa41b7b2fa31745bfa20347ff8e4a49df79eb6c1f6ea4cf9f6d4f390f6bf20f4f5d78a13f490ecd5
  | 7, 0 => 0xba052fb0ba018d70b37ca880b033bd60ad0f4b90ac3c2f00ab1d04f0a899ff40a8682730a3bd57e0a35e04f09fc4ace09e8b8d709e815d909dc967b098f66450983d093097cf25e095f58b0092077a608ff05a5089a90f10891d3ec0846faa1081f7bf407f0224907dca6b807b3f6a50703f3cf06e6a5af067b72fa067954720609641005ea760e05e7d3b305ddad7b05962c090538722e04d04f75047e33be046c56c703d63cb303a59d55037b8987034c264e02f1115b02d6b5970268c7ad024a685702287e6b0218019b0217f6ea01eef99d01e3fbdb01d9bbc60187ef960184448501701e9d01452fa900e6e35400d8376400bd3370002c613800296a2e
  | 7, 1 => 0x169dd27e168c013616658c1a1626646715ef054815e1007b15d297c915c963171596b807158ea45c1515ef101506e03e14e9bf2214cb4f5d14a271321475d86e143cdd4213db80c413cca60e13b0aa6913aface3137d159a13525e141320877212dfbd1b12d7441512a578e81247350611b5688e11b2c03511949130116af141115b715011212c481101aadf1100ace410f0ded710d0e74110c2f505109bab8d107ee1450fd4a5750f944e600f86a1250f69e99c0f4c529b0eeb83030ee0f71e0eda3acc0e9ae28d0e86e01d0e68cf550e5432af0e4427690e3a65150e262e370e150fb00e0377c80dd33b290cf472090c8d03de0c5d4fda0c22cb6f0ba9d4f4
  | 7, 2 => 0x208cfc25207ba2a32042c9562039438d2004a7f2200418631ff503dc1fd917271fbe54ca1f83d1e61f4103751ec9a6f71e8d2ca81e52e8751e4eeabc1e483a121e2d3a7e1e22fe391e142fe71df8bd821d62e04e1cd68fb91caf01861ca7503e1c8e841f1c71e4881c5bf2c51c4848351c1b4f211c15cf7f1c0c404f1bf30c731bc4a2331b637a221b436b241b2429571ad056141a8af6b41a689af61a49899d1a3cd7d11a39ebfb19fd9fed19d4725119c2c9351960133a1930386b190d62d619011df918b82046188ddd57185335d2184dc4d1183a5e9218233b1f181c0ca31815c0da17f3691517dd4f16179f56e0174d88641749637516c6989e16a86d3f
  | 7, 3 => 0x29af40fd299da084296d635e296c0c4f293cc1c12931c029290b1ed12907653628f9aa7628e7344628da5ab3289969d0282ad52b282aaa3b2802ed4327db75e5278b7ca5275bfc032757fe68274f2814274327e3272670ce27240e7a26dda5a6269fc3552676b7c72608a2b82604191425fe02b425c8bcd825c1039625b64e9e2579799f251ff9a024fc21ca24d8077c249ed592246cacb8245d917e2409cb5223daaaca2378220f234373e322e8322522d2918722cbbd572273fc40226f8be622485010223b4133223761b022340cba2229f33e2203a0be21e86689219409bf214186472132c337211924c520d9d26220d44a1520ae554020a3fdbf209fd9b1
  | 7, 4 => 0x34480bfe3407e6ab33f944ca33dc524a33c7430733a2557d331534613283eaf0328181fc327dfa05321f523231d1db6931b8a78d315b24cc3159cd543154b1213109063e30f8a76830c1874830be633530a4d5ff30833300304d85d6300cc547300855542fd2803f2f54374e2f4f3ae72f3605002f30353c2f1cdf502f01caf22effaede2ee83a8a2ec3067e2ea3725f2ea2529b2e5488252e2d98992e1c74ad2de1a7bd2dbddca92d7556fd2d42abed2cc663a72ca18c992bebff812bc18b0f2ba56a5f2b895bc02b87e9732b7c21eb2b7899f42b33cd122b0f830c2adb17f52acc7b582a994cca2a3912242a23f4e02a1bc42929f8957f29e3487529c92c4f
  | 7, 5 => 0x3ea0d5ee3e4be91d3e43a00d3e0eeced3e0109173df1af803dd4e5803dc122773db7b0323da6c0433d98530b3d8a41553d6d90453d58aac73cd24bcf3cc33cfd3cabcc2d3ca71c6e3c94d2bd3bbfd1513ba5b52b3b997b553b8dcaae3b869eb03b8014423b24764f3b0d46bc3af99c2c3af7f12a3a7e856d3a7944eb3a6769953a4bc6ec3a12801f39e7351939c9e25339c4b5a939ab11f4399419c339823dbe396f1cf43966426b395d73d2395d477e3944da053927368d390ca17338ed7a2d3846089137ffac0336c2c61036ae2358369d1aea365c1b033652973f3608647035ed1f1335d31eca35aeeea3356e6ab7353188ad352a871634a6bbf3347ab70e
  | 7, 6 => 0x4b0f9b704afb74aa4ae021dc4ad913654a2d75e249f3be6f49dd75b74991c11b498c6bec495953bc48a6f855485aadf0484b38dc48471d16483e998a4800f8fb47fa2491479248a7472c79c2471a17ac46eb99b446dbfe3246b293ca466efa6446007c0b45c7f05645553f8844f1bd3d445e0ad844509a2a4434ab20441b814543bd80ee43ad75c14392a18e4371731e436df6ca434e2aa443442cca4343825842cc11f3428bfec142870bdb426d23c94234e402421b4828421a610e41ee1c4e4183e57e4141bd05412677a840f0403b40ec952a406ff8b6406732c9402e194f400fab323f8ec7693f84e48c3f61959f3f5170263f0028873ec585cf3eb5fbe9
  | 7, 7 => 0x53fe502253eaa0b453caa52a53c3432c53b74a9a53a7f16d5392541d5374d844536a91e2535bbafb53580fea53387eaa530a146a52ab4345529eb8125288d81751faa84251ea0e2251bceae651a1b0b45127d968512140b0510e3f3a50da0ef250d6549e50c3c1f5503ee005502950cc5025c54b5009142e4fe731ea4fce385c4fc893494f594f494f3b394e4f0b84d34ef326dc4ef179db4ecbfa234ec64ed34e3532564e04f6154deb255e4db3d8414daf738d4d974eeb4d7ce0cc4d745a754d6c88044d3320ad4d32f97f4d2bcbe84cf7253d4cdeec904cc975b84ca95ac74c83a5fa4c52afd94bda97b44b94d3bc4b93572b4b4d97c54b4b224f4b4903c7
  | 7, 8 => 0x5f8e52905f6cf8975f4173ee5e3bffa95e248cf35e21f32a5e0501665ddd122b5d774cf85d378f395d04cb7e5caf013e5c6f7e7f5c6f06355c5f392f5c5a7e655c1a795b5c09febe5bb8ca865bb098da5b839fc65b6d81d35b2f385c5abeb49d5a9addfb5a6d2c2b5a6aa0d55a3f1ea55a18f8a05a170aed59b96e7759a76ea159936b9e593190ac59091d7257cb3d6257b3b76857105f8756cf2e8f56bd3f8856b5173b56a50eb556996fef567c598e566de42456650c99563da6fe562077c355d15a34556ff94e556ef3b3554a7fa655200b3455170b4054c5c3a154adaf95549851f054907275548e528e547e3fb55463fdb55452cfc05429d84b541c01f0
  | 7, 9 => 0x6a38353a6a24140c6a118c1869fc764669fa57be69e5f38469ab92a869944ca7698a675c69837526694e8b3a68fe19c468c920746875f8cb68619d0b67f7f0c367dfa9406792fae06782860067506bad6747949566fc8cd366e9484066e391a566b815de66b778b9669befb8662a61c7661851dc65f834e665cb6ba365a3f96a653df4866464726f6462d218642f99e0642cf16c6403b65763d7187c637cb39063686534632f3cb5630a18df6309a56b62f2ad8e629c57616285074b6275014362551a036252acaa619f7cfe6182bf776176ff93614187b860da198d60c2b5c860a9d6ec5ff72cc25ff310fc5fd7cb9f5fb4f8915faec6035fa1511e5f8fe6f1
  | 7, 10 => 0x74cef60074a65cec74871450746eb0957431295d740f0c9873ec8ea573dba24373a2ad4572cd55e772b15712726aa88372562a0c72379e9672378e61721be5d971ee1d6671e9d2a171bb686170bbaed6708f8134708c04e0706079157041b6be703e3a6a703d20ac70303bef6fdf32616f9c2aad6f6568216f4ed3d16f4e4bbb6f0905f06ed9ebf36e93a4626e3170506e295eb96e0aa3406e0351376dd475796dbcd8ca6d7d4e1a6cf638bd6cf2899a6cdf75ad6ca2f2a26c7766d76c5f0b096c55282c6c4729b16b828e3b6b7f01cc6b40a50a6b34f9f16b1685c86b0090816af45aa56ae472906acca3e36ac05b686ab608506ab5e7476a5d6d8d6a43689a
  | 7, 11 => 0x7ebd748f7ea358697e9c03567e6409c47deab6337dadb6747d8f8cfc7d746d6d7d475ee27d2177ed7d0d2faf7cff4c067caee35a7c9094a27c8e66227c2253c97c09507f7bf4613e7be6350a7bd4fcb57b9617777b6994847b2b14167b2246947b205a2c7b1a1ca07a33cbf27a26ad697a1ed5ca79decae4798cf91f79700894796f77757956009f792ce10d79241d7178cfeaa478c7fc7178c5d11c78c5c47778b1654178756459786ac26e78639acb7856e101780b4f0077cacf20776d562d77353d2376f2570576cfed2f76a18abe7695f685768856e2768628ac75f567b075d8b59375b7627275b65fd375890611754e146e75464230751cf57074d11cd3
  | 7, 12 => 0x884a06e7883da61f880cee86880948ff87ef607b87af6dbb8761b756875bae16873df436872572fa8724175d86f8dd9a86924b80868ac88b8647bd1d8645f255861c2e0f860e251085c0b9b6858ea462856969d58530ccc1852758b6851ac1ba848f9194847892e4845e76be84554d6184514fa883fff40483f8cc0c83af9dc3836a57f883134f6282f8a7a7828287ca82688dbc8266625e82649a20823641d8822b9d0b821ac3468211b84281aa4a1781a40185813e4678812eddf980b0623380aa0daa8096d1e38090e31c808ec84d806297bd80564e05804e43568028538a7f967fc27f70bf077f708b5d7f6a15a97f570ff07f40e1fe7f1426547ef8e5e4
  | 7, 13 => 0x93ce2a8693cbe0d29388ab5b938157f1937bc7e49360934e9329b4689315886a9303171f92d2e28792cbdb9a929de29c926503fb92562fbc9254013c923af09791e919b991d10b01919a97cf917a4b4e9162ab09914badec9126fbd290a06d21908c724c8ff34ee78fd9e90b8fa854608f6d02cd8f5a87fa8ef38f198eb62a0d8e9086588e8f31768e51afca8e4d7ea48e344ac88dc931fe8d906a3a8d84a9798d32f1478d289ce68c97af848c0003358bf404708bee0bd78be6761c8bb224cf8ba4d5568b4ea12b8ab372f48a5d4af88a3541e58a344baf8a2f526189f3052f89d827e9897e9e5c8951777288de689b88c3331f88bb8eed886b02628867a2bc
  | 7, 14 => 0x9d4562d09d16f8909cc42ee09c9822559c2486ca9bd756da9bc1b33b9b92527f9b8654d09b86401d9b7b2b2e9b680f909ad5d2789a552cae9a2705429a1ae87b9a1a2efb9a16eac299e6ba9599d39a8b99be672699a96ef6999572f6998ff080998967bc996999e49964da9a995eda82994f05359927118b9921bf1c98a2e01a98935c5e9886f9ef984822e4981f8bc4981dae729810e8aa97fff7a597bb0c7997b148d0979656a29758876c974009a1973910e496ec295d96c9e3f696c84868966c1a7096673857962e608695e0fb97957fab219564ff67953a25189539aad99531e0ab950e8f5a94b35c5a94a1bc98948a098a9472200c945e3438944b299c
  | 7, 15 => 0xa9e134e3a9bdbe5fa92d13a9a8c8c70fa8ba78a9a7df69cca7beda6da79333fca75ba966a75597eda71f4004a71a47eba6f2a527a6eefa16a6c104b2a6b712faa6206683a5ecd2b1a5bae45ca58a00bea56f79faa55672b6a53e5d47a52e01a8a50c4a0fa4dddfcfa4c2c051a49337c9a476667ba40dcb03a3e62296a3c6529da3b43106a3b4049ba38a8f9aa3663a25a3307e98a30fcab5a2d4b0bba2c5ab50a25afe33a1d49452a1c4a359a1bba7cca16f16eaa16abc05a0df5038a072a506a06e0add9fe99a059fe06cda9fd19a899f73db939f7181e09f4ced1d9f3571869f1e984e9f07a1fc9ebae6bd9e28e6169e2701e89e0341399dd8ccc79dd1253c
  | 7, 16 => 0xb400a480b3bfe351b354df4ab30c7f63b30afdeab2e6f780b2e488ceb25ee802b219a7b7b20a6775b1ea7882b1d7143db1c622e1b14e0abcb13fee63b12eba5eb123c7cdb0eb5c7fb032edd5b023ff7bb00be1b8aff6235bafcb7faaafa095e0af9c5338af750a15af5c0aa0af52cb6aaf478306af44ccefaf24759caf092aa8af047b52aed3ceb9ae25113bae0d60c3aded0827ade2d942adcaebecadc0bf04adadf519ad78068bad49e388ad166f31acba8340ac9d4b7eac9565f9ac82173dac65e7a8ac5bd2c7ac523555ac2d1129ac16f3faabc92984ab8f73dfab739c09ab6b9f0dab1467e0aa9420a4aa5056b2aa4ecee6aa1d5a1ca9f54c86a9f31830
  | 7, 17 => 0xbcb84041bcb49530bcaeb2babc9cfae4bc8c5f21bc8a20bebc59c526bc50956abc21c0afbbfa41b6bbf0f2a6bbc864ccbbc3745abb878fc6bb34bab4bb3418a8bb0dd8c7bb08f23ebb016d98bad1e529bace1b3bba80a4a1ba40646aba0d184dba0ae387b9bf602db9b68751b9b0e6b0b9a18576b99e9bd5b954e260b94cd0e8b9375b9fb8cf2e03b8cb82f2b89a4bd5b8980e8cb88b3d03b846c6edb819a5a7b77241e9b72f2cf1b7223e37b719b056b6d3c395b6d0dfbbb6c626e1b6b254fab68be1d9b6225a98b609db63b5e996d6b5af351fb58ab7feb55bb435b54488cab5410638b5371cfab530286ab50de9bfb50cda0bb50ca888b42f5aa3b4098ec8
  | 7, 18 => 0xc7a5f6c4c7778c84c748471ec7383d11c6ea729bc6db6c58c6ac3bd8c681d85ec66150c4c63c9663c639dd84c5eadf37c5d9fc4ec5bbbe75c579bcffc56630fac5469705c53154c8c5186684c4e4f7ebc4852277c47e3942c47709d4c465a25dc45e17b7c45c655bc43be9b6c4104d41c3e3d5a9c3e0e389c3c9c30fc3c6c763c33ed08dc3246cf4c31792f3c28f7a3bc27ba007c248e519c1dcdf04c1d2ac37c1c6a856c18604b2c17e92afc1384c06c0c99b53c0c41093c0b09d64c095ffadc04b1454c047c27ebfdddbd3bfd91259bfd1185dbfc350b4bf3fd4d6becc7e94be4a9776be3316a8be28b754bdf972cbbde778f5bdc78934bd58cf16bd3de92c
  | 7, 19 => 0xd14d31edd14c61b5d144a0a0d0f9b3c2d0c708b2d0c6a752d0563805d04e8caed0463fbbd045cd86d02fd559d0246889d01e5080d000c238cfe00e55cf765337cf5bf914cf03fb04cf007eb0cefcf6b9ce860bb7ce85770ace4da72fce26e691cdbe22e3cd886acdcd3d5fe9cd2dcdf1cd12cf75ccb0237dccabdf2acc8bc1fbcc88d239cc7f1d10cc669e25cc517cf3cbc6fe9bcbc5e90bcbaffdf0cbaf31f0cb939df8cb84bd7ecb82671bcb37e1d1cb214f4fcb176c72cb03894ccad384d9ca8a5dd7ca5ae829ca427d5fc9f7080bc98068b9c945605bc8f82e7bc8c84686c8af9a56c8a2afbdc8897a0ac861f688c83d4718c80eac0ac7c61fb2c7bc245c
  | 7, 20 => 0xdd455094dd411d6cdd3a5e15dd17d239dc8abbcedc71d6f2dc69924fdc436037dc33cd8bdc198727dbebb762dbbbd8b2db4036e2db34f89ddb19b340dae8fa02da117184d9ec8cf9d988d2ead969bdaed92a8695d8fdc39bd8d6f9bbd8b3a6c1d7ef4a94d7e537bfd7b762f6d78c4370d7835ce7d77898e0d74be65fd74b9fccd725df11d723b091d6d19409d66a4724d64c5e49d63069a2d61e9a62d6037abbd600ba5dd5fe0f03d57e8cc7d56ceadad476dfffd42dbc0fd40d082cd3e17c61d3bf3db6d3b13f3bd3ab63aad39f0defd39c51fed3984e2ad352ac23d345fb93d28a48fcd275bea4d260198fd25b286bd202a09cd1ffc9acd1d9204fd1a23c66
  | 7, 21 => 0xe7d97a98e7911db5e776ca17e6afeeeae6ac7296e6912d39e6904ae3e668c321e64b1501e6422b07e603d098e5fd3d0de5e99108e5d3c32de5abbc3ae59bc692e528c86ce523c675e485ba91e44caa7be42b10f6e4205b86e3a16ab6e35afae6e32084a6e2c36058e29529a0e293de15e27f78bfe2534f7fe23d0160e22c6feae2225662e20e9720e1e899f6e17adff9e157204de13de105e0f8803fe0dd078ce0db54b5e0a2eb0ae08e32fbe062fcdbe0560425e02fe6a6e02c7275e0112d18dfac8e58df7e4a35df75648adf71e8a8df358e02deea97d0dee69a17de966681de8e167bde50faa1de096a95de02e232ddbba01fdd7ee344dd6b91dedd4c2fc8
  | 7, 22 => 0xf3c522d2f337167cf3061b36f273dbfef2536c16f25056e8f2366f09f21c923ff1ee5b8bf1e2f5d1f1c787a8f1284784f1116d86f10f8f43f0e53804f0b3f493f0b3b958f0a4b23ff0970b03f043c8f6efd70c9eefd50b66ef9e0145ef458bdfef2bee39ef18e4afef04a3ddeed1d2f7eecfa477ee5ea42fee573222ee163b0aedb6af93edb5ee6dedb54efbedb1d2a7ed853575ed0991efecdecc6ceca9b022ec3e3a6cec1a5c24eb8d1f50eb477ce2eb12ade9eab89a10ea5ac554ea0c0d75e9f35729e9dfdecfe9d2a346e9c8c069e9c4ab8de984d8d0e95de944e8eb90d0e8bf35bbe8bdf12de8a85c02e8a59ddce898e48ee85a06bfe7efaa47e7df2950
  | 7, 23 => 0xfa3cb1a0fa06cc4ff9f6ba5df9dc8960f9ceb346f9b12052f9a96a0df9a9375ef9807218f96935f7f928661ef926833ff8e60afef8d54773f8b68fc1f888fb72f874c9fbf873e710f85763bff8452433f8029c7af801f80bf7daad3ff7b43823f7ae3510f78595cbf780c77cf77d9447f766e720f702fcf0f6d0cfe9f6be1b59f6968bb6f6928dfdf64e9701f63a0a61f62f1631f5ef30d3f5d73308f5c285e8f5a78820f52ec368f51b9b1bf4f61812f4e2068bf4c404daf4c3c61ff4b1f035f498790ff4959a9af48dc47df4763a64f4683be9f463534cf44badfaf44aa8f3f447d024f43bbc7df436afb4f43337e1f4216b0bf4162c1df3f424f1f3e65ab9
  | 7, 24 => 0xffba6adbffa1947eff8e5b83ff8e117aff625247ff3d0c90ff3a73d5ff1872bdff07581cfe8323fafd9c6aa0fd97ee0efd5aec58fcead502fc792c06fc75436bfc6db308fc6a6169fc67ec09fc5978d2fc56c853fbdaedf6fbccd141fbc92630fbc6e395fb9fd784fb763187fb70a0bdfb5e3d05fb44f4a7fb3c0fc5fac7be76fa7ee474fa6d2ca9
  | 8, 0 => 0x174d8864168f19c115c9f8f415b7a10e14e4c63814d87607144d75e413e03d4013d5d67113b9b29913b0aa69139e092c1398ef501363b45d13525e1412afea601297dbf8127e084312621fea12125046120d0f3e12034bf41147512f1134d98b10cf47f7100673930ff72b020c5d09e50c3965cf0b0609310abeb7b10ab35a530a7c280e0a79ceff0a6e173a0a4627ff0a1fa6d609362f25090539cd07e8d250076dbcc5072f7f9a072b44210703f3cf06e1b52406d3b6a90455b23903adfa42039fa6b50335e21d030b9f2e030285c302c61e3b02b2e7c002794b780207384501dbcf0801701e9d0163536b01203cb5009a68d5006724390028e6e6001a2430
  | 8, 1 => 0x2b1fd4852ae1f8ba2adb030f2ad6a3842a92cbe42a23fcd82a134ad92a03bd0c29cf964b29b90324299e18fb28f9aa7628f77bf628e43b1e28d33cda286ba29d283e128927fb74ab27dc96a02629e4ba2603f20d25cf8ed225050bbd24b7414724582c842456a3632433e4f422cbe4a522643afd21fceae321f21be5216a7a5e211ed87820d7c66920d53b2f20d44a152073dbac1f6c42e51f5f298b1f598dcd1e52e8751d6cc1251d29cf891cf51ab41ceb37d71ca7503e1c8ec7671bfa5e071bcad3701b2c93f61a8a871e1a80a4a91a69146e19d9378519cec22119adf713191da051190c087619056fde18d249fc18be3e0018275124179e92531783eafc
  | 8, 2 => 0x3fa2db913f3c68383ea9d6383e8e344a3e70b6583d6ce5633c72e43a3c47a3c83bef7fd43b6409d33b20111c3ac0c3fa3ab903833a3de66b39def1f9394fb8b4392c4c5d38bf936638b59803379bce5137839df33758d8c136c21e23357b3705351f4ba5351f28e73517af4534a6bbf3348ca9593415ef49340a2dc333fa8a6f3380ffa732b0d2f132a3cb593271372f326090e23229cf8a321af59831e4c1ee316461b03158e5f730f8a76830be633530bd704130ba657c307e3de22f407caf2efb36e42eeb9d9e2ecb0af82e8161812e5e87332e4ff8b42e33970b2de250752d8fa4172d3767d92d137bb42c54b4db2c07c3d52b7606152b6a57012b61d085
  | 8, 3 => 0x56bc14ea561caa3e55b0691a555817c954faa4b65464510053fc49d053af9a6d536d36bc535bbafb53580fea52f4ce4052c743405259d3f651e8ca4851b693ab5193eedc51755fe34fd860234fb656414f3dc68f4f2eb7bd4ef8d9b44d2c78994c52afd94c3413564bda97b44bc1e32f4bb054c54b7de22049ae78a448c49ed048812873485d335648262bfc47aa8650479eb2bf4750e8494747e7a84729fcca462e36a145c7f056454ab35b451c491b44a1f9124464ac9d44542e9c443d19be4424224d4340ea8c431145a44273a13c423aaae84210a9cf41cdcf1041bf3ebf41bedf38416b83fa41579f7d4129e34b411db98440c24e1740bb73743fb6052e
  | 8, 4 => 0x69f4777369a020e96990f250697b9b7e694327da6905f1de68cac95767c38335676a836c66e9ba7566a00faf6633c4bb65c297b665a3f96a6589e6d065386bc564f452d764981988632f3cb562f4f7ad6256236e6252acaa623d59bb61c4ca0961aab76f619d587e6176ff93615cecf961437d3a60de9ed75ffebdc45fe8db155fdbcaf95fcb7c025f9c88fb5ed814615ec4e5225e76f40d5e46c38d5e2929975e10b92b5d5a6afc5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c09abb45bbbe13e5b5f44915b104e755b03cc9f5ad63cb15aaf22835a659f515a5db14f5a3189ca59e3bf54595bcad858afec95583a9aa15709eed656cab362
  | 8, 5 => 0x7caee35a7c64df8a7c29ac4f7bf5a68f7be7163e7be224367be06ce07b71e4607b6994847b4f81ea7adff66a7a915ed17a72d5957a4a86af79fe75a079fcbc3979eed83c79eac4a47922f37978bbf1df78684b4e781bbe8877f911f8778082467761408c7718055976cfed2f768099a47656ba3b75ae762f75a3384474a65cec74202eff740f0c9873f2d57473d65445739aba4d737e3fee731551ac71d87357712eded371246430709007b3705be07b702538916ffb47d66fed42076efb5b9c6ecdba586e9f6f316e2fbe2a6def1a866ddf9bf86ddf391b6d7021b16d0443e06ccba2d86c7230226c21c35c6bd100ab6ba28d866b6945db6ab65cf36aad1ab5
  | 8, 6 => 0x916cbbed913ca0a890f3b9b090bff9e9904481bd903fd50c9016997d90063eec8fd5b8278f9deae28f7e85b78f2c762c8ebfc4d98ea617348e51afca8d3fc2168cf9d90f8cf5db518ca131358ca08ee28bfe1f158bf9ac1f8bf8ef468b485b348b46ae338b313f378a80765f8a59084f8a31c0758a2c30a9896c615488f3d1a288d05816887fc317887d9a7e878f7c00873abcfc873a7812869920c3867a87588679d8ee863e8dca862c0e7884554d618379858d8335bccb82912c5381825f1681609163815e91d7814eb24380bf2f298096d1e380761e00805cdfa18028538a7f4e6f717f4caa8d7e64327c7e439ce07e29b6107dd906fd7dbe67387d4fed50
  | 8, 7 => 0xa53e5d47a50c4a0fa4df4548a4dddfcfa4a1cf37a44f8f04a3bc95ada3a5a005a2dc573ea2bcd0bba2b5914ca2856c09a230c1eda22ad984a1798e48a12d1aaea1227608a0df5038a09fc588a0580e3aa01ea3699fdffdca9f7083209e80c2f39e7fde839d74f3089d5b548d9d4346a79d1eedb49cf9dcd99cf57c319cacdeca9c8471599c702a6a9c35912b9b2729919b2579739a1ae87b99f35381999d40fd99563c299953801d9917c93398ede31198a02c33986b230f9856c76d98183d3a97a08bf0973ed5bb973e1753971b78fa96bfd52d9631d63d9570bdbb946db52f93ef512a936e5d7d9315886a92fa430d9292db56924c0e4492251e76919acc22
  | 8, 8 => 0xbcfc50b1bceb6dddbca76cc7bc61b383bb314856baf6b536bad1e529bac266c8ba7e2584b95728e1b917cd8fb8a6039ab88be143b7f3667ab78bf1b0b777c4cfb7687b7fb6e81122b6cc9902b54ee1f2b4c678f3b428e0a8b3a73663b36f1e86b34acaf8b3294770b3030af2b2eae545b2de2e72b270e6dfb1c7f7b8b1b9b89cb1902a73b1835a13b08cb4d5afb0dd90af890e33ae97cbcaadeac070adb40031ada8e087ad414d38acfa78fdac928002ac857047aba938e9aba72f48ab8d39dcaaab0016aa8f5ebaaa83b7faaa3c91deaa2928b5a9c4022ca9167427a8b166afa89c5e09a8836763a7a52599a7451c10a7325707a69ea38aa6132c8fa5efcd55
  | 8, 9 => 0xd2e7ae7fd2353266d22a196ad220727dd170931fd134612bd051f780cf7e006acee4c0d7ce791111cdfdc547cd8669b3cd75390ecd3d5fe9cd1d64afccabdf2acc5e2bf6cb9ed109cb61fcc4cb510693cb4a5d35cb0bf4d2caada87dcaa8a944ca6f605dca247a61c9c5b1c5c9a9074bc9819739c954b4f9c93813c2c87dfbd2c8755623c85c2247c8056c20c7ac80f8c74fc98cc749d4ecc5c05a0ac57678aac50d2899c4d96a24c4c3a943c4852277c467ff31c397ce49c2f82f95c2e1d632c28f7a3bc25b793ec24a4dcbc249bed2c2054b3fc1c7c6d9c1b2fdc6c16ff612c0b1d38bc0277fcec01f313fbf05185fbe91cc00be9151c1be3cff8dbdbf2075
  | 8, 10 => 0xe8083267e7c3012de7b46f4be7a23e5ee6e25abfe6c9add1e6b6c017e61bc707e60659a2e5b3348ae591dc4ae57b7d34e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e27ec387e15a8946e06c94e1dffc3c88dff6d8e6dfb16006dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cddd2676c2dba22175db9cc1d4da67937eda3bba91da117184d980a4dad92f797bd909a4cbd8bf007fd7e537bfd7db7475d7cb2525d76b586dd7575791d744e4e4d702bf77d64c5e49d6416443d6324223d553ab03d54d50f2d513ef94d4f91132d4f48d21d4e71ac7d49761c3d4289873d4029aa7d3261dd9d303e22a
  | 8, 11 => 0xffa1947eff8781e4fea82cddfe1aa226fe02d276fd7c02acfd3f6a72fcfd74c7fc9a46a4fc53be82fbd7cab9fbb7c077faea3f8cfa3b72c5f9eda84ff8213c27f80e543ff7e6fda7f7e6f7f4f7705476f6968bb6f5d284e5f5b7f4c5f52ca743f4ea3e47f4e5aef1f4d26aa8f4a87c20f2d80fa1f2d76f2bf2cdd8a2f2301733f16dda4df1585dc2f1551f9cf06af465f02010b5efd70c9eefac982cef463ff4ee5c5056ee573222ee43f5cfed235708ec49cb77ec02065cebedfa60ebba85faeb9a0147eb6e52dfea5ac554e9f35729e9b0e5b2e92c52d1
  | 9, 0 => 0xfb97cd91f7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c9544dabc56e85b2c2f82f95b777c4cfb398956eb34acaf8aa83b7faa11191f4904481bd867a875885e9baae7be7163e6aa6156163e0daa35c19f36451755fe34d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe429b9032419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ffccfcccffccfcccffccfcccffccfcccffa0f0a0ffa0f0a0ffa0f0a0ffa0f0a0ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffccffccf0c0f0c0ffccffcc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff000000000000000000
  | 0, 1 => 0xffccf0c0ffccf0c0ffccf0c0ffccf0c0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffccffccffccffccffccffccffccffccffff0000ff000000ffff0000ff000000ffccff88ff88ff88ffccff88ff88ff88f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffccffccffc0ffc0ffccffccffc0ffc0ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
  | 0, 2 => 0xffccffccff88ff88ffccffccff88ff88ffffffff00000000ffff000000000000ff00f000ff00f000ff00f000ff00f000cccccccccccccccccccccccccccccccca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffccffccf080f080ffccffccf080f080ff00ff00ff00ff00ff00ff00ff00ff00ffccffccf0c0f0c0ffccffccf0c0f0c0
  | 0, 3 => 0xffffffffff00ff00ffffffff00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffff0f0fffff0f00000000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff88ff88ff80ff80ff88ff88ff80ff80ffcc0000ff880000ffcc0000ff880000f0c0f0c0f080f080f0c0f0c0f080f080ffffffffffa0ffa00000000000000000
  | 0, 4 => 0xfffffffff0f0f0f0ffffffff00000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffff0f0f0f00000000000000000ffaaffaaffa0ffa0ffaaffaaffa0ffa0fffffffff0a0f0a0fffffffff0a0f0a0ffccffccff80ff80ffccffccff80ff80ffffffffffaaffaa0000000000000000ffffffffff00ff00ffffffffff00ff00
  | 0, 5 => 0xffffffffff00ff00ff00ff00ff00ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0cccc888888888888cccc8888888888880000ffff0000ffff0000ffff0000ffffffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffaaaaaaaaff00ff00aa00aa00ff00ff00ff00ff000000000000000000ffccf0c0f0c0f0c0ffccf0c0f0c0f0c0
  | 0, 6 => 0xff00ff00ff00ff00ff00ff00ff00fffff0fff0fff0fff0fff0fff0fff0fff0fffffffff0f0f0f0fffffffff0f0f0f0cccccccc88888888cccccccc88888888ffccffcc00000000ffccffcc00000000ffffffffffccffcc0000000000000000ffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000
  | 0, 7 => 0x33333333333333333333333333333333ffffffffccccccccccccccccccccccccffffffffffa0ffa0ffffffffffa0ffa0ffcc0000ffcc0000ffcc0000ffcc0000ffaaffaaf0a0f0a0f0a0f0a0f0a0f0a00000000000000000ffffffffffffffffcccccccc88888888ccccccccccccccccff000000ff000000ff000000ff000000
  | 0, 8 => 0xffffffffaa88aa88ffffffffaa88aa8800000000ffffffff00000000ffffffff00000000f0a0f0a000000000f0a0f0a00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f8888888888888888ccccccccccccccccffaaffaaf0a0f0a0ff00ff00f000f000fffffffffffff0f0ffff0000ffff0000ffffffffffffffffff00ff00ff00ff00
  | 0, 9 => 0xff00ff0000ff00ffff00ff0000ff00ffffccffccaa88aa88cccccccc88888888fffffffff0f0f0f0ff00ff00f000f000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffffaaaaaaaaffffffffaaaaaaaaf0a0f0a0f0a0f0a0ffaaffaaffaaffaaccccccccc0c0c0c0ccccccccc0c0c0c0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0
  | 0, 10 => 0xf0f0f0f0f0f0f0f00000000000000000ff88ff88ff88ff88ff88ff88ff88ff88ffff0000ffff0000ffcc0000ffcc0000aa88aa88aa88aa88aa88aa88aa88aa88ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ff00ff00aa00aa00ff00ff00aa00aa00ffccffcc88888888ffccffcc88888888ffccffccaa88aa88ffccffccaa88aa88
  | 0, 11 => 0xfffffffff0f0f0f0ccccccccc0c0c0c088888888888888888888888888888888ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ff00ff0000000000cccccccccccccccccccccccc00000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000
  | 0, 12 => 0xf0c0f0c0f0c0f0c0ffccffccffccffccffff000000000000ffff000000000000000000000f0f0f0f000000000f0f0f0fff00ff0000000000ff00ff0000000000cccccccccc88cc88cccccccccc88cc88f0c0f0c0f0c0f0c00000000000000000ffff0000ffff00000000000000000000ff00ff00ff00f000ff00ff00ff00f000
  | 0, 13 => 0xffccffcca080a080ffccffcca080a080f0f0f0f0f0f0f0f0ffffffffffffffffffaaf0a0f0a0f0a0ffaaf0a0f0a0f0a0005f005f005f005f005f005f005f005f55555555555555555555555555555555ff00ff00ff00ff00ff000000ff000000ff88ff88f080f080ff88ff88f080f0800033ffff0033ffff0033ffff0033ffff
  | 0, 14 => 0xcccccccc88888888cccc888888888888aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffaaffaaffaaffaa0000000000000000ffffffffff000000ffffffffff000000ffffffff00000000ffccffcc00000000ffccffccffccffcc0000000000000000ffff0000ffff00000000ffff0000ffffffffffffffff0000ffffffffffff0000
  | 0, 15 => 0xffffffffffff0000ffff0000ffff00000000000000550055ffffffffffffffff003300330f3f0f3f003300330f3f0f3fffff0000ffaa0000ffff0000ffaa0000ffaaffaaffaaffaaffaaffaaffaaffaaffffffffffaaffaaff00ff00ff00ff00fff0fff0f0f0f0f0ff00ff0000000000f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0
  | 1, 0 => 0xaa88aa88aa88aa88ffccffccffccffccffffffff88888888ffffffff88888888fffff0f0fff0f0f0ffff0000ff000000ffff0000ffff0000ffff0000f0f00000ffccffccaa88aa88ffccffcc00000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fffffffff0c0f0c0fffffffff0c0f0c0ffffffffffffffffffffffff00000000
  | 1, 1 => 0xf5f0f5f000000000f5f0f5f00000000ffffffffffffffff00000000f0a0f0a0f0a0f0a0ffffffffffffffff00330033003300330033003300330033fffffffff0f0f0f0f0f0f0f0f0f0f0f0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0ffee0000ffee0000ffee0000ffee0000ff00ff00f000f000ff00ff00f000f000
  | 1, 2 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000330033007700770033003300770077fffff0a0f0a0f0a0fffff0a0f0a0f0a0ffffffffff00ff00ffccffccff00ff00ffaaffaaf0a0f0a0aaaaaaaaa0a0a0a0ffccaa88aa88aa88ffccaa88aa88aa88fff0f0f0fff0f0f00000000000000000cc88cc88cc88cc88cccccccccccccccc
  | 1, 3 => 0xfffffffff0a0f0a0f0a0f0a0f0a0f0a0ffffffffa0a0a0a0ffffffff00000000005500550f5f0f5f005500550f5f0f5fffa0ffa0ffa0ffa000000000000000000000ffffffff00000000ffffffff0000ffffffffffffffffffff0000ffff0000ffffffffffff00000000000000000000a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a0
  | 1, 4 => 0xffffffffaaaaaaaa0000000000000000aa88aa88a080a080aa88aa88a080a080ffaaffaaffaaffaaff00ff00ff00ff00ffccccccff888888ffccccccff888888ffff00000000ffffffff00000000ffffffccffccffccffccffccffcc00000000ff00ff00ff00ff00ff00ff00aa00aa00ffffffffff88ff880000000000000000
  | 1, 5 => 0xffffffffff000000ff000000ff0000008888888888888888cccccccc8888888800000000f0f0f0f000000000f0f0f0f0aaaaaaaaaa88aa88aaaaaaaaaa88aa88fffffffff0a0f0a00000000000000000cccc8888cc888888cccc8888cc88888800330033557755770033003355775577ffa0ffa0f0a0f0a0ffa0ffa0f0a0f0a0
  | 1, 6 => 0xffaaffaaf0a0f0a0ffaaffaa00000000ffaaffaa00000000ffaaffaa00000000ffccffccff88ff88cccccccc88888888f0f0f0f0f0f0f0f0f0f00000f0f00000ff88ff88ff88ff880000000000000000fffff0f0fffff0f0fffff0f0fffff0f0fffffffffff0fff00000000000000000ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 7 => 0xffaa0000ffaa0000ffaa0000ffaa0000cccccc88cccccc88cccccc88cccccc88fffffffffff0f0f000000000000000000f0f0f0f0f0f0f0f00000000000000008888888888888888cccc8888cccc8888aaaaaa88aaaaaa88aaaaaa88aaaaaa88f0f0f0f0f0a0f0a00000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | 1, 8 => 0xff0000ffff0000ffff0000ffff0000fff0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0ffccccccaa888888ffccccccaa888888ffffffff0000000000000000ffffffffccccccccc080c080ccccccccc080c080f0a0f0a0f0a0f0a00000000000000000ffffffffffaaffaaffffffff0000000088cc88cc8888888888cc88cc88888888
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000000ff0fff00ff0fff00ff0fff00ff0fffffffffff88888888cccccccc88888888ff00ff00ff00ff00ff00ff00f000f000ff88ff88ff88ff88ffccffccffccffccffff0000ff000000ffff000000000000ffaaffaaf0a0f0a00000000000000000aaaaaaaaa0a0a0a00000000000000000
  | 1, 10 => 0xffffffffffffffffccccccccccccccccffccccccffccccccffccccccffccccccfffffffff0f0f0f0ffff0000f0f00000ffffffff00000000cccccccc00000000ffccffccf0c0f0c0ccccccccc0c0c0c0ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff0000aaaa00000000ffff0000ffffffff0000ffff0000
  | 1, 11 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa000f0f0f000f0f0f000f0f0f000f0f0f00000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffccffccccccccccffccffccccccccccffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 12 => 0xfffafffaf0f0f0f0fffafffaf0f0f0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaafafafafaaaaaaaaafafafaffffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffff00aa00aa00aa00aa00aa00aa00aa00aafffffffff0f0f0f0fffff0f0f0f0f0f0
  | 1, 13 => 0x55555555ffffffffffffffffffffffffaaaaaaaaffffffff00000000ccccccccccccccccccccccccffffffff00000000555555550000000055555555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 14 => 0xcccccccccccccccccccc0000cccc0000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffaaaaffffffffffffaaaa00000000aaaaaaaa00000000aaaaaaaaf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffff888888888888ffff888888888888ffffffffffffffffaaaaaaaaaaaaaaaa00000f0f00000f0f00000f0f00000f0f
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f0000000055555555555555550000000000000000f0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000550055005500550055005500550055000000000f0f0f0fffffffffffffffffffccffccffccffcccccccccccccccccc
  | 2, 0 => 0xffffffffaaaaaaaaffaaffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffccffccffccffccfffffafaf0f0f0f0fffffafaf0f0f0f0ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0ffffff0f0fff0f0f0fffff0f0fff0f0f0ffffffff888888880000000000000000
  | 2, 1 => 0xccccccccccccccccccccccccc0c0c0c00000ffff00ffffff0000ffff00ffffffffccffccffccffccffcc0000ffcc0000ffff0000ffff00ffffff0000ffff00ff00000000ffffffffffffffffffffffff00cc00cc00cc00cc00cc00cc00cc00cc55555555505050505555555550505050fffc0000fffc0000fffc0000fffc0000
  | 2, 2 => 0xffffaaaaaaaaaaaa0000000000000000ffffffffffccffccffccffccffccffccccccffffccccffffccccffffccccffffccccccccc0c0c0c0cccccccc00000000ffaaffaaaaaaaaaaff00ff0000000000000000000f0f0f0f0000000000000000f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000
  | 2, 3 => 0xfffffffffafafafafffffffffafafafaffffa0a0a0a0a0a0ffffa0a0a0a0a0a00000ffff0000ff000000ffff0000ff00ffaaffaaffaaffaaffffffffffffffffffeeffeeaaaaaaaaffeeffeeaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffff00ffffff00ffffff0000ffff0000c0c0c0c0c0c0c0c0cccccccccccccccc
  | 2, 4 => 0xa0a0a0a0a0a0a0a0ffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa008888888888888888ffffffffffffffff0f0f0f0f0f0f0f0f0f0f00000f0f000033333030333330303333303033333030ff88ff8888888888ff88ff8888888888fffffffff0f0f0f0fcfcfcfcf0f0f0f0ccccccccddddddddccccccccdddddddd
  | 2, 5 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaaffff0000fff00000ffff0000fff0000000000000ffffffff0000ffffffffffffffffffffffaaffaaffaaffaaffaaffaaccccccccccccc0c0ccccccccccccc0c0000000000000000000ff00ff00ff00ffaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0ffffffaaffffffaaffffffaaffffffaa
  | 2, 6 => 0x550055005500555555555555555555000000005f5f5f5f000000005f5f5f5fffffffff00000000aaaaaaaa00000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0033333300333333003333330033333355555555555555555500550055005500fffcfffcf0f0f0f0fffcfffcf0f0f0f0
  | 2, 7 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffeeffeeffeeffeeffeeffeeffeeffeeffff0000aaaa0000ffff0000aaaa0000ffffffff0f0f0f0fffffffff00000000ffffffffff88ff88ffffffffff88ff8800ff00f000ff00f000ff00f000ff00f0ccccccccccccccccccccffffccccffff
  | 2, 8 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaafff0f0f0fff0f0f0ff000000ff000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff0000000000ffffffff00000000ffff0000
  | 2, 9 => 0xff88ff88ff88ff888888888888888888000000000000ffff0000ffff0000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffffffff00aa00aaffffffff00aa00aacccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaa
  | 2, 10 => 0xffffffffccccccccffffffffccccccccfffffffff0f0f0f0fafafafaf0f0f0f0ddddddddddddddddcccccccccccccccc0000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaccccccccffffffffccccccccffffffff00000000555555555555555555555555
  | 2, 11 => 0xaaaaafafaaaaafafaaaaafafaaaaafafff00ff00ff55ff55ff00ff00ff55ff5500000f0f0f0f0f0f00000f0f0f0f0f0f00000000ffff0000ffff0000ffff0000fffffffffffffffffffffffff0f0f0f0fffffcfcf0f0f0f0fffffcfcf0f0f0f0ccccffffccccccccccccffffcccccccc00555555005555550055555500555555
  | 2, 12 => 0xff00ff00aa00aa00ff00ff00aa00aaffffaaaaffffaaaaffffaaaaffffaaaaff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaaffccffcceecceeccffccffcceecceeccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ff000000ff000000ffff0000ffff0000
  | 2, 13 => 0xf000f000f0f0f0f0f000f000f0f0f0f00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffffffff0000ffff0000ffff0000fffffffffffffff0fff0fffffffffff0fff0000000000f0f0f0f00000000fffffffffffffffff0f0f0f0fffffffffffffffffffff0f0f0f0f0f0ffff000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 2, 14 => 0xff000000ff000000ff000000ff00ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffff0033ffff0033ffff0033ffff0033cccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffccccffffccccffffccccffffccccffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 2, 15 => 0xf0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000afafafafafafafafaaaaaaaaaaaaaaaaff00ffffff00ffffff00ffffff00ffff
  | 3, 0 => 0x330033333333330033003333333333fffafffaaaaaaaaafffafffaaaaaaaaa3333333333333333333300003333000055445544554455445544554455445544ffffffff00000000ffffaaaa00000000ffffffffaaaaaaaacccccccc88888888ffffffffccccccccffccffccccccccccffffaaaaaaaaaaaaffff000000000000
  | 3, 1 => 0xff00ff00ff00ff0000000000000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a000770077007700770077007700770077ffaaffaaaaaaaaaa0000000000000000ffffffffffaaffaaffffffffaaaaaaaaffffffffffccffccffffffffffccffccffffffffffffffffffaaffaaffaaffaa
  | 3, 2 => 0xff00ff00ff00ff00ffffffffffffffffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f00000000000330033003300333333333333333333ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffaaffaaffaaffffffaaffaaffaa
  | 3, 3 => 0xff00ffffff00ff00ff00ffffff00ff0000000000ffaaffaa00000000ffaaffaafffff0f0f0f0f0f00000000000000000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c00000ffcc0000ffcc0000ffcc0000ffccf0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000cccc0000cccc0000
  | 3, 4 => 0x5500550055005500ff00ff00ff00fff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5cccccccccfcfcfcfcccccccccfcfcfcf0000ffff0000ffff0000ffffffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffffaa888888aa888888aa888888aa888888ffffffff00000000ff00ff0000000000
  | 3, 5 => 0xffffffccffffffccffffffccffffffcc00550055005500550000000000000000ffffffffffaaaaaaffffffffffaaaaaaffff0000ffcc0000ffff0000ffcc0000fffffff0f0f0f0f0fffffff0f0f0f0f0fff0fff000000000fff0fff000000000aabbaabbaabbaabbaabbaabbaabbaabbccccccccccc0ccc0ccccccccccc0ccc0
  | 3, 6 => 0xf000f0f0f0f0f000f000f0f0f0f0f00000000005500550000000000550055ffffccccaaaa8888ffffccccaaaa88880f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000000000aaaaaaaa0000000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaafffffffffffff0f0fffffffffffff0f0
  | 3, 7 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055ffffffffffffffffffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffccccffffcccccccccccccccccccc00000000555555550000000000000000
  | 3, 8 => 0xffccffccfcccfcccffccffccfcccfcccffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0fffffffff0f0f0f0aaaaaaaaa0a0a0a0ccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 3, 9 => 0xccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ffffff00ffff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffffffffccffccccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaafffff0f000000000fffff0f000000000ccccddddccccddddccccddddccccdddd
  | 3, 10 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
  | 3, 11 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555ffffaaaa00000000ffffaaaa00000000ffaaffaaffaaffaaffaaffaa00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaa88aa8888888888aa88aa8888888888ff00ff00ff00ff00ff00ff00ffffffffffaaaaaaffaaaaaaff000000ff000000
  | 3, 12 => 0xaa88aa88aa88aa888888888888888888f0f0f0f0f0f0f0f0f0f0f0f0ffffffff5555555555555555555555550000000000550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000ffccaa88ffccaa88ffccaa88ffccaa88aaaa0000aaaaaaaaaaaa0000aaaaaaaa000000005555555500000000ffffffff
  | 3, 13 => 0x3333333333333333ffffffff55555555ffffffff000000000000ffff0000ffffffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00ff00ff000000ff0000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0000000007777777700000000777777770000000000ff00ff0000000000ff00ff
  | 3, 14 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafcfcfcfcfcfcfcfcfccccccccccccccccaaaaaaaa888888888888888888888888ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000
  | 3, 15 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa00000000ffffffffffff0000ffffffffffff33333333303030303333333330303030ffaacc88ffaacc88ffaacc88ffaacc88
  | 4, 0 => 0xfffffffffff0f0f0fffffffffff0f0f0fffffffff0f0f0f0fff0fff0f0f0f0f0ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00fff00000fff00000fff00000fff00000ffaaaaaaffaaaaaa0000000000000000aaaaaaaaaaaaaaaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 4, 1 => 0xffffffffa0a0a0a00000000000000000ff00ff00ffffffffff00ff00ffffffffffaaffaacc88cc88ffaaffaacc88cc88ffffffff00550055ffffffff00550055ffffffffffaaffaaffffffffff00ff00ff888888ff888888ff888888ff888888ffaaffaafaaafaaaffaaffaafaaafaaaffffff00ff00ff00ffffff00ff00ff00
  | 4, 2 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc000000000000ffff000000000000ffff55555555555555555555000055550000fff0fff0f0f0f0f0000000000000000033333333222222223333333322222222
  | 4, 3 => 0xccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff0000000000003333000033330000333300003333aaaaffffaaaaffffaaaaffffaaaaffffffffffff888888888888888888888888ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 4, 4 => 0xffffffffeeeeeeeeffffffffeeeeeeee00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0ffff00000000000000005555555555555555
  | 4, 5 => 0xffffaaaaffffaaaa0000000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000ffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000fffafffafffafffafffafffafffafffa00000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 4, 6 => 0xfffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffff0000cccc0000ffff0000cccc0000ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00
  | 4, 7 => 0xfff0fff0fff0fff00000000000000000ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff000000005555000055550000555500005555ffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000
  | 4, 8 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0
  | 4, 9 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x7c03040010114070300d078045058110501307540700c1c05c04501c030401b0114070681106404501c030340a06140703017028045058150501301140700c1204404501c030400e01140700c0f03804501c03034050114070300b02804501c030240801140700c06014045
  | 5, 0, 1 => 0x2700c0d00400501c0c0342601141f00c0d00425501c030402401142301c0308804501c0c0340a08542000c02004045
  | 6, 0, 0 => 0x700c110ec140118000e80700c110283960000700c170e00a01180001c03098140dc0460000700c3605c0a0118000d40700c0d0900460002701c030443401180000c330440a004326000070c411050010c180001c030bc1e050046000070b8030442d01180001c030381505004600007020110502c0118000ac0700c150500460000700c2a028140a580001c030a011004046
  | 6, 0, 1 => 0x700c11124010c18000e80700c110504860004701c3c0440a01180000c11050461140460003a0d40700c1110d80001c030d0440dc0460003501c030442d01180001c03028430dc0460000700c111081401180001c0c0440a0d004600007104110501301180001c031000a0d02960000700c1e0fc3701180001c030441e0f80460003d01c030340a01180001c3c0441e050046
  | 6, 0, 2 => 0x700c500444401180001c030340a14c0460000700c520281408580001c03144110280460000700c0d0201101180001c500f0110280460000313c0a0500101180001c030440a1380460000700c4d050010a580001c0a0d0370b0046000070f0111300101180001c030440a0501860004b01c030401101180001c0d0f00e0280460003a01c030541404d8000e80700c4a044146
  | 6, 0, 3 => 0x16044140046115d80001c031801404c0460003a01c03078140dd80001c030445f1780460003c0440a1504601180001c500440a0b004600007174380283401180000c5c0285b0045860002000c331680101180000c08044141180460003a01c030441e0fd80001c0d0380a0b004600059044140045815d80001c0c1580a0500460000715411028540118000e80700c11098146
  | 6, 0, 4 => 0x700c6a0781401180001c41044490040460000700c2f0281408580001c031a4110500460003a01c11028340b18000800700c170280460002700c2f0500101180001c110d02c010576000070445a0046801180001c0319c110040460000700c17028040a580001c660541404c0460003a01c030443411180001c03044341940460002000c640286301180001c3c04401010626
  | 6, 0, 5 => 0x700c10004040a587419811050010105770000700c110504408580000c730440a0047260000700c0d0040015d80719811050130101d7000070440a050011c580000c0a0d037118046000070f0560440a0118001c0660441e0500460000700c6f0440a01180001c0305c0a0dc0460006e01c030443401180001c031b4110500460000700c0d0286c01180001c03040111ac046
  | 6, 0, 6 => 0x71f0110781401180001c030407b0440460000700c7a028140a580000c500440a1180460002000c79050010118001b83a01c030444360002001c030400101180001c030bc7805004600007164110283401180000c160440a1dc0460000700c100447601180001c11028140b0216000030340e0284601180001c03008110040460000700c2f028141d5800080031900a0d0046
  | 6, 0, 7 => 0x7154110285e01180001c030441e0502160003a00c110283411980001c03208110d004600016070110500101180012c070f0111680460003a01c0305c11029800204070f011004046000801fc2f028140058001f80700c1102814600003044341180415d80001c03040010dc0460000700c601240101180001c0305c110105760003501c3c0445401180001c03044011f4046
  | 6, 0, 8 => 0x7224110781401180001c030181504c0460000700c0e2201401180001c03020110500460002301c030503701180001c03028630dc0460003a01c0321c110298000f0110285e1180460002000c3302854011807198560e00a0500470008601c3c0440a01180001c030141505004600007214110500101180001c84044140042560002301c030443f01180001c0320c11028046
  | 6, 0, 9 => 0x700c100445401180001c031700a0d0046000070541404c2c01180001c11028541a00460003501c030247b011800238030440a05001600007044141202c01180700c11050010002570008d01c030441401180001c03070110d00460000700c0d0440a08580001c3c0440a0043260000700c110788c0118000d40700c340dc0460000700c1122c3401180001c110508a0b0046
  | 6, 0, 10 => 0x700c1c158140118000e82301c030441460000700c11050930118000e80700c11028636000070441e0fc2c01180001c03044140947560000700c920440a0118000d40700c5004404600007044260502c01180719811050010109170000703011078140118000d40700c0d0380460003a01c030440a24180001c030441423c046000030440a050460858000e80700c10044016
  | 6, 0, 11 => 0x726815050130118001981105001264576000070f05a004040a580000c1105098118046000071f011028140858000e83501c03044346000070f01125c0101180001c110d0440b00460000700c100441301180001c0305c520280460000700c110289601180001c9500c110500460000700c940285e01180001c11028430b004600007078140dc2c01180001c0303c1104c046
  | 6, 0, 12 => 0x2780700c1105004095c0005815028140040460003a01c03028430dd80000c150501311804600003044141204601180001c3c1ec111680460000700c0a0b43701180001c03140110280460000700c0d004250a5800080070f05a0040460000700c110509d0118000d4070f01117804601c031581105004095c0001c030341504c0460000700c0d028042718000440a0500126c046
  | 6, 0, 13 => 0x8000c110283416180001c0305c1111004600003078140dc4601180001c110285e1a00460000700c150283401180000c110783f118046000031cc111680101180000c11098141180460000700c110281428180001c030449f0500460002000c330285e0118000e8070441e0502c60003501c03044140858000800700c0d0780460000700c0d0442601180001c3c168010dc046
  | 6, 0, 14 => 0x71f0110981401180001c032940a05000600011028340b04601180001c59044140042560003a01c3c0445a00580001c03290110280460000705c110282c01180028c11028140040460000700c100445e0118000e80700c110282d600003288110280116180000c110d0441180460000700ca1028340118000e80700c1110c57600007030110281408580000c1102843118046
  | 6, 0, 15 => 0x70f00a150040a58000e8030441e05046600003058110283401180001c030380a2300460006e0e80700c110d180001c030440a2a40460000700ca80441401180001c0304426050216000070403c0440101180001c030340a29c2960000700c10044a60118000e80700c0d0441e60003a01c0319c1100580001c590441e05004600007268110283418580001c030440a050216
  | 6, 1, 0 => 0x305c110284601180001c17068110280460000700c4a0441401180001c3c0440a2b0046000070f00a1503701180001c0304414010ab60003501c030444301180007c03044140042560000700c080503701180001c0c0440a2a80460002001c030340a085800080070f00a1500460000700c080443f01180001c10044010b0046000071fc11028340118000802700c0d004046
  | 6, 1, 1 => 0x72c8030340e01180001c0322014004b160000700c0a050012c1800080031900a050216198112bc0a05001011c0000c730440a1500460000700c2f028340118000e80700c11028ae60003501c110d02c01180001c031701e0500460000304434118ad01180001c03140111680460000700c5c0500109580008c07044140b004600007030110981401180001c11028630b0046
  | 6, 1, 2 => 0x700c11050760c180008c032d8110500460002301c030341101180001c03024880040460000700c11028b50118000800700c500280460008d0e80700c1105180011c030cc11028046000030401100446011800058112d0140046160003a01c3c0440a15183501c0304414010b370000700c50028040a58000e80700c080441460002700c110500100180001c9a0441404c1d6
  | 6, 1, 3 => 0x3500c110d04601180001c03054490040460000700c340dc0415d80001c3c0440a2e80460000700c11050212e58000e80700c1110c4460003501c0305c1101180001c3c0285e0102960000700c0d028002e180008c0304414118046000030440a18c4601180001c031400a0dc046000b205811050130118000800700c0d0980460000700cb70441401180005811028140041d6
  | 6, 1, 4 => 0x8000c1107814161800304030440a050586000070f00a1783701180001c03028c00dc0460006e01c030444301180001cbf0440a2f80460003507c030340101180001c0304414004bd60003a01c11028430b180001c0304434010bc60003a01c03028340dd8000e80700c11028bb60002001c3c0285e01180001c031700a050a76000070440a0b42c01180001c0d0f011078046
  | 6, 1, 5 => 0x31cc110285e01180001c03314110280460000700c110283f08580001c41044141d80460000700c050441401180001c031a80a0d0046000030440a0500131180008c0700c1130c0460003a01c03140110298000e80700c11050c260002000c64098140118000e80700c0d0380a600007034110782c01180001c7c0440a18c0460000700c110d00409580001c0314011010576
  | 6, 1, 6 => 0x3058110781401180001c0304011010b860003501c030446301180001c0304414010c96000070300d1ec0a01180001c4104414010c860000700c170441901180001c0321c110280460000731c0a0500101180001c03028140dc2160003a01c030443415d8000e80700c113181460000700c110286308580001c9a0441e0506160007019811028340118000441e0502c118046
  | 6, 1, 7 => 0x700c10044010118000f01116801118046000071f0110283401180001c7f0441e0500460003a00c110284311980001c03050133380460000700c11028cd01180001c030441404c3060000700ccc050010958000e80700ccb0440a600070198110282d01180000c110282d1180460003a01c3c0440a17980001c550445a00404601cca044140040415dc0001c0302011124046
  | 6, 1, 8 => 0x700ca10281429d80001cd5044140046160008600c11028d401180001c03044d3004046000d201c0c0340a01180001c030440a0d02160000700c242201401180001cd10440a0d004600003034110784601180001c03180141d8046000070b8030443401180001c0c0440a18c0460008100c330440101180001c03044140845760000734011028140058001641133c14004586
  | 6, 1, 9 => 0x8600c330440a01181f00c1105001160577
  | 7, 0, 0 => 0x3a01c03208110500170002701c11050010b00470002000c640281404c0470004b01c9a0440a05061701c03044af028140040480002000c33028140040470000700c0a16c010dc047000070440a0048c0b00470004b0440a0502c1180470000700c2f028140040470003501c0304414364047000d80d40700c110500470000700c0a35c5e0dc0470008016411028140045870003501c03358110040470000700c56028140dc047
  | 7, 0, 1 => 0x3a0d40700c11050767000e000c1604414004047000070343c0445a0040470002301c031ec1105004707c0700c110281417804800007164110281404c0470000703011050011100470000700cdf0440a0fc0470000700c11028d70047270000700c1105001378047000030340a004463740470003a01c0304414370017000000d40700c110d00460000700cdb0440a1ac0470000700c40050011102970000700cda0440a050047
  | 7, 0, 2 => 0x70440a050011a00470000700c3c0445a0040470003501c03044143a00470000700ce71ec110500470000726811028143986170000700c1102814394047000071000a050010b02970000717438028141780470003501c030441400430700007390030440a050047000070440a38c010b00470003a01c03044cf0500170000700c110283e004047000e200c11028140040470003a01c03028140dce170003a01c030445a050017
  | 7, 0, 3 => 0x700c1105044010757000070b803034110040470000700c11028ed0040470000700c08044140040470000700cd60440a010b870000700c11050443b0047000073ac03044140105770003a0d40700c110043f70000700c11028143a80470003a0d40700c7b04414700007044010fc440b00470003a01c0303411028137000030440a050e9118047000071ec11050440b0047000070343c0440a1ac0470000700c0d0285e010297
  | 7, 0, 4 => 0x700c11028143c47570003a01ceb00c110281470002001c030340a1780470003a0d40700c140043770003512c0700c111240470000700c11050133c00470003a01c030448b050017000ef01c030440a0500470000705001110370b004700007268030441e0500470000700c10044140040470004b00c160440a0500470006e0e84b01c030441470000700c110505e194047000ee01c03028140dc04701c03198560440a050048
  | 7, 0, 5 => 0x70440a0502c0107570000703411168010b00470003a00c110281404c4670000700c5c050010105770004b01c7f0440a0500470000700c113d8140042570008000c1133c14004587000f501c030440a0d0047000070440a0502c3b00470000700c820441404c0470003a01c030440a050f470003501c0303411010b870000700c0d044f30040470003a01c03070110500170000700c1112401194047000073c8030440a050047
  | 7, 0, 6 => 0x700c110283f3e804700003058110281439804700007044b4050010b00470000700c1102814364047000f901c03044140040470008000c11028141ac587000d801c030440a0500470003a01c11028141782c7000700b866044140040470002001c0336c0a0040470002e00c1105001118047000d201c030440a0fc0470000700c11028f81780470000700c0d0440a010a770000700c400440a0507570003501c03044f7004047
  | 7, 0, 7 => 0x3a01c030440a35c5e70003500c1105046010b87000030440a050e1118047000d201c03028140dc0470003a01c03158110281470000700c11050013fc0470003501c0304414010fe700007044fd050010b00470000001c11078140b0046000070440a050fc0b004700007034110286b0b00470000700c0d0285e0dc0470003a01c031700a050017000070343c028010102970000700c5c028143ec047000d201c030440a18c047
  | 7, 0, 8 => 0x71743805001110047000030440a05046010a770000341811028141180470000726811028140049970006e01c03044141780470000700d050440a1780470000741003044140040470000700c0a050373e80470000740c11028140046170000700d0202814004047000072240d0440a0040470003a01c030440a16c0170003501c03034110040470008000c1122c14004587000074040c044140040470000700c1102814011007
  | 7, 0, 9 => 0x700c1122c1404c0470003501c03044144240470008601c03028140dc0470003501c031a814004047000073ac030440a0b40470000700c1102814004307000074200d0440a0040470000700c0d004440102970000700d070440a0500470000700cdf044140105770000700c11050e81200470002701c03034110040470002001c0d0f00a0040470000700c11050e51940470004b00c0d0440a1180470003a01c03028140dcb87
  | 7, 0, 10 => 0x700d0d0440a0040470003a01c0337c110281470000700c11078140107570008000c5c028140045870000700c11078140105870000700c1c0441404c0470000726811028141ac6170003a01c031ec110281470000743011028140040470010b200030440a050017000071ec11078140b0047000070440a0050a0b004700011028141ac2c118047000070343c1ec110280470000302814178371180470003501c03050130dc047
  | 7, 0, 11 => 0x700c0a050fb0dc047000074440304414004047000070343c028010dc047000030440a0048c118047000070340a0042c0102970011000c11028140040470003501c030450f0040470004b00c11050462b40470003501c03038110500470007005811028140040470002001c0303401110047000070440a05001438047000700d466044140040470003500c1105001118047000350ac0700c11050047000074040304414004047
  | 7, 0, 12 => 0xd801c030440a10c0470003512c07044140b0047000070300d0440a0040470000700d160440a004047000071981c044140040470000700c11029151780470003a3b80700c110281470000700c0d1ec1111004700011028140b0463d00470000700c1105004094b870002701c03045140040470002700c11050011180470003a01c03028140043770008000c110285b0045870000700c1144c0a0500470000700c1105001011127
  | 7, 0, 13 => 0x700d1b03411028047000d80e80700c110504470002001c0d028010b0047000000e80700c110284360000700c15028010fc0470011a01c030440a050047000074640a050010dc0470004b01c030bc0a0500470003a01c11050011102c70003a01c030440a4600170003501c41044140040470002000c640281417804700007044140042c1940470000700c11028140111770000700c5c0281404c0470000700c113e001110047
  | 7, 0, 14 => 0x305811028141ac0470000700cd504414004047000070440a05001474047000070347b0440a0b0047000031000a050011182970000700c010dd0a0105770006e0e80700c110506b70000700c111480a0d00470000001c3c0445a00404601c6604438028141780480000716411028141780470008000c11028010fc5870011c01c030440a0500470000700c6a02814010b870000700c0d004440dc0470008000c7b0440a050587
  | 7, 0, 15 => 0x3034730440a0040470004b01c030440a0f80470004b01c3c0440a0500470000700c11484140040470000c0440a05001118047000701981102814010b870000700c11029203b00470000700c0d0440a0107570000700c110500101025700003044010fc441180470011f01c030440a0d0047000031ec11050441180470000700c0d0440a3b0047000070440a3e0010b0047000d201c030441401057700007478030440a050047
  | 7, 1, 0 => 0x1250e80700c110281470000700c1105001490047000071fc11028141ac047000070340a004370b00470000700c0d044b40040470000700cdb044010105770003a01c03028010dd0a7000d80e8070440a0502c70003a01c03034110285e70000700c11029200040470000700c11050041d4c270000700c110280148c0470000700d220440a0500470000700c11050fa0105770008000c0a050010dc5870004b01c030283f0dc047
  | 7, 1, 1 => 0x74a0030441e050047000072687b0440a0506170006e01c11050010b00470012701c030440a05004700011028010fc2c1180470007b0440a0502c118047000070440a051260b004700007174030441e0500470003a01c030440a050fa70007001c030440a0d00470000700c0d044fd0040470000001c03034110780460000305001110371180470000700c500440a0040470003a3480700c11028147000d201c030440a0d0047
  | 7, 1, 2 => 0x3a2180700c110281470007019811028140040470000700c0a050014a8297000030440a050011180470000700c82044141780470000700c82044144a40470000700c11028140109c7000030440a050460107570006e3600700c11050047000030341116801118047000071fc1122c140040470000700c6a2d0140040470000726811028010fc617000030440a050463b00470003a01c0336c110280170000700ca502814010297
  | 7, 1, 3 => 0xc11078141180460000700c0d1ec110780470002001c032940a0500470000700c110500109429700003034110286b1180470002000c6405001110047000072680a050010dc6170000700c11078d70500470000a050010dc2c11804700003044b405001118047000070343c044010105770003a00c11028141784670003a0d40700c110501370000700d2c0bc0a0500470000700c110541404c0470003501c030452b004047
  | 7, 1, 4 => 0x700c11028014c8047000072c831044140040470000716411050011100470000700c11028144c40470000700d30044140040470000700c11028144bc0470003a01c030440a050fb70003a01c0d0f011028017000070343c0440a1500470003501d2e044140040470000710411028140040470000700cbf0441e0500470004b01c0335811028047000030440a050014b40470004b01c11028140b004700003044fd05001118047
  | 7, 1, 5 => 0x2001c030441e0500470000305811028010fc0470003512c0700c0d0440470000700c11028144d8047000030587b0440a0500470006e0e80700c110043f70004b00c11028144d40470000700c3c0440a1500470003501c0304414010a770013401c030440a0d0047000201900a050010b00470006e0e80700c7b0441470003501c0341811050047000070440a0502c4cc0470000700c113cc012300470000303411028463d0047
  | 7, 1, 6 => 0x700c0a050014e40470000700cdb0440a04c0470000700c1122c141780470008000c11050011605770004b01c030443f0105770003501c8404414004047000070440a050e60b00470003a01c03034110044470003501c03180140040470003501c031ec11124047000031ec1107814118047000030440a0050a1180470000700c11029380040470000700c0d044011940470000700ca5028140dc0470000700c11028144dc047
  | 7, 1, 7 => 0x700c2f028141ac0470000700d3d0441e0500470003a01c030540a050017000071fc11028010fc047000070b80304414010b87000030580a050010dc0470000700d3c0440a0d0047000071fc7b0440a0500470013b01c03044140040470000700c1c044141780470013a01c030440a0500470006e0e80700c140043770005d0e00a0500111804700007034110042c0105770003501c110506b0b00470003501c030505e0dc047
  | 7, 1, 8 => 0x304414004461940470003a01c0d0440a0042c70000703411028540b00470003501c03044012300470003512c0304414118047000071f01102814004047000030440a050015000470006e0e80700c11460017000070f011168140040470003a12c0700c110283f70004b01c03050370105770008000c11028143ec5870003501c03124010dc0470000700c0a4fc010dc0470000700c110293e050047000030340a00446010297
  | 7, 1, 9 => 0x700c11510140040470002000c0d02801118047000070343c0440a04c0470004b01c0304414010bc70003a12c0700c0a0503770000700c110281450c0470000700c5c028141780470004b01c03028340dc0470002700c11050010105870003a00c1105001110467000d80e80700c0d0440a70000700c2f22c140040470000700c11050015080470003a01c030440a0d0047000035040a05001118047000071fc0a050010dc047
  | 7, 1, 10 => 0x3501c0310014004297000072c803044490040470000700c11029490040470000720811050010b004700007520030440a050047000030440a3e0011180470000700c0d0441e0500470006e01c0303411004047000030347b0440a118047000070b80304414004047001470440a0500151804700007268110500118457700011050010b0460105770d40700c11050010100080000700c110283e1ac0470006e01c0304414514047
  | 7, 1, 11 => 0x700c110281453c047000070440a050015380470000700c7b0454d0500470003501c11050760b0047000030340a004371180470003501c0c044140040470014c0440a0500152c0470000700c113cc14004047000d80e8030440a0504670014a01c03028140dc0470000700c11028140042170000734411028140040470000704414370010b00470003a0440a050010b0467000074b811028140040470000700c1122c3e004047
  | 7, 1, 12 => 0x700c115480a0500470008000c110281404c5870004b01c030440a480047000030440a5445e11804700003044010fc462b4047000030440a051261180470004b00cb60440a050047000031ec11050462b404700007044cf050010b00470004b01c03034110280470000700c1102814010a770000700c110288c010b870004b01c03044140102570000700c110281454004700007028140dce10b0047000070445a050010b0047
  | 7, 1, 13 => 0x700cd60440a1ac0470003501c110043f0b00470004b01c03140110280470003501c7b044140b0047000070f00a050010102970015701c3c0440a0040470000703411028130b00470000700c11168d70040470000700c1155814004047000072101102814004047000d201c031480a0500470000700c1102955010fe7000073ac03044141100470000700c0a05001550047001530e80700c110281470006e00c1105001118047
  | 7, 1, 14 => 0x757011028140040470015b01c03044140042570000700c0a124010dc0470000756803044140040470000700c2f028010fc0470000719815028140040470000700c11029590040470000700c7b0bc0a05004700003050010dc462b40470003501c03044140107570003a01c03294110281470004b01c031a80a0500470000700c11028145600470004701c03034110280470003501c03044143b0047000030581105001010577
  | 7, 1, 15 => 0x700c5c050011100470002001c3c02814004047000071fc11050010105770000700c0d0444c0040470003a00c160440a0500170000001c03020110500460007012c660440a0500470000700d5e0440a050047000073ac11028140b00470000700c11028012300470004b00c11028141180470003501c14004370b0047000070448b050010b00470000700c11050015740470000700c40028140a4b870003a0d40700c110505e7
  | 7, 2, 0 => 0x110281404c2c1180470000758011028140040470000700c110281457c0470003a12c0700c110505770004b01c03044340105770003a0d40700c111240170003a01c030440a4fc0170000700c1122c14364047000070301102814010b870000742011028140040470000700c0d140110280470003501c03034111ac047000070440a0502c3d00470000700c1102814010217000071640d0440a0040470000707011050010b0047
  | 7, 2, 1 => 0x700d650440a0500470003a01d6400c110281470003a12c0700c110283470004b01c0358c110280470003a01c7f0440a0500170000700c6a028143980470000700c11028145880470000700c110281429c2970000758411028140040470000001c3c0440a1500460000700c7b0283f0dc0470000700c11220141d80470000700c7b0440a0f804700007268110281404c617000070f07b0440a0500470000700c1102814160757
  | 7, 2, 2 => 0x700c11534143e80470000303411004460105770000700d69044140040470003501c03044014280470003500c110506b118047000070440a35c5e0b0047000590440a050011180470000715811028140b00470000700c0a0f8010dc0470000700c7b02011050047000070f00a050010dc047000030440a050e61180470016800c160440a0500470000700c110281459c047000071700a050010b0047000075993c0440a050047
  | 7, 2, 3 => 0x700ca20440a0040470003501c0303401010297000074a0bf0440a0500470000700c560440a35c0470003501c5d0e0140040470000700c403f4140042970003a01c03028141ac37700007028140dc2c010b870000700cdb0440a1780470000700cdf044141100470016a01c030441400404707c030440a050010105880000700c150293f004047000070440a16c010b00470000703011028140040470008001c030440a0d0047
  | 7, 2, 4 => 0x16c01c03220140040470000700c11028143b00470000700c0d0440101062701c660440a050010101d8000071ec11028140b004700003058110281404c0470006e0e80700c11050137000801fc11028140045870003500c11050463d00470000700c0d044dc0040470003a00c0d0440a0044670000303411028541180470002009c03044140040470002001c033580a0040470000700d1b0440a0500470000700c11050015ac047
  | 7, 2, 5 => 0x71fc110281404c047000200d40700c0d004047000070343c0440a1780470000700c0d044cf0040470002001c030440a0502170000700c11028145c0047000031cc1102814004047000030456f050011180470000700c11028d90fc0470000700c1102814010757000d801c030440a0fc0470004b01c7c0440a0500470000737c11028140b00470000700c0d044015b80470003501c03034111d8047000070440a050015b4047
  | 7, 2, 6 => 0x3a5c80700c110500170003501c03044f80040470003a01c030440a124017000075c43c0440a0040470000700c0a050d90dc047000030441437001118047000d801c03028140dc0470000700c2f05001010577000ee01c11028140b00470003501c030347b0440470003a00c1105001118ad70000700c110506b01025707c0700c1102814010b880009a05811028140046170000320811050011180470000702814004370b0047
  | 7, 2, 7 => 0x700c11028145d80470000700c01110374280470000700c0d028040a4b8700003028140dce1118047000030445a05001118047000075d40d0440a004047000072681c04414004047000030440a5d0011180470003500c11050761180470003a01c035cc110500170000001c03028340dc0460003a0d407044140042c7000071743802814010b870000700c7b0443f0105770004b01c2e00c110500470000700c3c0440a178047
  | 7, 2, 8 => 0x700c7b05037010577000070f011050010105770000700c11028e80fc047000075e811028140040470004b01c030440a05021700003044cf05001118047000073ac0303411028047000d201c03044141100470004b01cd10440a0500470003501c03034010dc0470003a01c030bc0a0500170000700c6a028141ac0470000700c0d0448b0040470000700c1105179010bc7000075e00a050015dc047000d80e83501c03044147
  | 7, 2, 9 => 0x2001c030340a010b870000340c11028140045870000700c11028145f40470000700cdb044011100470007019811028141ac0470003500c110043f1180470008000c11028141785870000700c115f0140040470003500c7b044141180470000303411028131180470000700c11050443e8047000030440a050015ec5870000700c1105065010b870000700c010fc370105770000700c110f8010105770003a01c031ec110283f7
  | 7, 2, 10 => 0x700d800440a0500470003500c1400437118047000030448b05001118047000d201c11028140b00470000700c110043f010bc70003a01c03028010fc3770003a01c030440a0f80170000700c7b04414010bc70003a01c031ec0a0503770000700c11050015fc0470003a01c3c0440a05001700007028010dd0a0b004700007034110285e0b00470000700d050440a0047270000700c1122c145f80470002001c0c0340a004047
  | 7, 2, 11 => 0x700c660440a0d00470000700c11050011940470000700d810440a0040470000700c1400437010bc70000700c11050760102570003512c0700c110500470000736c11028010b00470008000c2f028140045870003a01c11028140b0b87000030701105001118047000070440a050fa0b00470000700c0d15811028047000703ac660440a0500470000001c030340e0280460000700c11028f8010b87000eb00c1102814118047
  | 7, 2, 12 => 0x726811028141786170000700c11028016140470002001c030340a00404700011028141782c1180470004b09c0700c110500470003501c11050130b00470000700c40028144982970004b01c030440a2300470008601c11028140b00470000700c0d0440a6100470018300c11028140040470000700c0d02837010b870000700c11028146080470000001c0314011028046000070343c044011100470007f0581102814004047
  | 7, 2, 13 => 0x8000c110283e0045870008601c030440a35c0470000700d880441e0500470000700c11050d90105770006e01c0304414010b870000700c110280161c047000d801c0304414010577000200d403190140040470000700c110043f0102570000700d860440a050047000031700a050011180470000700c7b044140102570000700c2f0281404c0470000700cd604401010577000072c803050130dc0470000700c0a3dc010dc047
  | 7, 2, 14 => 0x700c110a80a0500470003a01c03358110280170003501c59044140040470000700c0a05037010fe7000072c803038110500470003a01c11028140042c70000001c0304434010576000070440a050fb0b0047000030440a16c011180470000700c11028146300470000700c11028140118b70002b01cb200c11050047000030440a35c5e1180470018a01c030440a0500470018900c330440a004047000031581102814118047
  | 7, 2, 15 => 0x8000c11050011105870004b01c030443f1100470000700c0d028010118f7000ee01c03034110280470000700c110283e04c0470000700c1163814004047198110e00a05001010588000d201c030441e0500470000700c6a028010fc047000590440a050010105870003a01c030440a050d970004b01c031000a050297000d80e80700c110281470000700c140043701025700003028140dc46010b870000700c1c04414634047
  | 7, 3, 0 => 0x3a0d40700c0d0440170006e01c030441400404700007640030440a0500470003501c0303411150047000701987b0440a0500470000703411004440b00470000700c1102951178047000031ec110281411804701c030e00a050010100080007001c030441e0500470000738003044140040470000700c11078143e80470000700c40028140040070000700c1105004094c87000000e80700c110283460004b01c0c0440a050047
  | 7, 3, 1 => 0x2000c6402814010b87000070540a050010b0047000070b803044141ac0470004b01c03050440dc0470003a01c03044010fc577000160440a050010106170019201d910440a0500170003501c03040110040470000700c112201404c0470003a01c031ec110505770000305811028141780470006e0e80700c110505e70000337c11028141180470000700c11050e80105770000700c660440a0b40470007019811028010fc047
  | 7, 3, 2 => 0x8000c1102814364587000071fc11028141780470000700c0e028140dc0470004b01c0303411168047000ee00c11028141180470008101c03034110040470003a01c030440a050e870000001c3c0440a178046000701980a050010dc047000800440a050010b05870004b01c110283f0b00470000302814004371180470002b01c03028140dc0470000700c110280164c0470000700c14004372b4047000200306402814004047
  | 7, 3, 3 => 0x700c11028146580470004b01c0a050370b00470000700c11654140040470003500c11650140040470000726811050011106170003a0d403044140044670002001c030442605004700011050011102c1180470003501c0304414004b17000070b8eb00c110500470000700c400440a0d004701c660443802814010b881d00700c1105001010578000071641102814010b870003a01c03050010dc5770007f1981102814004047
  | 7, 3, 4 => 0xd80e80700c110284370003a01c0303411028b870003501c03050373840470000700c0d0440a3e8047000030459a050011180470003a01c0304414004bc701c0304414004580a45780000700c0a0512f0dc0470003a01d1100c110500170000700cd60440a04c0470000700c1166414004047000d200cb60440a0500470000700c11029981780470000732811028140040470019701c030340a004047000d201c0303411028047
  | 7, 3, 5 => 0x3028010dd0a1180470000767c0a050010b004700007164110281400404700003034110285e1180470003501c030341104c0470003a4680700c110281470003a01cb200c110501370008601c03034110280470003a01c030440a3dc017000030440a050466780470000700c11168012300470000700c11050010119d70000700c113e19c0040470000700c1102814000b87000071fc2f0281400404700007034110280166c047
  | 7, 3, 6 => 0x700c11029a30500470000768811028140040470003a01c030440a050fe7000071fc110283e004047000030440a050fa1180470000001c030440a0502160000700c8204414010b870000700c11028340106170000700c110286b2300470000700cd60440a684047000071f07b0440a0500470003501c0302411004047000d200c11028141180470011c0e80700c110281470002000da0028140040470000700c500440a050047
  | 7, 3, 7 => 0x3a01c030441e0500470000700d2c0440a050047000075d411028012300470003501c03045a5004047000070440a050016900470000700c0d0440a0043270004b01c5d0e00a0500470003a01c03034110280170000700c6a050010105770003501ceb00c110500470000305811050011100470000336c11028011180470000700c11134140040470003a01c03044140042570003a00c1102814118b870000700c0f0440a004047
  | 7, 3, 8 => 0x7019811050010105770003500daa044140040470000700c0d0440a6a40470003501c03045a8004047000070b803044010fc0470000700c110281469c047000072c8030541404c0470003500c1105013118047000070b8031ec110500470000729411028140b00470000700c11698140040470000700c100440a0040470008600c11028141180470004b01c030340a01029700007034550440a0040470003507c0304414004047
  | 7, 3, 9 => 0x1ad01c030440a050047000160440a050010b00470003a12c0700c110504470006e0e807044140042c70004b01c03044341100470000700c7b0440a050217001270e80700c110281470003a01c030281404c377000076b00d0440a0040470000700c40028141ac2970003501c110505e0b00470004b01c0304414194047000076ac03044140040470003a01c031a80a0500170000700c0d02801010007000071fc1105001110047
  | 7, 3, 10 => 0x4b01c110502c0105770003a0ac0700c110281470003501c11124010b0047000030440a050fb1180470003a01c0304414004ad70000700c1102814004b17000070440a4fc010b00470000703011028141ac0470000d0f011028011180470002012c0700c0d0280470006e3603a01c03044147000070b803050010dc0470000700c1102814011ae70000700c2f028141780470003501c0317014004047000072681502814004047
  | 7, 3, 11 => 0x3501c0305037010b870000700c1122c14010b870000700c11050015b80470004b01c030440a3e00470008000c0d0440a0045870003501c030445b0040470000700c330445a0040470000700c110283f010a770003a01c0303811028147000076bc3c0440a0040470000700c0a0048c0102970000700d060440a0fc0470003501c03044d71780470003a1c0660440a0500170003501c03158110500470003a00c1102814004467
  | 7, 3, 12 => 0x72c8660441404c0470004b01c030340a0dc0470000700c1105013010257000030440a05046011b270000726811028f70046170000700c0a05037010a77000070f01102801010727000076c40c0440a050047000d201c7c0440a0500470000303411004441180470000700c110283e1780470000700c1c04414010b87000071fc11028143640470003a12c070440a0502c70004b01c11028340b0047001b001c03044141d8047
  | 7, 3, 13 => 0x76d4030440a0500470002701c03044010fc0470003501c030440a0d00470002701c031ec110500470006e12c0700c110500470004b00c110283f11804700007028141ac370b00470000700c7b0440a2300470003501c0337c110500470000700c11050016d0047000030540a05001118047001b300c1102814004047000072247b0440a0500470000700c360347b0280470003501c031ec110500470002001c0302801230047
  | 7, 3, 14 => 0x353b80700c110500470000700c11029a50040470000700c110505f0040470000700c11220490040470000700c1102814011b87000072680d0440a004617000073ac030440a0500470000700c11050016dc0470003501c03050010dc0470000700c1122c140040470000d0440a0042c1180470000700c2f0283e0040470000700c6a0281404c047000075d411028140040470000700c11028146d80470000700c5c02814010b87
  | 7, 3, 15 => 0x700c2f050011100470000700c1102834118047000072686a028140046170000700dbc0440a0500470000700c0d0449700404700070198110281404c047001bb01c030440a0500470002701c03050010dc047000ee00c1102814010587000d201c030440a050217000076e8030440a0500470000700c11029b91780470000700c0a004372300470004b00c0a050371180470000700c11028340b0047000076c4030440a050047
  | 7, 4, 0 => 0x30440a05001709c170009a0440a05001118617000070440a124010b00470000700c11029c00500470000703011028010fc047000070307b0440a0500470000001c030541404c0460000700c7b0443f11004700011050010b0462b40470000700c0d16801010297000070440a051bf0b00470000305811028f70040470000700cd60440a1780470000700c40028010fc297000076f8030440a05004700007045bd050010b0047
  | 7, 4, 1 => 0x3501c03034111780470003501c0371c110040470000700dc60440a0500470008001c030441e0500470001f01c030340a0040470000700c11050017140470002012c031900a0500470000717438028141ac0470000700c0a0503759c0470006e0e80700c110514570003a01c0371011028017000c101c030440a0500470000700c0d29411028047000070e00a0500170c0470008001c03044140042570013401c030440a050a77
  | 7, 4, 2 => 0x700d06044140105770004b01c590440a050047000030580d0440a004047000d20d40700c110500470002001c030345a004047000070300a050010dc0470006e0e80700c0d0440170000700c010fc440dc047000070bc0a050010b00470000700c110f8011100470000700c11029c80040470000700c7b050440dc0470003501c0300437428047000070f011050011100470003a01c2e00c110500170000700c0d0286b010297
  | 7, 4, 3 => 0x2001c030340a1ac0470000329411028141180470003501c0336c110040470003572403044140040470003a0d40700c11050b870000700c110283f0107570003a01c030440a050e170000700c0d1ec111680470003501c03044143e80470000700c110283f3b00470000700d880440a0507570000700c110506b1940470004b01c03034110105770000700c110500429c5770000700c2f02814364047000071ec110283f0b0047
  | 7, 4, 4 => 0x700c0d168010dc0470001604438028140040470003500c110505e1180470000700c0a050373b00470003a12c0700c0d0440a7000073583c0440a00404700007028010fc370b00470003a01c0372811028147000352180700c110500470003a01c030440a050a77000070440a0f8010b0047000071ec0a050370b00470003a01c03418110281470000700c1102834010a77000071fc0d0440a004047000030586a02814004047
  | 7, 4, 5 => 0x700cb4050010dc0470000700c110048c0105770004b00c11050460105770003a01c11028141ac2c70003500c11124011180470003a01c0302814178377000030440a4fc011180470000700c7b044147300470000700c11029cb0040470000700c11028f81ac0470000001c030441e0fc0460000700c111900a0d00470000700c110283e3640470006e0e803044140044670000700c0a050370107570000700c1169401194047
  | 7, 4, 6 => 0xd201c0c0440a0500470000700cd6044011100470000001c03078140dc0460003a0d40700c110500170019701c037480a0500170000700c0d0286b0dc0470003501c0d0f0110040470000700dd10440a0500470000700c11050012645770000700d050445a0040470000700ce704414004047000070b803044147400470004b01c0305c11028047000070b803045cf0040470000373811028141180470000700dcd02814004047
  | 7, 4, 7 => 0x3a01c030440a0048c70003a12c030440a050467000070b8030441404c0470000700c11028542300470000704414754010b00470004b00c11028341180470000700c0d045d400404700007268030440a0d00470000700c11050d91100470000700c111e4140040470000700c11050130101d7001d300c1102814004047000d801c03044141100470004b01c03208110500470007f0440a050011180470000700cfd050010dc047
  | 7, 4, 8 => 0x700c11028146780470000717438028010fc0470000700c11050761940470000700c40050010a45770000700c11029a92300470000700d160bc0a0040470000700c117600a0500470003a01d600440a0500170000700c1175c1404c0470000304414004467580470000001c03044341100460000700cdb0440a010b870000700c7b0441e0fc0470006e01c03044141ac0470003a09c0700c110500170000700c7a0440a050047
  | 7, 4, 9 => 0x700c11124010102570000700c110281476c0470000303411004462b4047000d201c030440a0500470003501c03054140040470012501c030440a050047000070440a050d90b00470000703011050010105770000700c7b078140dc04700003028141ac37118047000d801c11028140b00470000700cdb0440a7680470000700dd9028140040470000735811028010b00470000700c110505e0102570000700c113d80a0d0047
  | 7, 4, 10 => 0x700c6a028141780470000700c110281477c0470003a01c031ec11050447000070343c0440a010b870000700c11028143e80470000700c11028147780470004b774030440a0500470000700ddc0440a0500470000700c110043f1940470000700c110e00a0d00470000700c11050e81100470000700c7b044141940470000001c11028340b00460003520003044140045870000700c360440a0d00470003512c0700c110fc047
  | 7, 4, 11 => 0x3512c0700c140dc0470004b01c030448b0500470000700c0d0bc0a00404700007044010fc2c010577000071ec110502c010577000030440a051e111804700003028140dc463d00470000700c660441e0500470016a0e80700c110500170003501c03090110500470002001c030347b0280470000700c1102814780047000070440a0500166c0470003a01c0c0440a0500170003501c0d044010b00470003a01c03044010fc447
  | 7, 4, 12 => 0xd201c03044260500470003d01c030440a0500470000700c1102813230047000070440a050e80b0047001b001c030441404c0470003a01c03050011103770015701c030441e050047000071641133c140040470007019811028141780470000700c11050041d45770004b01c03070110500470002000c64028141ac0470000700c14004371940470000700de20440a0040470000700c11050ec0105770002000c0d0cc0a004047
  | 7, 4, 13 => 0x700c110281479404700035044140042c118047000d80e80700c110283f70003a01c03034111680170000700c330440a1500470000700c11028147900470000700c11028340105870003a01c030440a050ec70018901c3c0440a0040470000700c11028343b00470000716411028141ac0470000700de30440a0500470003a01c11028010fc2c700007050010dc2c010577000030440a124011180470003a01c7b0440a0502c7
  | 7, 4, 14 => 0x703411028011a004700007044140042c010bc70003a01c0a050010dc2c70003a01c03044b40500170000715411028140040470008000c1102814160b87000030bc0a050011180470004b01c031700a0500470000700c11028f879c0470000700c11028140043270003a01c030440a0500170000700c11798140040470003501c9a04414004617000660440a05001010997000070343c0440a0040470003a01c030440a050757
  | 7, 4, 15 => 0x2001c030440a18c0470000700c400281404c2970000700d8e050010dc0470003a01c03044fd050017000000e80700c110781460000746411028140040470000700c11028146a40470006e01c03044010fc0470003a01c03034110286b7000d80e80700c0a050377000070440a4545e0b00470000700c0d028017a004700007034110282c010b870006e01c031ec11050047000031ec110283f1180470008001c030440a050a77
  | 7, 5, 0 => 0x31ec0a050371180470003c0440a050011180470000700c0d04011004047000075a0030440a050047001ed01c9a0440a0500170000700c0a051260dc04707c0700c110500101057800007030110281404c0470000700c11028d7005ec70000700c0a050017ac047000072c811050130b004700003044147a801118047000070440a3dc010b00470000700c1102814010b37000076b011028140040470000700c11028147a4047
  | 7, 5, 1 => 0x7044140042c01025700011028140b046010b870006e01c0304518004047000070440a0502c010fe70008000c11028140045870007419811028140040470000700c82044141ac0470000717438050010105770000700c6a05001110047000071645c02814004047000d20800700c0d0280470000700c560e00a0500470003501c03294110500470006e01c03050010dc04700003028010fc37118047000030440a0f801118047
  | 7, 5, 2 => 0x4b01c03028140dc0470003a01c5d0e00a0500170000700c0d0440a364047000701981105001110047000d801c03034110280470003501c030453f0040470000700c400441e05004700007164110285b0040470003500c16044140040470000703411028010b0047000072681102814184b870003a01c031ec11078147001ee01c030440a0500470003a01c030440a0050a70000700c0d004040a45770003a00c11028141ac467
  | 7, 5, 3 => 0x700c117c4140040470003512c0700c110d00470000700c110281414c0470004b01c11050440b0047000070281404c370b00470003a00c1102814118f4700007174030440a0d00470002001c03034010105770003501c03330140040470000700c11028017c00470003501c7f04414004047000071a80a050010b00470000700c110285e7bc0470003a01c030340a0042970000700c0d028540102970002000c64028010fc047
  | 7, 5, 4 => 0x1c0305c110280460000726811028140046170000335811028011180470000700c113e001010577001f3198110281400404700011028140042c1180470002b01c11028140b00470000700c0d1ec1101057700007044140042c2b40470000700c11028147c80470000716411028010fc0470003a01c0304414004657000071647b0440a050047000070b803044141780470003a0d44b01c03044147001b001c3104414004047
  | 7, 5, 5 => 0xd80e80700c110505770000700c1122c141ac047000071640a050010dc0470003501c0302011050047000075c4030441e05004700007268112d0140046170000700c0a050e60dc0470003a01c11050010b05770000700c11050010946170000700c110283e7d0047000030440a050d91180470000700d9f028140040470000703811028140b0047000d800c11028141180470003a0800700c0d0280170002001c030340a150047
  | 7, 5, 6 => 0x700c117d401010bc70000700c1105001010917000031900a050017a00470004b01c03028374280470003500c0d044011180470015301c030440a0500470000700c11028340102970003a01c030440a3e00170000700c1c044141ac0470000700c0d004370105770000000c1102834118046000030581102814010b870003a01c030347b0440a70000700c11078140106170003501c030506b0dc0470006e0e80700c11050b87
  | 7, 5, 7 => 0x700c11028017f00470000700dfb0440a05004700007174380281404c0470000700c0d04401010bc70003a01c030340a0043770000700c0d028540dc047000071fc1102814010b87000700440a050017e80470003501c03044017e40470000700df80440a0500470000700c5c33c140040470000726811028140041d700003044010fc46010577000070440a050017dc6170000700c11028147d8047000031ec1105046010577
  | 7, 5, 8 => 0x6e0e80700c11050017000d2080031900a0500470003a00c11028010fc46700003050010dc460105770000700d050440a1500470003a00c7b0440a0504670003a01c030440a05126700007044140042c7f40470000700c0d028130102970000700c5c028141ac047000030440a050e81180470000700c82044010fc0470002001c030440a0d00470004b01c0336c11028047000072c89a0441404c0470003a01c030440a10c047
  | 7, 5, 9 => 0x2001c030340a04c0470000700c14370010dc047000030441400446010bc70003a00c0a050010dc4670000700c6a028f7004047000030440a05200118047001b001c0304449004047000f501d3c0440a0500470000700c940281400404700003058112d0140040470000700c1105013194047000070440a050017fc0470000700c110285e2300470000700c0a050017f8047000030581102814004047000072c8030341104c047
  | 7, 5, 10 => 0x700c5a050010dc0470002000c64050010105770003501c031ec110fc0470003501c03050760dc0470003a12c0700c1102814700007590030440a0500470000704438028f70040470004b01c0d0f0110280470000700c11028140120270000700c11028340dc0470003501c030bc140040470000700c0d04401010257000030341102846010b87000030440a05046804047000071fc11028140040470000700c0d0440a010fe7
  | 7, 5, 11 => 0x7164110500101057700007820030340a0040470020701c03044140040470000700e06044140040470000700c1102a050040470003a01c110281404c2c70000700e04028140040470000700c40028141782970000700ccf050010dc0470000700c11028141b0047001970e80700c0d028017000b20581102814004047000b200c1105013118047000072ca03044140040470000700c11028f804c047000030440a3dc01118047
  | 7, 5, 12 => 0x3501c030443e0040470000700c1122c010fc0470003a080031900a0500170003501c031ec140dc0470003501c3c044140040470000001c03040110040460000700c1105044010a770000700e0a0440a0500470000700c7b0448b0500470003501c03824110500470000700c0d028130dc04701c6604438050010105780000700d0604414110047000070301102814178047000070b811050010b00470000700c080440a050047
  | 7, 5, 13 => 0x303411028011180470002b01c0303411028047000070f011028012300470000700c0d044012b40470003501c03044143940470000700c5c0285b0040470000304414004460102570020c01c030440a0500470000700c1c044010fc0470020b01c030440a050047000030440a05046010fe7000073ac030440a0fc0470000700cb60441e0500470003501c030043f0dc0470004b01c03034111100470000700c5602814010297
  | 7, 5, 14 => 0x700c8b050010dc0470000700c11078140b0047000038380a050013740470000700e0d0440a0500470003a0d40700c110506b70000700c0d038110280470003501c110502c010b87000070440a050e10b00470003a01c590440a0500170000700c11028143c4a770004b01c030540a0500470006e01c030441404c0470000716411028143ec0470000700c11028d4178047000701980d0440a0040470003a01c030440a050e67
  | 7, 5, 15 => 0x700c330440a178047000070440a0502c010a770000700c11050010121170000741811028140b00470000700c0a050373d00470015700c11028d40040470002001c031580a0500470000700c2f02814010b870004b01c030440a8400470000700c11028140120f70000700c11050010005770000782038028140040470004b200030440a050587000073ac03028140dc0470000700c11028017e40470003a01c0303411004577
  | 7, 6, 0 => 0x700c11028146fc047000660440a0500184c0470003a01c03034110285470800700c11050010102580000700c11004442300470004b00c11050441180470000700c116f4140040470000700c11028148480470000700c11534140040470000700c11078141180470004b01c032840a0500470000700c5c028010fc047000030281404c371180470000710411050010102570004b01c0d0440a0b0047000031a80a05001118047
  | 7, 6, 1 => 0x3a00c110500111857700007598bf0440a050047000072c8030440a0d00470000700c110283e010b87000070440a564010b00470000008c0700c110500460000303811028141180470017201c0304414004047000070440a050018661870002b00c11028141180470000702814178370b00470015700c330440a00404700217858030440a0500170000700d30034110040470000700c1102814854047000030440a85001118047
  | 7, 6, 2 => 0x700c11028148680470003501c11050010b0047
  | 8, 0, 0 => 0x2000c11028140044601200001c030440a05001010a780000700d060440a050010120000000700c7b0440a0fc0470000700c11028140061c01200001c9a00c1102814010b880003501c03044140046501200001c030440a54414004048000070440a0521b0042c0120000000700c2f028140040470004b01c030440a0500418600001c030440a050017080480000700d3d034110280101200012c075c4030440a0500480000700c660440a0506b0120000d40700c110e014004048
  | 8, 0, 1 => 0x700c11028146600101200001c9a00c1102814004048000000e80700c11028141adc00000070440a0502c010b87000030440a050010dc4601200001c030440a050018740480000700c116800a050010120006240700c0d0440a0040480003501c0304414004041620000000700c0a0043f0dc0470003a01c030440a050130120000000700c110283e0040470000001c031ec0a05037011c00000070f01102814004047000073ac03198110281401200012c0700c0d0440a004048
  | 8, 0, 2 => 0x1c033581102801011c0001c0310011028141ac0480000700c661ec110281401200001c030440a05004160b880000001c11028140042c011c0001daf00c1102814004048000072c89a0440a0500101200087c0700c11028140040480000700c1102814005f701200000c0d0440a050011180480008001c03044140040415e00001c0387811028140040480000726803044b40500101200001c11028140042c52c0480000700c110e00a050042e200012c030440a05001118048
  | 8, 0, 3 => 0xd40700c0d04401011c0001c031980a050010dc0480000700c1102814004041ca0000000001c030440a0d00460000700c11028140046501200055c0700c7b0440a0500480003512c0700c11028140120000e88001c030440a0500180007000c660440a0500101200001c030440a050018800480000001c030440a050d9011c001c00700c11028141780480008001c030440a050fb01200001cb200c0d0440a004048000003600700c1102814011c0001c0319811028010fc048
  | 8, 0, 4 => 0x1c030440a050e8011c0001d6600c7b0440a0500480000700c1102814004041d600012c0700c1102814118048000b200c11028140044601200001c030440a050010105880000704621028140042c01200001c030440a050013b00480000700c1102814006190120000000700c110043f0105770015701c03028140043701200001c7b0440a050010b00480000001c031ec110500415dc000d40717403044140040480000700c11028140040426600012c0700c11028140b0048
  | 8, 0, 5 => 0x7401c030440a050010120000000700c1105001010bc70006e01c030440a050010120000003a01c03028140043770000700c110283e0500101200001c030440a052230040480003501c0304414004040a600001d6600c0a050010dc048000000d4030441400446011c0001c031000a050010102980000700c1102814006220120000003a01c030440a0043f70000001c03050010dc0415dc000003a01c031ec110281470003501c03044d70500101200001c030440a0506b010618
  | 8, 0, 6 => 0x1c030440a050043f9c000e80700c11028141780480004b01c03044640281401200001c03028143c4010dc0480003a01e1600c110281400600012c0700c1102814010a780000700c400440a0043f01200001c031ec400440a0500480007001c0304414004440120000803501c03044140040480000001cb200c1105013011c0001c5d00c1102814010b880002001c031000a0500101200001c031ec11028143c40480000001c0303411028042e1c002000700c110281404c048
  | 8, 0, 7 => 0x700c11028140062601200055c0700c110500101057800007894030440a050010120000d40700c11050010dc04800007174030440a050010120007cc0700c11028140040480007001c11028140042c01200001c030440a050040a4b8800007890030440a050010120000000700c0d0440a004047000075e011028140042c0120000000700c11050010102570000000c1102814118042e1c0001c031000a050010dc0480000700c11029b90500101200001c031981105001010578
  | 8, 0, 8 => 0x2001c030440a050042e20000004b01c03044141100470003a55c0700c110281400600001c030440a0043f0106180000001c030281404c37011c005b03501c03044140040480000700c7b0440a0500418600085c0700c11028140040480000001c031a80a05001011c0001d7100c7b0440a0500480004b01c9a00c11028140120000e80700c660440a0500180000700cd60440a0500101200001d2800c11028140040480003512c0700c11050010120006483a01c030440a050018
  | 8, 0, 9 => 0x3a01c0364411028140060000003a01c03044140045770000700c0d0440a0048c01200089c4b01c030440a0500480000700c0a050010dc041860000000700c0e0440a0500470000700c11028141ac2c01200001c032fc1102814004048000075c403028140043701200012c0700c113d80a050048000001c0660440a05001011c00000030440a050011180470003501c0303411050010120000002b01c030440a0500470000700c0d1ec1102801012000080070301102814004048
  | 8, 0, 10 => 0x700c820440a0500101200001c038a87b0440a0500480003a01c03044140044401200001c030440a050013c0048000031ec11028140044601200001c030440a050018a40480002001c030440a0500101200001c030440a05037010b880004b01c0304438028140120000e807598030440a0500180000700c11028141ac460120000004b01c11028140b00470004b01c030d8110281401200001c118a00a050010b0048000d80e80700c110281400600001c9a00c1102814398048
  | 8, 0, 11 => 0x7001c9a0440a0500101200001c0303011028140040480003a01c03100110281400600001c030440a050010118f80003a01c11028140042c01200056c3501c03044140040480004b01c030440a0500416200012c0700c11028143b00480003a01c030440a050f100600001e2c00c11028140040480003501cb200c110500101200001c0310011050010105780000700c1102814004048ae00001c030440a050463d00480000700c660440a0501301200000c110281400446518048
  | 8, 0, 12 => 0xe80700c110281404dc0001d7100c11050010105780000700d030440a0500101200001c0304464028141ac0480008001c030440a0505e0120006240700c11028140040480000700c0d0cc11028010120001c00700c0d0440a0040480000700c1102a2e050010120000d40700c11028010fc0480000700c118b40a0500101200001c030440a050015ec0480003501c031ec110281401200001c031ecb60440a0500480016c01c030440a050010120003603a01c030440a050048
  | 8, 0, 13 => 0x700c0a050010dc2c01200065c0700c11028140040480003a01c030440a0500118600001c9a00c11028141ac0480000700c11028010fc4601200001c031ec11028141180480000700c1102814006130120000e8075c4030440a0500180000700c1c0440a05001012000000070b803044140040470003501c03028140043701200001c030448b028140040480000700c11028010fc2c01200001c030440a050010122f80000700c7b0440a0502c01200001c030441400404184578
  | 8, 0, 14 => 0x4b01c030440a35c140120000003501c03044140040470015b01c030440a0500101200001c0304438028141ac0480000001c11028141ac2c011c000000700c0a0505e0dc0470023001c030440a0500101200012c07174030440a0500480000012c0700c0d0440a011c0001c03100110281404c0480000001c030440a0500429dc0001c03034118a00a0040480000001c034181102814011c0001c030281400437118048000000d40700c11050042e1c001c0030440a05001118048
  | 8, 0, 15 => 0x700c1102814004040020000e80700c0d0440a0040480000700c110281404c0418600001c0304632028140040480000700c111900a0043f01200012c0700c11028140102980000009c0700c1105001011c0001c030440a0521b00404800007174030e00a050010120000000700c11028012300470000012c030440a05046011c002000700c1105001110048000030462802814004460120000800700c6402814004048000070440a454140042c01200001c030463102814004048
  | 8, 1, 0 => 0x1c03044010fc44011c000000700c7b04414110047000072c8030d811050010120000e83501c030440a0500180000719811028140040418600001c030448b050010105880000700c660440a0505e0120000000700c40028140042970000700c11050010b00415e00001c9a00c11028010fc04800007268031ec11028140120000804b01c030440a0500480008001c11028140042c0120000d40700c7b044140040480000700c11028141ac0416200001c038cc1102814004048
  | 8, 1, 1 => 0x4b01c030440a0503701200001c034140d0440a0040480002001c030e00a0500101200001c038d01102814004048000f501c030440a0500101200001c03044f6028010fc0480003a01c030440a050010b200001c031ec113d80a0500480000726803028140043701200001c0304414004460105780003a00c11028140044601200001c030440a050017bc0480000700c11028140054b01200001c030281400437874048000073ac030440a05001012000000070301102814004047
  | 8, 1, 2 => 0xe80700c1102814179c0047c3501c03044140040480000001c030440a050041d5c000000700c0d0445a0040470000700cf602814004370120000000700c11028143b00470000700c110e00a0043f012000000070440a0043f0b00470000700c360440a0043f01200001c030440a650140040480000001c7b0440a0502c011c0001c030d87b0440a0500480003a01c030440a0500111a0008d40700c11028140040480010b01c030440a050010120000000700c14004440dc047
  | 8, 1, 3 => 0x700c7b0440a050041d600001c11028140042c5dc0480000700c11028010fc041620001c03501c03044140040480000700c7b0440a0500416200001ddd00c11028140040480000700c11028140063601200001c5d00c11028141ac048000000000700c11078140118000000700c0d0440a1ac0470000700c1102814005c301200000c110281400446011c180004b01c0303411028140120000000702814004370b00470000700c36028140043701200001c03044d7050dc004048
  | 8, 1, 4 => 0x700c110281404c460120000e80700c111900a0500180000001c031ec1107814011c00000030440a0506b1180470015701c03044140044401200007c0700c11028140040480000700c0a050010dc0416200001c0310011028141780480000700c11028140048c01200001c030440a050015180480000700cdf0440a0500101200001c030440a050130b00480000700c118840a0500101200001c0319811050011100480000700c11190140040415e00001e3700c1102814004048
  | 8, 1, 5 => 0x7001c030440a050042e20000003512c0700c110500470002001c030440a0506b0120000e807268030440a0500180015701c11028140042c0120000d40700c118a0140040480000000c1102814118f4011c000000700c0d028010102970000700c590440a0500101200001c660440a050010b00480000001c5d0e00a05001011c002000700c0d0440a0040480004b01cb200c110281401200001c036a811028140040480000726803044140040415e00001c030440a0506b010298
  | 8, 1, 6 => 0x759811028140042c0120003480700c11028140040480000001c030347b0440a011c0001c030440a050d40040480000700c1102814005fa0120000e80700c113d80a0500180000700c110e0140040415e00000007044140042c0105770008000c11028140044601200055c0700c11028d7004048000000800700c0d02801011c0001c030440a0505e0106180000700c1102814004048e20000003a01c03044140044470000700d880440a050010120000000700c1105001194047
  | 8, 1, 7 => 0x3603a01c030440a051c0001c0303411168140040480000700c111900a0501301200001c030cc11028140040480007001c030440a050010120000e80700c110e00a0500180000700c1102814004fa01200001c035e01102814004048000000e8070440a050010b1c000e80700c360440a050018000074a0031ec110281401200087c3a01c030440a0500180000700c11028141ac3701200001c5d00c11028010fc0480000001c030440a3e001011c0001c5d00c7b0440a050048
  | 8, 1, 8 => 0x7268030440a050130120003d44b01c030440a0500480000700c7b2fc110281401200001c11028143c4010b0048000001b80700c1105001011c00000030440a0043f118047000078e8030440a05001012000000031ec11028141180470000383811028140044601200001c0304414004041605780000700c7b0440a35c1401200001c030463902814004048000071740302814004370120000e83501c03044140040480000700c4004414004440120000000700c0d028010dc047
  | 8, 1, 9 => 0x700c6603411028010120000e80700c117480a0500180003a01c030440a050042e20004d00700c11028140040480000700c11050011100418600001c030bc1102814004048000078ec030440a050010120000004b01c030440a0500470002001c030440a0043f01200001d7100c11050011100480002001c031ec11028140120000000302814004371180470000710011028140042c0120000e80700c11028140045880000700c0a35c140043701200001c030440a0043f010298
  | 8, 1, 10 => 0x700c11028010fc3701200001c11028140042c0106180000700c11028141782c01200001dc900c11028140040480000700d3c0440a0500101200001d710440a050010b00480003501c030440a1240101200001c030340a050010102980015701c0303411028010120000002000c64028140040470000700e030440a050010120000800700c0a050010dc0480006e0e80700c110281400600001c034f47b0440a0500480000700c110e00a05013012000000070440a050130b0047
  | 8, 1, 11 => 0x4b01c03028140043701200001e3d00c11028140040480009a00c160440a0500101200001c030440a050130105880003a01c030440a050010120000800700c0d028140040480000700c1102814005e801200001c5d00c11050010105780000319811028140044601200001c030440a0505e1180480000700c11028140063c0120000000700c0d0440101057700007198110e00a050010120000003501c03044141ac0470000001c590440a05001011c0012c0700c7b0440a050048
  | 8, 1, 12 => 0x4b01c03044520281401200085c3a01c030440a0500180000700c11050010102915e0008f80700c11028140040480000700c0d0281400437012000000030441400446010577000d20800700c110281401200001c03044d7050010105780003a01c5d00c110281400600001c030440a3e014004048000000e80700c0d0440a005c000000700c0d0440a1500470000700c0d1ec110281401200055c030440a050011180480000700c0a050010dc0463e00001d6600c0d0440a004048
  | 8, 1, 13 => 0xd212c0700c110281401200001c11028140042c0121880002001c03044140040415e0000e80700c11028140042980000700c0d10011028010120000003a00c11028140044670000700d050440a0500101200047c4b01c030440a0500480000700c110281400404706000200030440a050010105880003501c0304488050010120000000700c82044140040470016600c11028140044601200001c0303411028f10040480003a01c030440a35c140060000d48001c0304414004048
  | 8, 1, 14 => 0x72c80302814004370120000003501c031ec110500470000001c030341102813011c0001c0304414004441180480003a0800700c11028140060000d4070440a050010b0048000030440a050f1004460120001c04b01c030440a0500480000700c1102814004048fe0002000700c11028140045880000700c11050011102c01200001cb200c11028010fc0480000001c03028140dce1011c0001c030446402814178048000072c8031ec11028140120000003501c03044141d8047
  | 8, 1, 15 => 0x1ceb00c1102814011c000003501c03050010dc047000070b80319811050010120000000700c1122c140040470000700c0d0440a0040418600001c7f0440a050010105880000700c11029150500101200001d7100c0d0440a00404800007900030440a050010120002000700c1102814010b880000700c11050010dc0415e00001c9a0440a0500101061800007268030440a0505e01200000c400440a0500111804800007174030440a050130120000003501c03044010fc047
  | 8, 2, 0 => 0x17100c11028140044601200001c030440a050010124280008001c030440a0500101200001c0304438028141780480013412c0700c1102814012000000070440a0505e0b00470014c01c11028140042c01200001c030440a050130102980000700c0d044140040415e00012c0700c118a00a0500480000000c110281404c46011c0000c119040a050011180480003a12c0700c11028140060000e80700c1102814004378000070440a050010b0460120000000700c1c04414004047
  | 8, 2, 1 => 0x700c11028141780416200001c0305811028140040480003501c0319811050010120000000700c0a05037010b870000700c0d0f0110280101200012c0700d3c0440a0500480000700c1190c0a0500101200001c0304464050011100480002001c030440a050130120000000700c11028d71780470006e0e80700c11050010120000000700c560440a0500470003a01c03034110281400600001c030440a050014a8048000030440a05001118041860000000700c5c02814004047
  | 8, 2, 2 => 0x700c2f02814004041620000e8072c8030440a0500180003501c03044140040409600001c030440a050019100480000001c0337c1102814011c0001c030440a050130dc0480014700c11028140044601200001c111900a050010b00480000001c031ec1102814011c0001e0800c11028140040480003555c0700c110500101200001c9a00c11050011100480003a12c0700c110281401200001c0383811028140040480000319811028140040416200065c3a01c030440a050018
  | 8, 2, 3 => 0x700c110283e0040416200001c113d80a050010b004800007858030440a0500101200001c0302814004378d80480000700c660440a050042e200001c030443805001110048000000e83501c0304414005c0001c0303411028010b00480000001c11050011102c011c000d40759803044140040480007001c030440a0506b01200001c9a0440a050010b0048000003b80700c1102814011c0001e4500c11028140040480003501c0303411028010120000000700c0a050010dc047
  | 8, 2, 4 => 0x3480700c1102814011c0001c9a00c11028140046180000700c11050011100416200001c5d00c11028141780480019201c030440a0500101200000c11028140042c1180480000001c03028010dd0a011c000000700c0d0440a1780470000704438028140042c0120000d40700c11050f1004048000070d811028140042c0120000d40700c3104414004048000072c8030540a050010120000d4030440a050011180480000700c7b028140043701200001c030341102801118048
  | 8, 2, 5 => 0xc110281417846011c000003501c030441404c047000070440a050010b0041620000008601c030440a05004700007920030440a0500101200001c1102814006190b00480000001c0336c1102801011c000003a01c030440a050b870000700d881ec110281401200091c3501c03044140040480024601c030440a050010120000000700c11028143e80470000700c1105001118ad01200000c1102814004463740480000700c660440a050010120000d40700c4004414004048
  | 8, 2, 6 => 0x3501c0304414004041860001c00700c11028010fc0480003501d7100c11050010120001c00700c7b0440a0500480000700c7b0440a050fa01200001c030440a050d9004048000d801c030440a0500101200001c03924110281400404800007268030440a3dc0101200001c036441102814004048000072c8660440a0500101200001c030440a050d90105880000700c1102814178040a60003480700c7b0440a0500480000700c11028140040409600700c110e00a05001010589
  | 8, 2, 7 => 0x1ed01c030440a0500101200001c038780d0440a0040480000001c030341100444011c0000c111900a050011180480000700c310440a0500101200001c7f00c1102814004048000072680303411028010120001c00700c0a050010dc048000030440a54414004460120000800700c1102814178048000030440a050017084601200001c031001102814010b880003a01c030440a0506b0120000003a01c030440a0500170004b2000700c1102814012000000070343c0440a004047
  | 8, 2, 8 => 0x24701c030440a0500101200001c030440a05004184b8800000200030440a05001161c0001c9a04438028140040480000012c0700c110283f011c0001c031ec118a00a0500480000700c400440a0500101200001cb200c110293f0040480000700c1102814178370120002000716411028140040480000001c030540a05001011c0001c03034113d80a00404800007268031a80a050010120000e80700c7b0440a0500180000700c11028143a00101200001c5d00c1105001110048
  | 8, 2, 9 => 0x700c11028140053501200001c11028d7050010b00480000700c0d0440a004041ca00000c113d80a050011180480000700c119040a0500101200001c0304414004440102980000012c0700c0a05037011c0001c038a00a050010dc0480000000c110500111046011c0001c03100113f4140040480000717411028140042c0120000000703411028010b0047000076bc03034110280101200001c030d80d0440a0040480000700c1135c1400444012000268030440a05001118048
  | 8, 2, 10 => 0x700c1102814004047b20000e80700c0a050010dc0480003501c03044140042c0120001c00700c1105001010578001b00d40700c11050010120000e80700c11028010fc048000070440a050010b0040a600001c0303411028010105880003a01c031ec1102814012000000072681102814004617000030443802814004460120000800700c11050011100480000700cdb0440a0500101200000011028140042c118047000030d811028140044601200001c030440a05001010618
  | 8, 2, 11 => 0x15712c0700c110281401200700c1102814004041602990008001c030440a0506b01200001c03045d7028140040480000001c032941102814011c0001d4700c1102814004048000030440a050011180416200001c0d0f01102814004048000070b8030440a0500101200001c0304414004440dc0480004b01c0319811028140120000d40700c11050011180480000700c1102814004040760000e87001c030440a0500180008001c03044cf05001012000080070440a050010b0048
  | 8, 2, 12 => 0x12c0700c1102834011c000e80700c118a00a0500180004b01d6600c1102814012000000071fc11028140040470000700c11028140040486200001c030440a0502c010b88000030440a052230044601200012c070440a050010b00480000012c0700c110500415dc000003501c03044490040470000700c0d044140044401200001c1102814004370b00480000000c160440a05001011c000006e0e80700c110500170000700c3c0440a050010120000003501c0304414178047
  | 8, 2, 13 => 0x3a01c03044140040415e00012c0700c11028143c40480000700c11028140042c0120002000700c110285b0040480000700c0d0440a35c010120000000700c0a0506b0dc047001b001c030440a050010120000d40700c11190140040480007001c030440a050130120002000700c5c028140040480000700c400440a0512601200001c032d811028140040480000703411028140042c01200001c5d00c0d0440a0040480000700c1102814118042e20000003a12c0700c11028147
  | 8, 2, 14 => 0xc1105001118ad011c0092c0700c11028140040480002001c0303411028010120000d40700c113d814004048000030440a35c140044601200001cb20440a050010b00480014c01c030440a050010120002000700c11028010fc0480008001c031ec11028140120001c00719811028140040480003501c9a00c110500101200012c0700c400440a0500480000700c110281400446012000174030440a050011180480000000c0d0440a00446011c0001e4a00c1102814004048
  | 8, 2, 15 => 0xd407044140042c011c000d40700c3604414004048000030440a05001118040a60002000700c0a050010dc0480000700c11028149300101200001c030446402814010b88
  | 9, 0, 0 => 0x12c0700c110281400404801c030440a050010dc0480800700c110281400404801c030440a05001010298000030440a0500111804701c030440a35c1400404801c5d00c11028140040480000700c0d0440a00404701c030440a0500101058801c030443802814004048000070440a050010b004701c030d8110281400404801c03044f6028140040480000700c110500111004701c9a00c110281400404801c030446402814004048
  | 9, 0, 1 => 0x1c0319811028140040480000700c0a050010dc0470000700c11028010fc0470000700c7b0440a0500472000700c11028140040480000700c11028141ac0470e80700c11028140040480004b01c030440a05004701c0304628028140040481c00700c110281400404801c031ec11028140040480000700c11028140040470000700c1102814010b870003501c030441400404701cb200c110281400404801c030341102814004048
  | 9, 0, 2 => 0x700c110281417804701c030440a0500111804801c030440a050010b00480d40700c110281400404801c030440a0500101061801d7100c11028140040480000700c110281404c04701c03100110281400404801c030440a050f10040480003a01c030440a05001701d6600c11028140040480000700c110500101057755c0700c1102814004048
  | 10, 0, 0 => 0x700c1102814004047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  | 0, 0 => 0x3fffffffffc000000e0f87e07070003ffc3cf3ffffff1c000000e03803fc03203ffff1fffffffffffc0000000000000000ffff8000003ffc0000003ffffe0e0000007000003ffffcf00000001ce671c0e6b8e333332cb33335500007ff80000000000000000000
  | 0, 1 => 0xe0f80007000003fc03c03ffffff1c007ff8e03803ffff203ffff1fe0f87fff070003ffffcf3ffffff00000000003ffc0000003fffc0000e07ff8060003ffff0c3ffff5fff000007f83f03fc03f03fc039fe0007fff000003ffffcf3ffff9f1c000000e038e3ffff2cbfc031f
  | 0, 2 => 0xe07ff8060003ffffcf3ffff5f00000000003ffc000000000000000000000000003fc00003fffc1ee0f87e07070003c3c3cf3c3c3f91c000000e03803300320330031500000000000003ffffcf3fc031f00007ff8000003fffc003fffc1ee0000007000003ffffcf3fc039f
  | 0, 3 => 0x7ff8003fffffffffc0000001c000000e03803fc03203fc031fffff8007f800000000000000000ff000007f83f03fc03f03ffff9f00007ff8000003ffff0c3ffff1f00e000000000000000003ffff4000000000000003fc03c03fc031f1c007ff8e000000000000000000
  | 0, 4 => 0xff000007f83fffffffffc0000001c000000e03f03fc03f03fc031fff000007f8000000000000000001c007ff8e038e3ffff2cbffff1f1c000000e03fffffffffffc031f00007ff8000003ffffcf3ffff1f1ce67ff8e68000000000000000000007ff8003fffffffffffffc1e
  | 0, 5 => 0x7ff8000003fffc003fffc1eff000007f83ffffc03f03fc039f00e0700006000303030c303035100007fffffc003ffffffc00001f1c000000e03ffffffffff3003151ce671c0e68003fffc00333301400007ff80000000000000000000e0000007000003fc03c03fc039f
  | 0, 6 => 0xffff8007fffffc0003ffc0003e1ff007ffff83f03fffff03ffff9fff000007f83fffffffffffc039f00e07000060003c3c3cf303035100000000000003ffffcf0000000e0f87fff0700000000000000000ff000000003ffc0000003fc0380ffff8007f800000000000000000
  | 0, 7 => 0x1f0781f8f8fffc3c3c30c3c3c06e0f87e07070003c3c3cf3c3c3f91c007ff8e03ffffffffffffff1fe0f800000000000000003ffffe01c000000e03803fc03203fc031f00000000003ffffffffffffffff00e07000060003c3c3cf3c3c3f9000000000000000000003fffc00
  | 0, 8 => 0xe071c0063ffffffffff333355ffffffffffc0000000003ffffff1c000000e000000000003fc031f00fffff807c0fc03fc0fc03fc6000e07000060003c3c3cf3c3c3f91c000000e00003fffc003fc001effff8007f83ffc0000003ffffe0ffffffffffc003fffc003fffc1e
  | 0, 9 => 0xffff8007ffc003fffc0000003e100e071c0060003c3c3cf3030351ff000007f80003fffc003fc001eff000007003f03fc03c03fc039f1ce671c0e6bffffffffff3333551c000000e038e3ffff2cbffff5fe0000007000003c3c3cf3c003991c000000e038033003203300315
  | 0, 10 => 0xff000007f80000000000000000000e07ff8060003ffff0c3ffff5fffff80000000000000003ffffe000e071c006000333330c33333551c007ff8e038033003203300315000071c0000003fffc00333301400e07000060003ffffcf303035100e071c0060003ffffcf3333355
  | 0, 11 => 0xff000007f80003c3c3cf3c0039900e0700006000303030c3030351fffffff8003ffffffc003fffffe00007ff8000003fffc000000000e0f87e07070003c3c3cf0000000e0000007000003fc03c03fc039fffff8000003ffc0000000000000000000000000000000000000000
  | 0, 12 => 0xe0000007000003ffffcf3ffffff00000000003ffc000000000000000fffff807c000000000003fc6000000000000003fffc00000000000e07e00060003c3c3cf3c3c359e00000070000000000000000000ffff8000000000000000000000000000000000003fffc003fffc1e
  | 0, 13 => 0x3ffffcf3300315ff000007f83ffffffffffffffff1c000000e038e3fc03203fc031fe3ff80071fc7fc0000dfc0000e0e3198e3f19471cccccd34ccccaa00007ff80000000000003fffc0000000000000003ffff0c3fc031f1f07ffffffffffffffffc00001f
  | 0, 14 => 0xe0700006000303030c30303511c000000e038e333332cb3003151ce67ff8e68000000000000000000000000003fffffffffffffc0000000000000003ffffcf0000000e0f87fff0700000000000000000ffff8000000003ffffffc00001fffff8000003ffffffffffffffe0
  | 0, 15 => 0xffff8000003ffc0000003ffffe0e3198007197ffffffffffffffff1ffffff8fffffc000030c03fc601ce60000003ffc0000003ffff401ce67ff8e6b8e3ffff2cbffff5f1ce67ff8e68003fffc003fffc1eff000007f80003fffc0000000001c000000e03803fc03203fc031f
  | 1, 0 => 0xe071c0060003ffffcf3ffffff00e07000063ffffffffff030351ff000007f83ffc0000003fffc00ffff8000003ffc0000003fc038000e071c0060003ffffcf0000000ff000007f83f03fffff03fc039fe0000007003fffffffffffc039fffffffffffffffffffffc000000
  | 1, 1 => 0xe3ffffff1fc000000000003fce0ffffffffffffffffffffc0000001c000000e03ffffffffffffffff1f078000f8fffc000030c000000ff000007f83f03fc03f03fc039f1c000000e03803fc0320330031ffcfe00000038e00000003ffffe000000000000003fffc003fc001e
  | 1, 2 => 0xe0000007003f03fc03f03fc039fff1f8007f9fffc000030c0000a01c000000e03ffffc03203fc031f00007ff8000003ffffcf3fffc1e1c000000e038e333332cb30031500e071c006000333330c3333355ff000007f80000000000000000000e07e00060003c3c3cf3c3c3f9
  | 1, 3 => 0x1c000000e03803fc03203fc031f1c000000e03fffffffffc000000e3ffffff1fc71c0000d3403fce01c007ff8e000000000000000000ffff8000000003fffffffffffe0fffffffffffffc0000003ffffe0ffff800000000000000000000001c000000e038033003203fc031f
  | 1, 4 => 0x1ce671c0e6800000000000000000000000000000333330c33003151ce67ff8e68003fffc003fffc1e00e07000060003c3c3cf3ffff5100007ffffffffc000000000001fe0f87fff070003ffffcf000000000007ff8000003fffc00333301400e07ff80600000000000000000
  | 1, 5 => 0x3fffc0000e07000060003c3c3cf3030351ff000007f800000000003fc039f00e071c00638e333332cb3333551c000000e00000000000000000000e0700006000303030c3c3c351ff1f8e3ff9fffc000030cccccaa1c000000e03803ffff203fc031f
  | 1, 6 => 0x1c000000e038e3ffff2c8000000000000000038e3ffff2c800000000e07ff8060003c3c3cf3030351ff000007f83f000000003fc038000e07ff80600000000000000000ffff8007f83ffffc03f03ffffffff007ffff80000000000000000000007ff8003ffc0003ffc0003e1
  | 1, 7 => 0x1ce600000038e00000003ffff40e0f87e00060003c3c30c3c3c3f9ff000007f80000000000000000000fffff807c000000000000000000e0700006000303030c3c3c3f11ce671c00638e333330c33333551c000000e0000000000000000001ce671c0e680000000000000000
  | 1, 8 => 0x7ffc0000003ffffffc011c000000e03f03fc03f03fc039f00e07000060003c3c3cf3333351000000000000000000003ffffff00000000000003c3c3cf3c003191c000000e0000000000000000001ce67ff8e6bfffffffffc00000000e070000600030303cf3030351
  | 1, 9 => 0xff000007f83f03fc03f00000000fffffffffffffc03ffffc0003e100e07000060003c3c3cf303035100007ff8000003fffc003fc001e00e07ff8060003ffffcf3ffffff00000000003ffc00000000000001c000000e0000000000000000001c000000e000000000000000000
  | 1, 10 => 0xffffffffffc003c3c3cf3c3c3f9e0f87e07070003c3c3cf3fffff9ff000007f83ffc0000003fc038000000000000003c3c3cf0000000e0000007000003c3c3cf3c003991ce67ff8e6bffffffffffffff5fffff8000003ffc000000333334000007ffffffffc0000003ffffe0
  | 1, 11 => 0x1ce671c0e6b8e3ffff2cb33335500fffff807c0fc03fc0fc00006000007ff80000000000003fffc1eff000007f80003c003c03c00399e0f87e07070003ffffcf3c3c3f91c000000e038033003203ffff151ce671c0e6b8e333332cb3333551ce671c0e6bffffffffffffffff
  | 1, 12 => 0xff000007f83fe3fffffcbfc039f1ce671c0e6b8e000000033333401cfffff8e7f8e333332cb33ff751ce671c0e6bfffff33fcb333355e0f87fff070003ffffcf3c3c3ff00000000003fffffffffc00001f1ce60000e6b8e000032c8000341ff000007f83ffffc03f03fc039f
  | 1, 13 => 0xe3198e3f197ffffffffffffffff1ce671c0e6bfffffffffc000000e0f87e07070003c3c3cf3ffffffe3198e3f1940000000000ccccaa1ce671c0e6bfff33332cb3333551ce67ff8e68003c3c30c3c3c3591ce67ff8e6b8e333332cbffff5f1ce67ff8e6b8e333332cb333355
  | 1, 14 => 0xe0f87e070700000000003c3c3e0ffffffffffff03fc03f03fc039ffffff1c0e6bfffffffffffffff51ce671c0e680000000003333355ff078007f8fffffc03f0ffc039f00e07000063fff03030c3030351fffffffffff8e333332cb33335500007ff807c00003fc0fc000000
  | 1, 15 => 0xfffff807c0fc03fc0fc000000e3198e3f1940000000000000000ff000007f80003fc00003fc001e1ce67ff8e6b8e3ffff2cb33335f1ce671c0e6b8e333332c8000000e319800719471c0000d340000a000fffff807fffffffffffffffffe0f87fff070003c3c3cf3c3c3f9
  | 2, 0 => 0x1ce671c0e6b8e3ffff2cb3333551ce671c0e6b8e333332cbffff55ffffffffffc003ffffcf3ffffffff000007f83fffff33fcbfc039ffffffffffffffc000000000000000007ff807c003fffc0fffffc1eff000007f83ffffc03f03ffff9f00e070000600000000000000000
  | 2, 1 => 0xe0f87e07070003c3c3cf3c00399ffffffffffc003ffffffc0003ffe0f87fff0700000000003ffffe0ffff8007fffffc0000003ffffe1fffffffffffffffffffffffffffe0f800070700000003cf00003e1e300000718071cccccd34cc008afff80000003f000000003ffffe0
  | 2, 2 => 0x1ce671c0e680000000000000000e0f87fff070003ffffcf3ffffffe0f87fffffc003fffffffc3c3ffe0000007000003c3c3cf00000001ce671c0e68003fffc00000000000fffff807c0000000000000000ff000007f83ffffc03f03ffffff00000000003ffffffc000000000
  | 2, 3 => 0xffe671c7febffffffffffff33df1c000000e03fff300320330031500007ff8000003ffffffc00001e1ce67ff8e6bffffffffffffffff1ce671c0e6b8e3ffffefb3333551ce671c0e6bffffffffff333355ffff8007fffffc0000003ffffe0e0000007000003c3c3cf3c3c3f9
  | 2, 4 => 0x1c000000e03ffffffffffffffff1ce671c0e68003333000333301400e07000063ffffffffffffffff00fffff807c0fc000000003fc601f078000f83ffc3c003003c3c0600e07000060003ffff0c3030351ff000007f83f03ffc3ff3fc039fe3f9fe3f1f4003c3c3cf3cfcffb
  | 2, 5 => 0x1ce671c0e6bfff3333fff333355ff000000003ffc0000003ffff80ffffffffffc003fffffffffffff1ce67ff8e6b8e3ffff2cbffff5fe0f80007000003c3c3cf3c3c3f900000000003ffc0003ffc0003e11c000000e038033333203300315fffffff8e6bfffffff2cbffffff
  | 2, 6 => 0xe319800719471cccccd34ccccaae3ffffff1fc0000000000cffcea000000000038e333332c8000000fffffffffffffffffffff3333551ce671c0e6800333332c80000151f0781f8f8fffc3c3c30c000006e3198e3f194000cccc000cccc0aff000007f83f03ffffff3fc039f
  | 2, 7 => 0xe0f80007000003c003c03c3c3f91ce671c0e6bf03fc03f03300315fcfe7fffe7b8e3ffffefbffffff1ce60000003ffc000000333334000fffff807ffffffffffc00000000e07ff8063ffffffffffffff5fffff8007f83ffc0003f000003e1e0f87e07070003fffffffc3c3ff
  | 2, 8 => 0xfffffffffffffc0000003ffffffffff80000000000000003ffffe01c000000e038e333332cb333355ff000007f800000000003fffc001ce671c0e6bfff3333fff3333f500fffff807c0fc03fc0fc03fc6000007ff80000000000003fffc1effffffffffc0000000003ffffe0
  | 2, 9 => 0xe07ff806000303030c303035100007fffffc003ffffffc00001fff198007f97f1ffc03f37fc03bf00007fffffffffffffffc00001f00000000000003ffffffc0000001ce60000e6bfffffffffc000341e0f87fff07c003c3ffcffc3c3f91ce671c0e6bfffffff2cb333355
  | 2, 10 => 0xe0f87e07073ffffffffffc3c3f9ff000007f83fe3ff33fcbfc039fe3f9fe3f1f4003c3c3cf3c3c3f9ffff8007fffffc0003ffc0003e11ce671c0e6bffffffffffffffff1ce671c0e6bfe3ff33fcb333355ffffffffffc003c3c3cf3ffffffe3198e3f19471cccccd34ccccaa
  | 2, 11 => 0x1ce67ff8e7f8e333ff2ff333355e319ffff194003fffc003fffcbe00fffff807c00003fc0fc03fc60ffff8000003ffc0000003ffffe0ffffffffffffffffffffffc039fff000007f83fffffc3ff3fc039fe0f87e07070003fffffffc3c3f9e3198e3f19471cccccd340000aa
  | 2, 12 => 0x1ce60000e6bffc0003ffc000341fffff1c0e6bfff33332cbfffff5e319ffff194003fffc003fffc1e1ce671c0e6bfff33332cbfffff5e0f87fc7070003ffffcf3f3f3fd1fe7f1f8fef8e333332cb3f3f57ffff8000003ffc0000003c3c3e000000000003ffc0000003ffffe0
  | 2, 13 => 0xff000007f80003fc00003fc039f00f87ff807000003fc0f003fc6000007fffffc003ffffffc00001fff007ffff83ffffffffffffff9f00fffff807c0000000003ffffffff000007f83ffffffffffffffffff000007f83ffc00000000000001ce671c0e6bfff33332cb333355
  | 2, 14 => 0x7ff8000003fffc00000001e1c000000e038033003203300315ffff8000f8fffc000030fffffe0e0f87e070700000000003c3c3f9ff000007f83f03fffff03ffff9fff000007f83fffffffffffc039ffffffe07073fffc3c3cf3fffff91ce67ff8e6b8e333332cb333355
  | 2, 15 => 0xfffff807c00003fc00003fc001c000000e0380330032033003151ce671c0e6b8e3fffffff33335fff000007f83f03fc03f03fc039f000000000000000000003ffffffffff8000003ffc0000003fffc001cfffff8e7f8e333332cb33335500007fffffc003ffffffffffc1f
  | 3, 0 => 0x1f0781f8f8fffc000030c3c3c061ce671c0e6bfe3fffffcb3333551f0781f8f8fffc00000003c3c00e0180e3f010000ccccc30ccccaa00000000003fff33332c80000001ce671c0e68003c3c3cf3030351e0f87e07070003ffffcf3c3c3f91ce671c0e6bffc0000000000000
  | 3, 1 => 0xffff8007ffc0000000000000000ff000007f83ffffc03ffffc039f1c000000e038033003203333315ff1f8007f9fffc0000f3c0000a01ce671c0e6800000000000000001ce67ff8e6bffffffffff333355e0f87fff073fffffffffffffffffffffffffff8e3ffff2cbffff5f
  | 3, 2 => 0x7ff8003ffffffffffffffff1cfff1c0e7f8ff33332ff333375ff000007f83ffffc03ffffc03ff00000000003f03fc03f000000001f078000f8fffc3c3c30c3c3c06ffff8000003ffffffffffffffff00000000003ffc0000003ffffe01ce67ff8e6bfffffff2cbffff5f
  | 3, 3 => 0x7ff8000003ffffffffffc1e1ce67ff8e680000000003ffff5fff000007f800000000000000000e0000007000003c003c03c0039900007fff070003ffffcf000001fff000007f83f000000003fc039fff000007f83ffffc3ff0ffc3f9fffff80000000000000003c3c3e0
  | 3, 4 => 0xe3198007197ffc0003ffc0003e1ff000007f83f1ffccff37fccfbfe0ffffff07c003c3c3cf3c3fff900007fffffc003fffffffffffff1ce671c0e6b8e3f3f3efb333355ffff8000003ffc0000003ffffff00e0700006000303030c333335100000000000003fffc000000000
  | 3, 5 => 0xffffffff073fffffffcf3ffffffe319800719400000000000000001ce671c0e6bffffffffffffff55e0f80000003ffc0000003ffffe0ff000007f83ffffffff03fc039f00000000003f03fffff000000001fe7f1c0feffff33333cf333355e0007e07000003c3c3cf3c3c399
  | 3, 6 => 0xfffff807c0fc00000fc03fc60e319800719400000000000000a01ce67000063fffc3c3cf333335100fffff807c00003c00f003c06000000000003ffffc03f000000001ce671c0e6800000000000000001ce671c0e6bfff33332cbffff55ffff8007f83ffffffffffffffff
  | 3, 7 => 0x1ce671c0e6b8e3fffffff3333551ce60000e03ffffc03f03333355ff000007f83f03ffffffffc039f1ce60000e038e3fc03203ffff5fe3198007197ffffffffffffffff1ce671c0e6bffff3f3efb333355fffffe07070003c3c3cf3c3c3f9e3198e3f1940000000000000000
  | 3, 8 => 0xe0f87e07070003ffffcf3ffc3ff1c000000e03803ffff203300315ff000007f838e333332cb300315e0f87e07070003ffffcf3ffffff00000007ffc0000003ffc000001ffffffffffc0000000003ffffffffffffffffc00000000000000001ce67ff8e6b803fc03203fc031f
  | 3, 9 => 0xe0000007000003c003c03c003991ce67ff8e68003fffc003ffff5f00007ff8000003ffffffffffc1f00e67ff80680e003fc0c803fc40e0f87fff070003c3c3cf3c3c3f91ce671c0e6b8e3ffff2cbffff5f00000000003ffffc03f00000000e0f87e3f1f4003cfcfdf7c3c3fb
  | 3, 10 => 0xffff8007f83f03fc03f03fc039fff000007f800000000003fc039fe0000007f80003fc03f03c0039fff000007f80003fc03c03fc039f00000000003fffc3c3cf000000000000000000003fffc003fffc1e1c0071c0e03f03fffff033333151c000000e038e33003203300315
  | 3, 11 => 0x1ce671c0e6b8e333332cb333355e3198e3f194000ccccd34ccccaa00000000003fff33332c80000001ce67ff8e6b8e3ffff2c80000001ce671c0e6bfff3f3f3cf3f3f5700e0700006000333330c303035100007ff8000003fffc003ffffff1ce671c0e680000000003fffc00
  | 3, 12 => 0xe071c006000303030c3030351ff000007f83f03fc03f03ffffffe3198e3f19471cccccd34000000e3198e3f19471c0000d34ccccaa1ce671c0e6bffc0000003333340e0f871c006000333330c3fffff51ce671c0e6b8e00000003333355e3198e3f1940000000003ffffff
  | 3, 13 => 0x3ffc3c3c30c3c3c06e3198e3f197fffffffffc00000000007ffffffffffffffffffffffe0f87e070700000000000000000ffff8007fffffc00000000003e0ff000007f80003c003c03fc039fff1f8ffff9c0000000000fcfcaeffff8007ffc00000000000003e1
  | 3, 14 => 0x3ffffffc00001f1ce671c0e6b8ff33ff2ff33ff75e0ffffff07c003c3c3cf3c3c3f900e0700006000303030c3030351ffff8000003fffffffffc0000001ce671c0e6b8e333332cbffffffff000007f83f03ffffffffc039f1f0781f8f8fffc3c3c30c000000
  | 3, 15 => 0x7fffffc003ffffffc000000ffff8007fffffc0003ffc000000ff000007f80003fc03f0000001f1f0781f8f8fffc3c3c30c3c3c061ce67ff8e6b8e00000003ffff40ffffffffffc003fffffffffffff1f000000f83ffc3c3c30c3c00061ce67e000638e3c3c30c3ffff59
  | 4, 0 => 0xff000007f83ffffffffffffff9fff000007f83f03fffff03fc039fe0f87e07070003c3c3cf3c3c3f900007ff8000003fffc003fffc1eff000000003f000000003ffff801ce671c0e6800000000000000001ce671c0e6800000000033333551ce671c0e680033330003333355
  | 4, 1 => 0x1c000000e000000000000000000ffffffffffc003fffc003ffffff00e07e000638e3ffff2cbc3c359e3198007197fffffffffc0000a01ce67ff8e6bfffffffffffffc1e00e0700006000303030c3ffff511ce671c0e6b8e3ffff2cbff335f00007ff8003ffffffc003fffc1e
  | 4, 2 => 0x3ffffffffffffffff00000000003fffffffffc0000001ce671f8fef8e33f3f3cf333357e0f87fff070003c3c3cf3ffffff00007fffffc000000000000001fe3198e3f19471c0000000cccca0ff000007f8000000000000000001c0601c0e0bffc3c3c30c303004
  | 4, 3 => 0xe0f87e07073fffffffffffffffffff87fffff3f03ffffff3ffffff00000000003ffc0003ffc000000000001f8f8c0003c3c30c0000061ce67ffffff8e3fffffff33335f00e0700006000303030c3030351ffffffffffc003ffffffc00001f00007fffffc0000000000000000
  | 4, 4 => 0xfcfe7fc7e7bfffffffffff3f3fd1f0781f8f8c00000000003c3c06ffffffffffffff33332cbfffff5e0f87e07073fffc3c3cf3c3c3f9fffffffffff8e333332cbffffff00ff800007c0fc00000fc000060ff007fffffff03ffffffffc039f0000000000071cccccd34ccccaa
  | 4, 5 => 0xfffff1c0e680000000000000000ffff8000003f000000003fc0380ffff80000000000000003fffc00ffff8000003ffffffc003ffffe0fffffe070700000000000000000ffe67ffffebfe3fffffcbffffdf000000000000fc03fc0fc03fc60fff87e07ff3f03ffc3ff3ffc3ff
  | 4, 6 => 0xfffffe07ff3fffffc3ff3ffffffffff8000003ffc00000000003e0fffffe07073fffffffffffffff9fffffff8000003fffc003fffc1ee0f80000003ffc0000003c3c3e0ffffffffffc0000000003fffc00ffffffffffc003fffc000000000ffffffffffffffffffffffffc1e
  | 4, 7 => 0xff007ffff800000000000000000fffffff8003fffffffffffffffefffffff8003ffc0000003ffffe000000e3f194000ccccd3400000affffffffffffffc3c3cf3fffff900000000003fffc3c3cf0000000ffffffffffff03ffc3ff3ffc3fffffffff80000000000000000000
  | 4, 8 => 0xfff87e07ff3ffffffffffffc3fffffffffffffffffffffffffffe0fffffffffffffffc03f03ffffffffff80000038e00000003333340ff007ffff83f03fc03f03fc039f000000000000000000000000000ffffffffffff03fc03f03fffffffffffffff83ffffffff03ffffff
  | 4, 9 => 0xfffff1c0e6b8e333332cb333355fffffffffffffffffffffc3c3f9fffffffffffffffffc003fffffeffffffffffff03fffff03ffff9f00000000003ffffffc000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9295492495ffffffffffd5555e0edfafedf6f1b6fffd7cf3ffffff7d6ab6dbea3a4bfd57203ffff1fffffffffffe492aaaabaeaaaa1fffffa490003ffd5555453ffffe0edb05b6f6f1b6fffffcf3fd57ff3ce671c1e6b8e333332cb333355dbdffffedde492aaaabaeaaa81e
  | 0, 1 => 0xedfab6df6a1b6ffd57c53ffffff7d6afffbea3a4bffff203ffff1fedfaffff6f1b6fffffcf3ffffffdbdfa490003ffd5555453fffde0edfafffb6e1b6fffff4d3ffffffff20124ffa3f03fc03f03fc039fedfaffff6f1b6fffffcf3ffffff7da45b6beebaebffff2cbfd575f
  | 0, 2 => 0xedfaffff6f1b6fffffcf3ffffff9295492495ffffffffffd5555e0494ab6da48124bfd54003fffc1ee4f87e07270927c3c3cf3c3c3f93c201041e238033003203300315edb05b6f6f1b6fffffcf3fd57ff494afffa48124bfffc003fffc1eedb05b6f6f1b6fffffcf3fd57ff
  | 0, 3 => 0xdbdffffeddffffffffffffffdfe7d20124bea3a03fc03203fc031fffffb6dffa2492a802b02aaaa1fff6ab6dffa3f4bfd57f03ffff9f6deafffb6e1a6bffff0c3ffff5fedfaa490001b6d5555453ffffe0ed20124f6a1b03fc03c03fc039fffffffffffe492aaaabaeaaaa1f
  | 0, 4 => 0xffb55b6fffffffffffffffd57ffff20124ffa3f03fc03f03fc039fffb55b6fffe492aaaabaea8021f7deefffbeebaebffff2cbffff5fffb55b6fffffffffffffffd57ffedfaffff6f1b6fffffcf3ffffffffffffffffe492aaaabaeaaaa1fdbdffffeddffffffffffffffdfe
  | 0, 5 => 0xdbdffffeddf6dbfffebaffffc1effb5124ffa3ffffd57f53fd57ffa4f0700126092743434d34343f100005b6fffc002aaaabac00001fbeb55965f7fffffffffff7557f5bef779e5f7f6dbfffebaf777615494afffa480002aaa8002aaa81eedb0124f6a1b6ffd57c53fd57ff
  | 0, 6 => 0xb6b50005b7edb40003ffc0003e1ff6afffffa3f4bfffff03ffff9fffb55b6fffffffffffffffd57ffa4f07805270927c3c3cf34343f180904924051b6fffffcf15555e0ffffffffffe492aaaabaeaaaa1fffb50000003ffd5555453fd57e0ffffffffffe492aaaabaeaaaa1f
  | 0, 7 => 0x1b0781f8d8f6d83c3c30c3c3c06f6fd7f27b7edb7ebebfffc3c3f9fffffffffffffffffffffffffffedfaa490001b6d5555453ffffe07da45b6beeba83feab28bfc031f00000000001b6d55554515555e0a4f07805270927c3c3cf34343f1494aa4900012495554003fffc00
  | 0, 8 => 0xbef779e5f7fffffffffff7777f56d6ab6db6a00000000002aaaa1f6d20124b6a00000000002a8021f00dfedb005c0fc03fc0fc03fc6024e0700126092743434d34343f17da45b6beeb2cbfffe28bfd561fffffffffffffffffffffffffffffffffffffff6dbfffebaffffe1f
  | 0, 9 => 0x2420492122124bfffc001555601acf279e5670927ebebcf36363f5ffb55b6ffff6dbfffebaffd561fff20124f6a3f03fc03c03fc039fbef779e5f7fffffffffff7777f57d20124bea3a6bfd57243fd575fe4b05a07270927c3c3cf3c143f97d20124bea3803b803203b8031f
  | 0, 10 => 0xff20124ffa2402a802b02a8021f6deafffb6e1a6bffff0c3ffff5fffffa490003ffd5555453ffffe02ce271c166186333330c33333557d6afffbea3803baab203baab1f084279e040124bfffc003777414a4f07925271b6fffffcf35757f1acf279e5671b6fffffcf37777f5
  | 0, 11 => 0xffb55b6fffedb7ebebfffe943ff24e0700126082303030c3030351fffffffa483ffffffd453fffffe494afffa48124bfffc003fffc1ee4f87e07270927c3c3cf3c3c3f9ed20124f6a1b03fc03c03fc039fffffa490003ffd5555453ffffe09295492495e492aaaabac000000
  | 0, 12 => 0xed20124f6a1b6ffd57c53fd57ff92950000003ffd55554515555e0004aa490000000000000002a8000000492000124bfffc001555400e4f87e07270927c3c3cf3c3c3f9ed20124f6a0002a802802a8021fffffa4900024900000002aaaa00494afffa48124bfffc003fffc1e
  | 0, 13 => 0xacb05965671b6fffffcf37557f5ff20124ffa3f6ffd57f53fd57ff7da4124bea3aebfd57243fd575f8295000415c5b40000dfc0000e0c3198e3e19471cccccd34ccccaa494afffa48124bfffc003fffc1e6da05b6b6e1a6bffff0c3fd575f12055b6fffe492aaaabac00001f
  | 0, 14 => 0xa4f07805270927c3c3cf34343f13ca45141e6b8e333332cb3113557deefffbeea082aaaa28aaaaa1fdbdfedb495ffffffffffffffde09295492495ffffffffffd5555e0edfaffff6f0002aaaa8a2aaaa1fffffa4900024900000002aaaa00ffffedb495fffffffffffffffe0
  | 0, 15 => 0xffffedb495fffffffffffffffe000000000001b6d55554515555e0124fa49090e490000030c02a800ffffa490003ffd5555453ffffe07deefffbeebaebffff2cbffff5ffffffffffff6dbfffebaffffe1fff205b6ffa364bfffeb03fd561fff20124ffa3e03fc03b03fc031f
  | 1, 0 => 0x2ce271c1661b6f77774d37777f5b6f57925b7fffffffffff5757f1ffffb6dffa3ffffd57f53ffffffffffa490003ffd5555453ffffe0acf279e5671b6fffffcf37777f5ff205b6ffa3f4bfffff03fd579fffb55b6fffffffffffffffd57fffffffffffffffffffffffffffff
  | 1, 1 => 0x4aa490000000000000002a8006d6ab6db6a1b6d5555453ffffff7d20124bea3b6ffd57653fd57ff1205000090e490000030c000000ffb55b6fffff93feabfaffc039f3c20124bea3803b80320330031ffdfea490003bed5555453ffffe049005b6a48124bfffc003fd541e
  | 1, 2 => 0xff20124ffa3f03fc03f03fc039f1205000090e490000030c000000ffb5124bea3ffffd57653fd57ffdbdffffeddffffffffffffffdfe7da45b6beeb8e3bbbb2cbb9135facf271c1661b6f77774d37777f5ff6ab6dffa2402a802b02aaaa1f64e87e03260927c3c34d3c3c3f9
  | 1, 3 => 0xffb55b6ffffe93feabbaffc031fbeb55965f7fffffffffff7557f5825ba4941145140000d3402a8a07d6afffbea2002aaaa202aaaa1f6d6aedb495c002aaaabaeaaaa00fffffffffffffffffffffffffffffffedb495e492aaaabaeaaaa007d20124bea38033003203b8031f
  | 1, 4 => 0xbef779e5f7e492aaaabae2222152ca0514166186333330c33113557deefffbeeb2cbfffe28bfffe1fedfafc95271b6fd7d7cf3fffff19295124b6a3ffd55554515555ffedfaffff6f1b6fffffcf3ffffff494afffa48124bfffc003fffc1effffffffffe492aaaabaeaaaa1f
  | 1, 5 => 0xdbdfedb495f6dbfffebaffffc0024e0700126092743434d34343f16d20124b6a00000000002a8021f3ce671c1e6b8e333332cb333355ffb55b6fffe492aaaabaea8021fe4f8740126092743434d3c3c3f1530d861a98e490000030c88880a7d205b6bea3a4bffff203fd571f
  | 1, 6 => 0x7da45b6beebaebffff2cbfd575f1084492084baebffff2c9555540edfaffff6f0927ebebcf3ebebffff20124ffa3f03fc03f03fc039f6deafffb6e0002aaaa082aaaa1fffffb6dffa3ffffd57f53ffffffffffffffffe492aaaabaeaaaa1f494afffa480926aaa9452aaa9fe
  | 1, 7 => 0x7deea490003ae95555043ffff40e4f87e03260927c3c34d3c3c3f9ffffffffffe492aaaabaeaaaa1f00dfedb005c09002a80ac02a80024e0700126092743434d34343f13ce671c16638e333330c3333355ff20124ffa2402a802b02a8021f3ce671c1e6a082222228a222215
  | 1, 8 => 0x494aa495b7d2495556baffffc017d20124bea3b03fc03603fc039facf27885271b6fd7d7cf37777f19295492495e492aaaabac000000e4b05a07270927c3c3cf3c143f97d20124bea2002a802202a8021ffffffffffffffffffffffffffffa4f070052709270303cf30303f1
  | 1, 9 => 0xff20124ffa3f03fc03f03fc039fb6b54925b7edb402abffc0003e1b6f57925b7edb7ebebfff4343f1494afffa48124bfffc003fffc1e6deafffb6e1b6fffff4d3ffffffdbdfa490003ffd5555453fffde07da45b6beea082aaaa28aa8021f3ca45141e6a082222228a200215
  | 1, 10 => 0xffffffffffedb7ebebfffebebffedfafe97271b6fd7d7cf3fffff9ffb55b6fffffffffffffffd57ff9295492495edb7ebebffd4141e0edb05b6f6f0927ebebcf3e943fffffffffffffffffffffffffffffffffa490003ffd5555453ffffe000005b6fffdb6fffffffd5555ff
  | 1, 11 => 0x3ce679e1e6baebffff2cb7777550095492005c0b402a80fc000060494ab6da4800000000002aaa81eff20124ffa2d03e803f03e8039fe4f87f27271b6fffffcf3d7d7f97d6ab4d1e23a4b7557203ffff15bef779e5f7fcf3bbbbbef3333553ce671c1e6bbef77776db7777f5
  | 1, 12 => 0xffa45b6ffebfebfffffcbfd57df3ce671c1e6b8e333332cb3333553ceef5d1e6b8e333332cb33bb55bef771c5f6bfffff77fdb7777f5e4f87f6f6f0927ebebcf3c3c3ff9295492495ffffffffffd5555e034a40001a6a8a000032c8000341ffb55b6fffffffffffffffd57ff
  | 1, 13 => 0x4108861a081b6d5555451ddddeabef779e5f7fffffffffff7777f5e4f87e07270927c3c3cf3c3c3f94108861a080000000000088880abef771c1e6bfff77776db7777f57deefffbeea8a3ebeb2cbebeb5f7deef7dbeeb8e333332cbbbbb5f7deefffbeeb8e3bbbb2cbbbbb5f
  | 1, 14 => 0xe4f87e07270927c3c3cf3c3c3f9ffffffffffff93feabfaffeab9ffffffdf5f7ffffffffffffffff52c6230c16200000000002222215ff25124ffaff93fc03f0ffc039fb6f57001263fff57574d35757f1fffffffffffcf3bbbbbefbbbb5f0000492005c00002a80ac000000
  | 1, 15 => 0xdfedb005c0fc03fc0fc03fc60c3198e3e194410888892488880aff20124ffa3603fc02b03fc021f3ce67bebeeb8e3bbbb2cb33335f3ce671c1e6b8e333332cb333355821100041145140000d340000a0004aa490001b6d555545157fde0edfaffff6f0927ebebcf3ebebff
  | 2, 0 => 0xbef779e5f7fefbffffbef7777557deef5d1e6baeb77772cbffff55fffffffffffffffffffffffffffffb5534ffebfffff77fdbfd57fffffffffffffffffffffffffffff494afffa4dd24bfffc0affffc1effffb6dffa3ffffd57f53ffffffb6f57925b7e492aaaabae020211
  | 2, 1 => 0xe4f87e07270927c3c3cf3c3c3f924205b6fffc002aaaabac00021fedfaffff6f1b6fffffcf3ffffffffffa491223ffd5555453ffffe16d6ab6db6a1b6d5555453ffffffa4b000052709240003cf00003e1c3110a2e19471cccccd34cc44aafffaa490003f6d5555453ffffe0
  | 2, 2 => 0xbef771c1e6a492222228a222215fffffffffffffffffffffffffffe4f87f6fffc927ebebfffc3c3ffe4b05a07270927c3c3cf3c143f93ce679e1e6b2cbfffe28b777615004aa490000000000000002a800ff20124ffa3f6ffd57f53fd57ff9295492495ffffffffffd5555e0
  | 2, 3 => 0xfff77beffffffffffffffff77ffbeb51041e23fff75576537557f500005b6eddc002aaaabac00001e7deefffbeebbefffff6dbffffffbcf679e5e7bbefffffefb7777f53ce671c1e6bbef77776db7777f5ffffa495b7fffd5557fffffffe1e4201207220927c143c53c143f9
  | 2, 4 => 0x3c201041e23b6f75576537557f53ce671c1e6b0c3333228b33321524e07001261b6f57574d35757f100dfedb005c0fc03fc0fc03fc601b0780d8d836d83c143003c3c0624e07921261a6bffff0c3575751ffb55b6fffffb7ffebffffd43ffe5f8fe1f2f0927c3c3cf3cbcbfb
  | 2, 5 => 0xbef771c5f7fdf73333fff3333f5ffffa490003ffd5555453ffffe06d6ab6db6a00000000002aaaa1ffffffffffffefbffffbefffff5fe4f87e07270927c3c3cf3c3c3f90000000000092400014500001e03c205141e238433333203311315fffffffbeebfffffff6dbffffff
  | 2, 6 => 0x8211000411471c4444d344444a0414aa69a08000000000008aa80a9295492495fcf3bbbbbed111140fffffffffffffffffffffffffff3ce671c1e6a082222228a22221512050168d8e490282830c000006c3198e3e194618cccc924cccc0affb05b6fff3f6fffffff3fd57ff
  | 2, 7 => 0xe4f83607220927c143c53c3c3f9bef779e5f7ff93feabfaf762395fdfeffffefbbefffffefbffffffbef72080003ffd55554537777e092dfedb495ffffffffffd57fde0fffffffffffffffffffffffffffb6b50005b22db40003f500003e1e4f87e07270927c3c3cf3c3c3f9
  | 2, 8 => 0xffffb6db6a3ffd5555453ffffff6d6aa4900000000000002aaaa003c201041e238633113243311355ff6ab6dffa364bfd56b03fffe1f3ce671c1e6b9e733336db3333f5004aa49000006c015405003fc60494ab6da4812495554003fffc1e6d6ab6db6a00000000002aaaa1f
  | 2, 9 => 0x6deafffb6e0823abab0c3abab5f0000124b6a0000000000000001fff31124ffb7f17fc03f37fc03bf92955b6fffffffffffffd5555ff0000492495c002aaaabac000000b6b54925b7ffffffffffd5557e1e4f87f2727c927c3ebcffc3c3f9bef779e1e6bfffffff6db7777f5
  | 2, 10 => 0xf6fd7f27b7fffffffffffd7d7f9ffb55b6ffffff3ffbbfeffd13dfe7f9fe3f3f4d37cbcbdf7cbcbfb2420000122092400014500003e1bef779e5f7fffffffffff7777f5bef779e5f7fff3ffbbfef7733d5edfafedf6f0927c3c3cf3ebebff4108861a08030c4444410ccccaa
  | 2, 11 => 0x3ce679e1e7f8e333bb2ef333355494afffa48124bfffc003fffc1e004aedb005c00002a80ac02a8006d6aa490001b6d5555453ffffe0fffffffffffffffffffffffffffffb55a4fff3fffffd7ff3fd57ffe4f87f27b7c927ebebfffc3c3f982110a2e1945148888d340000aa
  | 2, 12 => 0xb6b50005b7edb40003ffc0003e1fffff5d1e6bfff77776dbfffff5cb5bfffe59565bfffc927fffc1e3ce671c1e6bbef77776db7777f5ecfa7fe7671b6fffffcf3f7f7fd3de6f1d9eeb8e333332cb3b3b57ffffa490003ffd5555453ffffe0494aa490001b6d5555453fffde0
  | 2, 13 => 0x6d20124b6a1203fc00003fc021f00daedb005006c03fc0f003fc6092955b6fffe492aaaabac00001ffffffffffffffffffffffffffff004aa490000000000000002a800ffb55b6fffffffffffffffd57ffffb5124ffa3ffffd57f53fd57ffbef779e5f7fffffffffff7777f5
  | 2, 14 => 0x5b6a480002aaa800000001ebeb55965f7fc93baabbaf300315ffffa49090fffd555575fffffe0e4f836032209254141453c3c3f9ff20124ffa3f4bfd57f03fd579fff20124ffa3f6ffd57f53fd57fffffffe97273fffd7d7cf3fffff9fffffffffffcf3bbbbbefbbbb5f
  | 2, 15 => 0xdfedb005c0d803fc0ac03fc003ca45141e6b883322328b3003153ce671c1e6b8e333332cb333355ffb5124ffa3f93fc03f03fc039f000000000000000000000000000ffffa490003ffd5555453ffffe03cfffdf1e7f8f333bb2ef33bb55494affffffd24bfffebaffffc1f
  | 3, 0 => 0x1b0780d8d8e490000030c282806bee679e5f6bfebfffffcb7777d51b0781f8d8f6d83c3c30c3c3c06c1188e3e09030cccccc30ccccaa9295492495ffffffffffd5555e0bef779e5f7edb7ebebfff6363f5f6fd7f27b7fffffffffffd7d7f9bef771c1e6bfff77776db7777f5
  | 3, 1 => 0xb6b50005b7e4900002bac000201ffb5124fffffb7fc03ffffc03ff3c6230c1e2384331132033333159215000491e5940000f3c0000a03ce679e1e6a082aaaa28a222215fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffbefffff5f
  | 3, 2 => 0x494afffa481b6ffffd453fffdfe3cf771c1e7f8f733332ff333375ff20124ffa3f27fc03f53fc03ff9295492495ff93feabfad5401801205000090f6d8141430c141400ffffa490003ffd5555453ffffe000000000001b6d55554515555e0fffffffbeebfffffff6dbffffff
  | 3, 3 => 0x494afffeddd24bfffebaffffc1e6d6ab6db6a00000000002aaaa1fffb5124ffa2492a802b02a8021fed20124f6a0903e803c03e8039f00005b6f6f0002aaaa8a000001fff20124b6a3f015401403fc039fff20124ffa3f4bfc17f03fc179fffffa490002db54141453ebebe0
  | 3, 4 => 0x82110004114d340001d740001e0ff20124ffa3f0ffc47f13fc47bfe4fafe97270927c3c3cf3c3ebf900005b6fffc002aaaabac00001fbef779e5f7fdf7fbfbfff7373f5ffffa490003ffd5555453ffffe02ce2708126186313130c33333519295492495f6dbfffebad555400
  | 3, 5 => 0xffffffff6f3fffffffcf3ffffff821100041144100000924000000fffffdf5f7ffffffffffffffff5ffffa490003ffd5555453ffffe0ffb55b6ffa3ffffffff53fd57ff92004924903f4bfffff015555803ee771c1f6fcf333333cf333355e4f87e07270927c3c3cf3c3c3f9
  | 3, 6 => 0xdfa49005c0b400000fc02a860000000000000000000000000000bef77885273fffd7d7cf37777f100dfedb005c0b403e80fc03e8609295492495ffffffffffd5555e02c6230c16200000000002222215fffff5d1e6bfff77776dbfffff5fffffffffffffffffffffffffff
  | 3, 7 => 0x3ce679e5f7f8e3bbbbbef333355bef730c5f23ffffd57f537777f5ff205b6fffff03feabfaffc039f7deeb6dbea3aebfd57243ffff5f82110004115f7d5555d755555e0bef779c5e7bffff7f7efb7777f5fffffe97272db7c3c3cf3ebebf94108861a080000000000088880a
  | 3, 8 => 0xedf87f6f6f1b6fffffcf3ffd7ff3c205961e23a4bffff203755715ffb55b6ffffcf3bbbbbefb9135fe4f87e07271b6fd7d7cf3d7d7f900000005b7c0000002bac000001ffffffffffe492aaaabaeaaaa1f6d6ab6db6a00000000002aaaa1f7deefffbeeba83feab28bfeab1f
  | 3, 9 => 0xe4b01207220927c143c53c143f96d6afffb6a124bfffc003fffe1f494afffa48124bfffc003fffc1e00ceedb00480e803fc0c803fc40ffffffffffedb7ebebfffebebff3ce671c1e6baeb77772cb77775592950004903ffffd57f515555e0e4f87e2f3f4927cbcbdf7c3c3fb
  | 3, 10 => 0xffffb6dffa3f93fc03f03feab9fff20124ffa2402a802b02a8021fe420124ffa0903e803f03c0039fff20124ffa3f03fc03f03fc039f9295492495ffffffffffd5555e0000000000012495554001555400be6279e5f23f4bfffff037777953ca41041e238e33113243311355
  | 3, 11 => 0xbef771c1e6bcf333332cb33335541088e3e194000888892488880a9295410084bfff77776d95555e07deefffbeebaebffff2cbffff5f3ce671c1e6baeb37372cb37375524e0710126186333330c3131351494afffa48124bfffc003fffc1e7deef5d1e6b2cb777628bfffe15
  | 3, 12 => 0x2ce271c166082323230c3232355ff20124ffa3f03fc03f03fc039fc3198e3e19471cccccd34ccccaac319861e1945140000d348888aabef779e5f7fffffffffff7777f5edfaf5d1661b6f77774d3fffff53ce630c16238e111110433333554108861a080000000000088880a
  | 3, 13 => 0x12481414000141400d39dcf3e9dffffffffffdddddea00005b6fffdb6fffffffd5555fff6fd7f27b7e492aaaabae828219b6b50005b7edb40003ffc0003e1ed20124f6a0903c003c03e8039f490a86da4800000000000a8a80e242000012200000000000000201
  | 3, 14 => 0x3ce671c1e6b8ef33772db337775e4ffffb727c9b7c3ebcffc3ebf934e47101a6a8a323232cb030351ffffedb495fffffffffffffffe03ce671c1e6b8e333332cb333355ff20124ffa3f03fc03f03fc039f1b0781f8d8f6d83c3c30c3c3c06
  | 3, 15 => 0x5b6fffc002aaaabac00001fb6b50005b7edb40003ffc0003e1ff20124ffa2402a802b02a8021f090280d848124814140003c3c067deefffbeebaebffff2cbffff5f6d6affffffc002aaaabaeaaaa1f1b050168d8f6d83c3c30c3c14067deefe93263aebd7d70c3ffff59
  | 4, 0 => 0xfffffffffffffffffffffffffffffb55b6fffffdbfffffaffd579ff6fd7e07272db7c3c3cf3c3c3f9dbdffffa4836dbfffc003fffc1eff6aa490003f495555403ffff807deef5d1e6a082222228aaaaa153ce671c1e6a082222228a2222152c6271c16210433330003333215
  | 4, 1 => 0xbeb55965f7e492aaaabae2002156d6afffb6a124bfffc003fffe1f74ec7f23a6baebffff2cbd7d7599295492495ffffffffffd5555e0fffffffffffffffffffffffffff6deaf491261a6b57570c3ffff517de67bebeebaebffff2cbff775fdbdffffa483ffffffd453fffdfe
  | 4, 2 => 0x9295492495ffffffffffd5555e000000000001b6d55554515555e03ce671e9fef8e33b3b3cf333357edfafedf6f0927c3c3cf3ebebff0000124b6a0000000000000001fc3198e3e19471cccccd34ccccaaff205b6ffa2402aaaab02a8021f1a0701e0d0f6d83c3c30c343404
  | 4, 3 => 0xe4f87e07271b6fd7d7cf3d7d7f9fffaffffff3f6fffffff3ffffff9295000495edb40003ffc0001e000000168d8c000282830c0000063ce67beffff8e3bbbbbef33335fb6f57925b7ecb3ababbef030351ffffffffffe492aaaabaeaaaa1f00005b6fffc002aaaabac00001f
  | 4, 4 => 0xfeff7fe7f7ffffffffffff7f7fd090280d84800000000000282806ffffffffffffffffffffffffffff6fd7e07273fffd7d7cf3d7d7f97deef7dbeeb8e333332cbbbbb5f0095000005c0b400000fc000060ff205b6fffff03feabfaffc039f0000000000030c44444104444a0
  | 4, 5 => 0xfffff5d1e6a492222228aaaaa15ffffa490003f915401403feab80ffffa4900036d95554003fffe00ffffedb0003ffffffd453ffffe0fffffe9727249282828a2aaaa19ffeefffffebfebfffffcbffffdf0000000000006c0154050015460fff87e4fff3f27ffc3ff3ffc3ff
  | 4, 6 => 0xfffffedfff3fffffd7ff3ffffffb6b50000002db400014500003e0ffffffb7b7ffffffffffffffff9fffffffa4836dbfffc003fffe1ef6fd2400003ffd5555453d7d7e0fffffffffff6dbfffebaffffe1ffffffffffff6dbfffebaffffe1ffffffffffffffffffffffffffff
  | 4, 7 => 0xff6afffffa2402aaaab02aaaa1ffffffffeddffffffffffffffffefffffffa483ffffffd453fffffe00000a2e194000888892400000afffffffffffffffffffffffffff92954804053fffd7d7cf15555e0ffffffffffffb7ffebfffffebfffffffffa482492aaa8002aaaa1e
  | 4, 8 => 0xfffd7f6ffffffffffffffffd7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa490003cf11111043bbbb40ff6afffffa3f03feabf03feab9f929500000024900000000000000ff6ab6dffa3f03fc03f03feab9ffffffffffa3ffffffff53ffffff
  | 4, 9 => 0xfffff5d1e6bcf333332cbbbbb55ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffafffff9f92954920003ffffffd4515555e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 589 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 589 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 589 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 589 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 6
  | 6 => 221
  | 7 => 1179
  | 8 => 717
  | 9 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf6f24b0bc5984000b80225378e5687026f1e5ec75bacda6e
  | 6, 0 => 0x42f2dc1c422033d4406cee3b404bc9ac4024f5e73e9368923e344ee33e2d48e83c154bd73adf374639678e2a3727e8d736b6f8083612d7fa34819b0634480bfe3317d797314c888d31035f84302bd0f73013832e2fd2c42a2d8bd8002d42abed2d1c91c82b40c63d2ae781322975f75c276014ca26c226ff269fc355262a743324d8077c23ce81212217890721bb9a4420eef53e1fa072d41f7bf4f11f5690ca1ed8dc161db284aa1d2442c21d1956961aa8b4dc1973f4e718fe09c61898b6e0177737de15b7a10e1596b80713bef97313ad367f133d58230adb37ef08f2d4690753bb7c0669dfa30666d2090558eefb04382ea1034c264e01ed745800181fb3
  | 6, 1 => 0x8e5145e6878afc0f8714f60886b108058569b5e0851b7901851ac1ba850a029880d99619809a59e27fe030627f1426547e06fa1a7a90706e79c15e5f7994f9d177d4d88f75621c20745c7f217419b07c738f65a972379e96714fc0567131eff76f96bc206d1012356abf41bb6a4fd1d76974a4f9694e8b3a69442884688f37eb67ec1491676a836c6510e4de64efb6af63ec987c63df617563d07aa663ca26cc630250e16222274861e905eb5ffe1b885e7df3df5def481a598169cd571d5d4c56a50eb5563ef602561d16c5558a7479549db4f2545903ac530af91a528dd1ed506ff16e502e37ca4fe11ce24a473620497e38104645eab845c4ace14549d736
  | 6, 2 => 0xd456a8ced288ff04d10fc393d0c708b2d05236c3ce7f361ace6fa11ccdb7d596ca889f4dc7264fd5c62dd328c53ca68fc4e6aa82c3e3d5a9c3472074c1077b21be56b643bc808102bc1881bdbb7b8236bb016d98b99eb4b3b950e19fb8aa7d14b7da06f8b7ade4d4b58494d5b4c29927b4c259beb48073d6b475cb8cb3bcd150b1cc7a63afac2a86adfc73a0adc8396cad522c33ac55c78dab8f73dfab73931faab85cb7a72e3c89a6dd04b3a571d11da493501da4628d7aa3ccccf8a36e0842a295f6a2a1d67ea1a03ae73b9d8685b99cc76ce79928b30198020ec697ec637e96a86aad936d94ac9130a6558fe1033e8fac36038f86f9798f16e5758ebae800
  | 6, 3 => 0xff1872bdff1624fbfe6bee6dfb472eaafa701782f71365c2f70c97cbf5e3bec7f307fcc5ef71a2d3ee8949a8edbecb7eeb0155b6eafc7e66ea8e34c2ea418072e9314073e7e8545ce617d1dde4c7a51ee29529a0e238a84be0eab0dadffcd936dfac8e58daac459cd89103a6d7ab119ed7698253
  | 7, 0 => 0xf5ad0bb0f3775340e602a860e18e35e0e02eb100e00591e0ddfca3d0d65691d0d3721ed0d2eb4f20d1898a10cbe7aec0c51f0e90c3670f10bab3c220b9cd77b0a74d4000a6e173a0a61ec200a4627ff09886791090857150901a06208cc92b408b20ca80868d31f085d631f08439c0e082364b4080ed28007a8ecb8076ca8b5072f7f9a072b8fbc06e1b52406d3b6a9069ee05906702c4b065e0f15062261d50613389005d30688057d9fd9057cac940531292b051f44d704c274a204bc783904a619a8047fc0e103e94812039d8bc8030285c302f837d302dd727602af43b6029260bc0285c8da0283078002225ac901c0a2e700e3454100ddacaa00957acb
  | 7, 1 => 0x1c0f84c21bf9dfd31bf5e1041bcad3701bbca6341b8667f21b697d621b5765041ae869901abab82519f6988819d9ebef19a8d3dc195744361939f47c1931313f1910df2a18fa936918c949bb18be3e001874ded0182d10ee1813dd1218110f5d17dbd64a17643bc3175808f0173e0bcc16f60d7916d9da46168d29e0166030cc165ad6cc160f47b9160187df15f327ca15e7beba15b7a10e157ca56d154ba2b4153e33c315383566152e3375152a4a5f1524509813ecef1313cdcef513b644a213b5581412f79db512b4c0401297dbf8124f981e1248e20b12373fbc1234946b122445001217d218120d0f3e1205f30a11887d4611452137111cee1b1090d493
  | 7, 2 => 0x2891e9e228727a44283e1289278a8ea827658a052763609f27568a0e2755dd0726e3691a26cf67d3265d7657262a7433260f2fa525fb628a259602d12592bbe825771f2b252993fe24fa38a224f5ea6824e315d324a81ff224510b1c23d66c0123aa150623576d9f233fc4e7231151c222ee679722776461222cbc9922178907220049b521fca9e321fc0c0b21f21be5218e6eda21811b9d20e5525020d7c66920bfad6f20b904b820a9d5a320a45b0a2086e9f0205b4efb203dc7d2202c095d2014f6c61f4709081f3d62c71f39f1401e9c7e4d1e9b53ed1e15127d1dff544b1d74b63d1cf51ab41ceb37d71cbc460c1cbc0e2b1cadccc41c7cdbcc1c520d8e
  | 7, 3 => 0x36683034360e644d35e429ae35d2ac5935544d1434fe19b3347febe2344473dd343e2e1c342ef2dd33a1d4ea338ca33333689a1a335a973e330fd5ca32b0d2f132958d943269850132607e9c3238bb093229cf8a3164e7e830e893b330de91cc30ba657c3061e1e030166e862f97392e2f8d19062f2788eb2f24dae12eeb9d9e2e5e87332e51cea52e44bd4a2e31d6302de8c92b2dc2b55f2d8fa4172d457aa52d2583f22d1ff4002c2916912c0bc31d2be875e42b6264c42aeab0122ae9ebb22ac92e7d2a9d14172a97ccdf2a5677f52a3f643f29c26c2429b903242993a3d429624d3a293d672c28f77bf628eb3d4b28d519c928c9e06028a985ec289afaa1
  | 7, 4 => 0x4424224d4414e544440e6a4d44046dfa43e3e15643c02be143b7b703438a343e42aa2aba420439e5415f7a8a4128b85840cbc70d40bf425e4062af313f9a5c103f9658e93f0ca2f23ea6761b3e9ab4e33e7b3bf63e5784fc3e47ef593da1925e3d9558c63d7fd1de3d41f7523c760c233c223b9f3c154bd73b8770e43b71b4d33b6b59533ad32eb03abf5c353a7021c33a6e72be3a6dfa2b3a5a8dcf3a2e21c83a1361173a0ea20039f0f12a39c351b3399a680e393e297538e40d9c389f24023899c02a3823a33e380742e137c7098337c081193786d8fd3757743e375409f4371c88c836f204e136e9b4de36c814c3369c324d369a158a367e9fd2366f70bd
  | 7, 5 => 0x522f72ed51b27c0b51755fe3511534a5510967b850ffbcde505c8c7950163bdf4fdfb32d4f3dc68f4f2eb7bd4ee0995c4ea8df604e50438c4deb8f024de93e584dd8066a4d8ff10f4d5727714d3882744d0eb2024cafc42b4c9f72924c87408b4c5c6bea4c55cdc74c3562914c1affd44bf6ce9c4bcddd2b4bb054c54ba9c4c84b49022a4b1ddb444b1a45554af6c6034ad4bf8d4ac1297b4abd17144a50ca294a386e6c4a1e2fb049fab5e949ae78a449880388495d7fa14910dbce48eba98648d1af47482c689d481ce815481a5d4d477d641f472e15e6467018b645f9c48845d98c7f459003fa457ec83c44f16e8b44ea75fb44acb681449cab7f446036eb
  | 7, 6 => 0x5fe8db155fe2f2035fd6473d5fc39fa05f58cc9f5f57bf115ef28c9d5ec60b925e6720a05e5e75555e588f0c5e087dba5dd98a345d6247a95d448e255d2738d75cb99ddb5c84c4a85c35b7855c19f3645bf34b495bc1c96e5bbbe13e5b5bdba75b4a33cd5b3fd6e45b2e106e5b24f6d95ae63bb05ace75935ab74c2b5a659f515a3bcf3b5a25d2055a1bef2859fde2ca5969f0b458ff5b2158ee558458d128545889655a585f81d55821f3d65760a78357070c4f56b3e7e0568b7174563cbfc755e5f96d55b2637e554930445503964854fc627254edeb3854bedd225476faa35442c47553fc49d053fb3a9c5339be9452fb8e9552f5349d52e892b352351872
  | 7, 7 => 0x710571fe70e66c6970abd6ca709007b370833a4e701d973e7014f6926fe18a426fb99b076f61bd9c6f14064c6eb3f09e6e2fbe2a6e1c139a6df22b9e6def1a866de78ef06d9e77176d95e93e6d9299316cf2dada6cadcb4a6c9e0db56c895a616c6df3a36c0ff19b6be9d66b6bdbbe3f6bc7f5d66b7413c26a94869969e10c5868c27bcd6889e0736811d69167f50e07679e9220679d2e7c676a836c66e9ba7566cbbb6066552c5b662ec62465a071736563b32f64f452d764e4a61b6401096263e0daa363175b5762f7163562f4f7ad62eabe4862d1bbfe62ccf2c462a1485e624e87096213a7206201cc4d61dfb50661c4ca096107235260fcf7896062af3f
  | 7, 8 => 0x7d6c15fc7d58310d7d4fed507d31c4957d2cd0197d1f84c27cf9946c7cd451587cbb4c977caa47f77c909a017c23b9497bf5e21c7bf58cb67b4e4f277b4e07a07b3f20127af61b537a9ea1747a54a06779fe75a0796ca7a079666fff794141fd7929a6147922f37978af36c178975718785591a87814fb1477f5cd547780824677454c1d772dadb277210dc97703b2f7761b0032760eb67b75f169c575d6697375ae762f759330d27567283f754a76b3753cd87c7513904c74fcac3d74f0820b746f70fc744c28c074262cd673eb9fbf738f65a973405c567318b350731551ac72d6cc9f72b8d057725cb80171d87357719afeef7199e6aa7165625d714fc056
  | 7, 9 => 0x8d40570f8d37705c8d2a907c8cd57b3f8ca0d3198c7cc56f8ba786738b4205528b313f378afb01f28a9398608a6c67b38a543bd98a36db3189ba255089a81592897363778949df0988f3d1a2883a1e288822531b87658eed86c4cffe86a6bff686a4b7d68698f625867a875885820d04857d0f57857a9b808533706885325e868469c0f9846045eb8422344c841b593183bdb7d78395fa12837178e8836a64388327345182c4879382be731781e18a558159c9f08114bdd5809a2239807d561d80761e008072204780199cab800163fe7ff077797fcbd2357f16c98d7ed72b9e7ecb9a337e77af467e36f1407e1641fe7e0913087ddaa5077dba790d7d996a0c
  | 7, 10 => 0x9ad328379abf43489abd2e659a9a9c9d9a847f4299ffa31e99f074099995b9589966336f993fbe53993a630598ede31198c5d58398840e3197acbdb1979d429296e4dc7b969f2afe96908a209631d63d962dd884962b347495d69e2595c8b3d794f65d6094f64d12949afbf393dbdd1893d1fa3b93cfad2f93cc4e5a933652cc92fa430d92ce3a7a92b8edad91bb27d09181ae30912d01219113a2ba90faa97290e1406c90c20f4b90b5c04f9079741d9063591e9041c92b8fa43def8f5371058f2c762c8f212ce38f15c2b78f0716dc8eef412e8ed7b53c8ea617348e756af48e6aeefe8e112fb38deb1aab8db185918da15e9c8d86b0a18d6196138d5841f3
  | 7, 11 => 0xa9b9bcbfa9979555a877353fa86b7947a84c7657a8256803a7bc976ba7a52599a75a26aba748a444a67bea5ba654f32ba637c91aa6340c05a628c0c7a6076445a5efcd55a5b7b460a5b5c75aa58c3994a54d5282a4cde5cda31ddd0da2d128c4a21bb82fa1fd5e51a1d88848a17419bfa1661936a12d1aaea11191f4a0d8e4b1a0d66978a0b572eaa09fc588a079ab63a025aefe9ff356169fe8fbb19f473ef19f0c4dd99ef5815a9ee8402f9ee672889e8aa9979e57715f9e0bca2b9dede79d9dbfc3e49d693aad9d577f529d1eedb49d1992669d16fe069cde526c9cb6c4159cacdeca9c6c5b109c534fe09c1426b59be8896a9bc7547d9b16581e9ad50d40
  | 7, 12 => 0xb78e6097b777c4cfb7599c14b754e947b739b4d9b72dd4fdb7071ed1b69bac16b678c9cab5f12616b5d52153b5c738d6b5b8f130b5a4d64fb5a40fa5b58e7cbeb57b861fb5582c3eb50a61c8b4c678f3b4b13997b4ac0da2b4a22ac5b48073d6b3e83fc9b3dc40a1b3bcd150b398956eb3839ff3b374fb76b350a29bb34acaf8b2df2d80b2de4f3db2b73e45b2a1d77eb29efa65b16a41a4b032b5edafb0dd90af2ac814aefb7690ae42d19aae1cc239adcb1738ada14042ad87244facc4bd5cac928002ac52b293abbc48acaba21d90ab8d39dcab5ee949ab4ccaebaab85cb7aa7b3ef3aa64e193aa5f4975aa10cf39a9efc862a9de97f6a9cf8fa6a9c4022c
  | 7, 13 => 0xc57678aac4f17584c4a4259ec49aaf2bc470b142c45af3f8c412c2bac403b7dac3e25d53c3b5201bc3418c63c2cd0c77c28f84f6c24e5a2fc2033928c1ef4465c1e6d52bc1b2fdc6c1ae50e5c1a5fa8ec1609695c14263acc1275bc5c11c134cc0f11e14c0ad224fc03e47a5c03691f8bff9f808bfd66a53bfb67be1bf40bc43bf34153dbf198673bdb64b1ebda6d551bd816734bd67066dbd57b953bd3a3532bd339cbebcb8b0f6bc9c0c5fbb9b624dbb8d5eefbb8c09eebb7b8236bb4a70cabb45ae94bab69fccbaa770b7ba9aa7d2ba8a9739ba7e2584ba28122bba1b9cc9b9ec1687b9042b79b89f86c5b88eb957b88be143b805080eb7a1f54db7a087e6
  | 7, 14 => 0xd38f86a2d3628d8ed303e4a1d2f411f7d2b03036d234f3ead22a196ad1d3a6efd17678aed168923cd14ba1afd0dc7e4fd0af28cfd0922614d02833bacffe75a4cfb91ec9cf4c4c6acf1008b0ceb2c227ce9ae0cdce143b7dcdf784aecdf4778ecda6ad18cd9d19fccd955fcccd811539cd679067cd277a05cd203388cd09af41ccf611f9ccf20270ccb9dda5cc785317cc731cd4cc5d2d7dcc478247cc363796cb761153cb66181bcb2f93d9ca82e4d1ca67c5dfca63322bc9e741a6c96865f5c9544dabc92275f5c8a3761ac8858df7c8755623c8677298c818d4cec7ac80f8c799ca83c785e859c7560acdc75404f1c6de2ca1c61e73d1c5c6048cc5c05a0a
  | 7, 15 => 0xdd53bd86dd1950dedc9f5b07dc8733d7dc53b523dc3ecb7bdc3351e5dc185a64dc16dd87dbef145fdb8b9fa6db8828b0db57c61adb126aabdafe5c63dac79d07da9b2f8cda9ae5d0da7d8061da706628da208f12d9dbba11d9c529f5d9bea2ced972d370d95954fbd9521e35d92f797bd92b7bc2d8efed87d8c49050d8c02ba6d8ab8c6dd888c4b4d8726130d860e58bd7c9d0fdd7b78622d7989f31d743ead6d739dc77d72631afd6ef4466d6ecf6dfd6cf9d79d6cee20ad68ad725d633f60ad6324223d61ca357d603e60ed53e2f9dd512fa53d4f9c91cd4eb6a13d4e71ac7d4da488ed4a27a0dd486754ad4501e62d42cda16d40fa247d3c5372bd3bef083
  | 7, 16 => 0xee199bd5ee0f2c2aedc161b4ed10be9eed0ec2bcecf101e3ecdf4bdaecd6a87fec953893ec86bf81ec84cd3dec649995ebedfa60ebba85faebb33cbeeba35667eb7388ebeb6ae469eb5b6847eafc7e66eaf3ab7dead7139aeab87239e9f3e171e988f496e92c52d1e8d49d57e8b96856e875cb50e857d366e7ed8c62e7994209e73c13c8e6e25abfe6bd7ad1e574d706e502d5fee49df656e4107ca4e406020be3f39ebbe3d9d697e37f76d6e2e25028e2d72b5fe2bad37ce2acace3e1a2fbf1e13c4d92e13c0a65e12bb335e0eab0dae0d10892e0c3e70de085d8abe02ea024e01c9ac7dff0c459dfc005fcde842ec3de83f0e0de6f68a2de5dd1ffdda7b50c
  | 7, 17 => 0xfaabea9bfaa06856fa88a085fa5a98b7fa0eb0fff9fde3c6f9b23920f986b781f97bbcf7f9348253f8e7fe4bf88b93dff88a04c2f884a177f87247fdf86db615f8534844f7d7dc52f7aedcd5f79fce03f75ce064f72a3f4ff724aca4f70c3badf6e335e7f6819ca5f64e45d9f5ef83e5f5788333f559bdaaf55976bbf53d71f8f53c2b1cf4ffb16cf4e3d6c4f4d944e9f4a87c20f494a606f48935bff47355f1f4264e6df42637cef403192cf3cf99bdf367cc98f342bbfbf2d5091bf2a33805f270447af264f621f1f919cef1558e16f0efa983f0af8180f06e3af4f042d506eff34a12efac982ceefdf988ee9f484bee763e2eee6744aaee587d50ee545ea6
  | 7, 18 => 0xffed5e5cffdf9f6affa0ef7eff68985bff5e4a71ff54216aff0ccf6afee3b517fed01455fe6bee6dfdacc1effd576461fd3f6a72fd11cba7fd0dbf9cfcef2995fccf5712fc4a3acdfc09642efc05117dfbc7885bfbb3eaeffb97cd91fb7b65c8fb762a92faf72a31fad5b815
  | 8, 0 => 0x11f56dd811f2fca411aa665d1133706110fb98ac100ddd370fd78a7a0fc3b1df0f8b0a810f3fa5900f3ad1d20f0eb80d0ebf39420e6e27760e0815b50d7d6c860d35e4690c773f860c51f0e90c0d30c80bfe0a830bb540450a944c7d0a7b81a90a39349c0a2c156509cffd82091c800908f35af2089092cb088e2d480833f08107db97c807c4f17b07a8ecb8074f518406f85203069910f8068a0226068504fc060e483705dedabf05576b580542e9eb053879fc052a6dd704f8aa7204d92638048b09aa0449746d03b7b653036a1861034fb32f033360f9031a46c5029f3d03025d084f02364b0c0149a9e5011ae94c0109c30d00e34df100ddf2a300274461
  | 8, 1 => 0x298a64c92946da27292cd5a028c93b4a285ea28a281f543527b71d742770017727335ae826e82b01265163082592bbe8258b0893254a64ef24ebbc022406283b23d66c0123c8f7f12386ef3923771c992337f35b22e9472922a83ace227957f7224ab5592227758f21d1e5fa21bca95920fe59dd209f677720413c611f3737ef1f233dd11ec5cdd51e4a28f41e4504de1dedaf2f1da0ad9c1cca14431c726da01c4f9d401c4397801c21cf931b7a5e6c1b23c1681afe2ed51aea0a4d1ab270b8194af0fa18f6971718668b0217beeb921795e89716bebe4f165c071915ecdf7b15d593211526407d143b447a13753dcd13741cbf136e7e0313172ba712859ef0
  | 8, 2 => 0x3ff68f7c3f96d4a93f2081f13ef803273e95daab3dd5d1c13dd234a33d5b38783d4653de3d421e443cecc7523ceb48163caadeff3c82caf53c5548163b6203c23ac240543a5d6d8d3a4ff25939c157c73958a0f338e13390386f3fd638066d96378e462f375cae6737599ab236b8da2f36703f8936650291360eea82360b263135758c3a353ad8eb351a71ab34f24128343d60ba330fd5ca327bf05331caa44b31579351313616a93061e1e02f6adf782f2788eb2efa42272ee480802eaf12402eada9342e5ad0f42e4d59812dc2dfc42dbc729b2d8692982d85324f2cb507312c76797b2b6edaf12b44983c2aa02e0c2a7f57d22a709c152a4383fa29c14690
  | 8, 3 => 0x563eb4525628883b54b439e854acda40549491a2547a381d5408293353a138d552d9dbb35288adbf5169f3c25148bef55146eedb4f47666b4f23b3f54ee79c974ddd2f934d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c5c6bea4c197ce34beff0934b8bd0864b4f885c4b1a6c944a558d7649e3d24e498803884982a83a4979bcf248f2133348729a8747e83f48477d573b475dbbe84732c7a14719203d46710d20460f73274601619d45c4a49d455186bb451cc42c451304ac44fac76444bce07c44474d2343ef3faf43baff444328eb014319324343007ac442a9660541ce8a6741a5e610416d3a764127055140fbaa51404f1c0b404bf199403b100f
  | 8, 4 => 0x68f2e2c1689a8b93687be4eb686b79bd6820446d67fd978d679d2e7c67226952670c27f9668492776673a3f3661c891c65a9e55465a07173658d4dec657e3cb1653f8376650d018564bf7039649c97a1640b0b2163e0daa36379968f632cf89862e4a82462df2e22628e8b8f61ef8f4561cbcfb861ba2ea6611f4c956119ebcc610b409960e2837260b4fdac606bdc575faa0f485f0aed525f0070025efc72495efb95e65dfdfb1f5df314645d9313835d2578a05c4f4d0e5c19f3645b642e405abc8ed05ab1743c5aa50f235a85d80d59ae262458d9d417586cdc5d5843cc14582c6ced57fb0ff157897d1857273c3757071c3856f6dacc56d70d6f5679e50d
  | 8, 5 => 0x7e22d36f7e1902957df89e587ddf8e827d7af2fe7cd1c3137c5139427b9511f57b4906297b34b1e67b0689127b0410d47a7d51517a73dcc5796de2c778e8b0d578cb407b789c2ad677cf2def77cb535677666fac775fe21d7703944876f5200b769239d87610422375df2cbd75846a7275835276757993917506df3b744b2fc67433b9e77432ac4a73f5bfea73c806ee72973ea3726882b6723112c2722f1a6071e3484c716e180b70c409cc709f29e0706ee5426ff842d26fefbffa6fe334a96e1c139a6dc9ac696dbc6b376d9071996ce1db266c3fb0cc6c2af9786be59fe46bdfc9916aa615616a49ed7c69f7689d6992b6f7698745fb696c7d4d69299735
  | 8, 6 => 0x97ac1cb9971576b396d0746a96c7ac3d9676bde995f6170295dafd7595a5e4029575775e9501a08593ed392e93676f2d92e0a5cc92b76c1d9222e770913f15cc90bdf75290af3f808f15c2b78e8a72468e6174548dbb17a38d8d8c8c8d7050208d6196138d4cfa1f8cac0e998c564a1f8c2c63ac8bd5dd3d8bbd1c568af104c38abc432d896abc1d891d8b73890870db88d9bf0887d44ae6878bfb7786ca8c4985e9baae85a5fba685618e7785096e75848e7339847d64f584515c6283eba4b283a7510f8338b34d8245fc6c81a96b4a813494a080f867438059a252800163fe7fd0a08c7fb76cb07f3218677f19460a7ee8f9c37eb1fcf27e66cd0b7e3cbcc3
  | 8, 7 => 0xafe6373aaf18598aaec60e88ae42d19aad5b52d7ad59fbe6ad2b887fac905a35ac6a2aeaac0707d9ac03c689abd1ae2fabb93d63aba80171ab8343f3ab24231eaa179779a9dcb0daa9a9ef92a87d0737a873edcca854886da8249728a7d6ccb2a7b45779a787170ba707e295a6c36e48a6762c30a637c91aa5e1048ba595d4a4a58c2264a4df6420a4c972f6a4bc5e18a493f4f9a408e3d7a34944c9a31aba40a250b03aa1f93924a11191f4a0879d3a9fe86e8d9fabd1cf9f665d639f0c4dd99e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9d1ccf2c9c2db8489be8037b9af4a6149a6fb1559a24df759a1f044199e605dd99b0d3c299601a5b980b9786
  | 8, 8 => 0xc7b2b977c78ef939c6b13515c6961c3bc666052ec665ab70c5b466f5c5abd254c56e85b2c541960cc4fea445c4724e40c401c7bcc3fbbc62c3c94e1ec35c2706c31a71ffc2838668c267a10bc1c961a3c1a17268c18d666cc188a4c0c13ca045bf932072bf604b5fbf203be4bf043721beaa9bedbe46a967be447e4cbe137c31bde04f65bda79e73bd29a123bc493651bbec2fc5bbe65413bb73ec4ebac7e909ba9d028bba6412eaba5dd02cba304ae5ba193071ba0fad65b94a71c2b91526ddb8fca74cb89f86c5b893fc46b7304f88b6b87180b6074455b5f3d32ab4bc9425b3f98d29b398956eb359fd8cb2fefee4b2f317fab1c03c6db12b8a76b0ba412e
  | 8, 9 => 0xe10884fde0ad28e6e079795be052c65fe02ff8c6dfdc66f4df752a01df14aed6ddcd7784dd4e61d9dcdb46dbdccf8335dcae7700dbe4cf51dbadbba2db8f2f5ddb8df0b5db22e5a3dadfddefdac79d07da3e4308d9ce1a0cd94d664ed8a178c2d8a058a1d85dc771d70629ebd6d9413cd6d774dfd6069045d5a17579d58cc4afd56e1b5dd53e2f9dd4faffb6d4950c5cd2ef6187d2ef3c3dd2cc32a8d292fa8ed20732cdd0a58c92d0a04b2cd0198869cf2bfc21cf2a06eacf1e1ca8ce88a557cdf784aecd221a8ccd12eb77cd087d4bccf611f9ccb1442eccaea0ebcbf8a2e1cbf453a8cbc2a3a1cb4cccc0cb1b126ccaff024acacc134fc9544dabc88e04d1
  | 8, 10 => 0xfb7f6cb6fa8ae9a3fa551912fa15893bf98822def98187cef9305a69f7a2ccccf6ba45b7f6b1a46cf65a6128f5fca222f589f083f50052a3f4d53b27f4873ac1f3f7ad9df3e99500f3481209f2d2750bf284aa95f2721ab8f2355aabf1c13b9ff1b3c92ff110d2ecf0fa02bdf0cb414af0ca0198f0c94cbfefa22a00ef56e089ed4cb68ced407379eb693e5beb5d2db6e9ece1f0e9c11186e9b49d18e98d012ee955a311e945017fe90c618ae8518078e79942e3e7919837e7484ecae71ca81ee6c5ad87e682d354e646e807e5b9d19ce5427ecae4f1973be48cb912e48b24f7e39c45fae2b31bb3e2a438f4e2699555e24d3f82e1daa23be1b418c1e18cd7c5
  | 8, 11 => 0xff4ee851ff42f187fe9888c1fe2600bafdcbb131fdae81a5fcd07d12fc481500fbfa4a8afbb07c3ffba4bd59fb97cd91fb8c9ad2
  | 9, 0 => 0xfbb07c3ff98822decd087d4bbe137c31b2f317faac905a35aa179779a31aba409222e7707b9511f56992b6f75c4f4d0e586cdc5d475dbbe83f2081f1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x28840900a50412000010820000000005282090036081202
  | 6, 0 => 0x242020000000400000008000a10000000006003004000005080000841014a0824000000000c004208000012100000822000000000c00090808008410100000006000000040005080000c1101000000000000000400420800000e1000000c200000000000000001800000010000000600304404002088000000001
  | 6, 1 => 0x1c20000018404000708000012100000000000001840400420808000e1000008020200300400002088000041100000000000000000000030808000e100a2102402001004040000000800841010018020188314809282090000041100000822000010040400050808000000100000006d8204809282090000000001
  | 6, 2 => 0x100405b04090100084100000000060000000d28209000008410100180200000000000005080250412000010820200020411b040901000000016c102404000000040004082000411000000000000048404000000080006101000202020000000f1062901000121010000000200000000000000000000000
  | 6, 3 => 0x1082020000000c00600800000e1010000000200028400004208080000001000102080003840000420800001210100080202000000000003080800411000008020200020411282090000008104000000000000000400000001008420100102202d82048080042080800c110100024202000184040000000800c0100
  | 6, 4 => 0x60000000400000008000e10100000007883148080042080000411000000000000210400000000180012100000000020000000c00070800000000000080202d82048080000000a504120000082200000284040040881210802000000c200000084040009080a50412000000c20000048404000508080008104
  | 6, 5 => 0x14202000000000009080000121000000c202003044040000000a50412000000000600018401b040901000081040000c200000284040001080000021004a082400000000052820900000000010000c200000000040000001800841010001c202941048000000000800000010000000600000000000000000000000
  | 6, 6 => 0x4a08240000000006884090080000003001082020000000000000008000e10100000000000000040008880360812020000000294104800000508000000000000000020004840400000008000e1010000000600000005b0409010000000100024200003044040020880000c0100
  | 7, 0 => 0xc202000284000000002000841010001c20200008400002008080000000000822000000000400000000001210200000002000404040003080000000020001c2040004040400000008000000100000002000000100000000800061000000c200000000040040881000121000000000800008400000000100000000
  | 7, 1 => 0x822000002840000000000001210000000002d82048080000002000121000001c204000000080007080000000020000000000028408000000000000002000000020005840800050808000e102000242040004840400000000000810400014202000484040000002000000010002a20400300400000000000000000
  | 7, 2 => 0x14202000204100001080800c110100000008000000040000000000c110100000000000000000009080800000040000c200000000040000000000000030000000200000008000888000000004000000080000000000050808004110000000000002104000005080000000000000000800040404000000200080100
  | 7, 3 => 0x20000000000050800000000400014202000384000060080000c110100000008000384040000002000000000000000000000010000708000000000000000000000000000000000000000000024200000384040060880800000010000000200000004000000080084101000000080000000400000018000e100
  | 7, 4 => 0x400414408000b081000811020001420400000008000000100000000000000020001840400030808010510200000008000284000000002000000020002420000000010000000000000001000000040000000400000000000000000000006000484040003080000021010018220200000004000000080081102
  | 7, 5 => 0xc2020000000000000010000000200000004000384040040881000c11010008220000000008000908000000001000000040002840400000018000000000000002000000040062881000021000010220400000000000000200000001000000080004840800050800000a1000000420200028404000308080000001
  | 7, 6 => 0x14204000000080000000000841000001c2000000000800000020000e102000000020000000000208800000a101000242040005840800000000001210000000002000284080000000800411000020a204000000100000000800000000001c200000000080009081000c11010000c20000000004000508080000000
  | 7, 7 => 0x8000000000003080000000000001020800000004000708100010101000000040000000400208800000000400000002000000000000001000121000002020200000000000000080000000000000040002840000070808000000100000004000000000000000800000010000000000000004000508100000000
  | 7, 8 => 0x822000000000400000000000e10000020202000384040042080000c1101000000040000000c00000000000000000000004000000100060880800000020000c20200018400000000080040101000000020000840400000010001610200000000003044040000001000000040010220400000004000908080012101
  | 7, 9 => 0x2c204001044000082881000841010000000200000004000000080080104000802020000000000000000000e1010001020800000004000b081000000010001c20000038400000000200012100000000020004840400090808001210200000008000000080005080b608120200000000000000000000000800c1101
  | 7, 10 => 0x8000000000007080000000000001420400028408000708080000001000000020000001000200808010510200000004000000040020880000161020002c204000000000001080800c1101000042020003840000000008000000100000002000184000000000800811020002c20400038404000000100006101
  | 7, 11 => 0xc20000000004000000000000000000000080003840000000008000e10000000000000384080005081000411000000000000008400000000200012100000142020000000400000008000a101000000000002840400828810000000100000000000000000000000000000010002420400210400000000200012100
  | 7, 12 => 0x4840400030800000a1010000c202000000080003080000000010000000200000010000308000002100000000020000000c0042080800101010001c200000444000000000800000000000c202000000040000000000000040000420200000000000000000000001000000000002840800050800000a100
  | 7, 13 => 0xc2000000000000000000000000000000004000284000000000800000040018020000000008008288100000000000000000003840000050800000000200000000000000000000001000000020001c2020004840400000000000a10200000000000184000020880000c11010000c20000000004000000200000004
  | 7, 14 => 0x20a2040000000800608808001210000000000000000000000000000811020001c2040000000400000020000000000182202000584080005080000101010000000400204408000000200041100c418a404000184000000001000c110100000002000000000000002000c11010001420200000004000000000000000
  | 7, 15 => 0x24200000384000009080000000040000000800000000004208080012100000142000000001000000008001210000000000000000040000000000121020002420000000004000000000000000000000080041440800420800000e10100000000000000040007080800000000000000800304404002088000041100
  | 7, 16 => 0x2000000000000000800411000002420200000000004208080000000000242000000840400000000000210000000008000000000000000000000010000000800000004000708000081101000000000000000400050800001210200000002000000000003080000000040000000000038400000000200000000
  | 7, 17 => 0x420200210400000000200000001000000020000000400000020000a102000000020030440400208800000e1020001c20000018404000508080006101000142020000000000000020000000000000008000000100000002000000000000c20000000010000708080012100001082000000000000000008000a100
  | 7, 18 => 0x200000008000000100010101000000000003840000608808000a10000014202000000000003080800000010000c202000000080000002000000010001c20200000004000000180000002000000020000000000000008000000200000002002044080000000000061010001c20000000010004208080000001
  | 7, 19 => 0x18220200054408000808080000002001822020000000000000008000000200000008000000080040881000000020000000200000000000708100000002000000000000000c000708100000000000242000010440000000020000a1020000000200000010000000100000002000242040000001000420808000e102
  | 7, 20 => 0x102204000000040005080000121010001c2000000000000090808000e100000242040004840000000008000a1000000000000028408000000080000000000822000000000000000008000000000024200000000040082881000000000001c200000000100000000000000000001c20400000004000000100006101
  | 7, 21 => 0x20000001000000008001210200080202000384040007080800c110100182202000000040001080800000040000000000048404000000100000000000000020000000000000000000e10000000000000000040000000800000000001c200000000040008080800121010000c20000204408000000000010101
  | 7, 22 => 0x8004088100081102000822000001840000828810000000400000002000284040000001000061010010820200000000000000200006101000000080000000800000000000a1020000c200000000040040881000000010020a204000584080020880000021000000000000000000002088000012102
  | 7, 23 => 0x80004840000628810001210200000002001044000082881000121020000c202000000000000000800000000000000400414408000000100016102000000080000001000000000000000000102204000000000009080800000000001c200000000100007080800061010010220400304404000000100000001
  | 7, 24 => 0x242000004840800050800000a102000000080003840000000000000a1020001c20000000000000000080006101000000000010040400200808000a10000000004000484080040880800000000000000800000004000000080000000000000020010440000000008000a102000000020000000000000020000e102
  | 7, 25 => 0x80000001000000010000000300024202000284000000000000000000001c2040003840800050800000000100024200000000100000000800c0100000142000000000c0000000000000040001420000048404000308000000000000000000000000c0000000000000010001420000000004000808080000002
  | 7, 26 => 0x142000003840000000010000e1010000420000028400000000000000001000000000000000000090810000000000000002004144080000000800c1101000000000030440400608808000000000000000000284000000001000000010000c202000000080000001000000000000000400000010000308080000002
  | 7, 27 => 0x2c204000000040000000001051020008220000028408000000100000002000242020000000400090800000e101001822020000001000000008000610000000002000184040000000800000010000c2000000001000030808000000100000000000384040000002000000020000000800058408000000000000000
  | 7, 28 => 0x40002840000000025108120100000000001044000000001800411000001c20000018404002088000000002000242000010440000000008000000400000000004144080042080800c5102000242040005840800000000000000200000002000000000000000000000014a08240000038404000308000000004
  | 7, 29 => 0x60003840000080808000000200014204000384000020880000061000000c2020003840000608808000000100000000001004040001080800000020000000200000000000000000000000000000020001840400000010000210000000000002044080000002000411000002420200000004004208000105102
  | 7, 30 => 0x1420200038400000000000000001000000040000000400010808000000100000008000484000000000000121010000c200000000100005080800021010000000200000000000000200000000000000020000000800000008008410000000000000484080007080000c01000001c2000000000800000000000a100
  | 7, 31 => 0x1420200000004000308000000000000000000000000800090808000e1000000000800028404000908000000000000000080000000800000000000000200000008000000000000002000000040002c20400104400000908000010101000000020000000400000000000e1000000000000000000000000200002100
  | 7, 32 => 0x24202000000080000000800000000000000200104400000000080000001001822020004840400088800000000000000000000000100003080800000040000000400038408000908080000001000000020000000800600800000e10100024202000404040007080000c11010000000000000000006088080012101
  | 7, 33 => 0xc000000000000004000000000000000400000000000610100024200000000000000002000c1101000000000030440400000000000e1000000000200104400000000100000001001082000003840800000008000000100000000004144080000000000000030002c20400000010000508080012100
  | 7, 34 => 0x1c202000000040000000000000010001420400038404000808080000001000000000021040400208800000000200000008000184040000000000061010001c20000048400000000000000000000000040002840800000000000000100100208000000040000000000000040000000200028400000000200015102
  | 7, 35 => 0x82200000384040005080000000010010820000000008000000000000004000142020030040000408810000000100000002000000000009080800411000000c200000000000005080000061000001c2020000000800000008000000000024202000000000001080800000010001c20000000010008288100000000
  | 7, 36 => 0x48408000b081000000010000c202000000080000000000841010000c202000000040000000800000010000000000038400002008080000002000000040000000000000008000a1010001c202000000040000000000000020000000000000008000000200000004
  | 8, 0 => 0x800000000000000200000000000384080005081000000000000000400000000000000000000004000000040030440400000008000000100000000000000040000000001051020000000000104400000000200000001000000040000000400000000000e1010020a20400000008000308100006100
  | 8, 1 => 0x2000000000003080800000010000000800000000000000080000002000202020000000400000010000e102000000000000000000000000000000100082200000584080000000000000010001c2020000000000000008000a10000000002000000000000001000000010000000400000004002a08100000001
  | 8, 2 => 0x80000000000000008008110200000000000000040000001000000010002c2040000000000000008000000100000000000000040000001000000000000000800000004002a0810000a100000000020000000800000000001210000000004000000040007080000000020002420200000000000000000000004
  | 8, 3 => 0x4000000000007080000000030000000200000008000000080012101000000020000000000000000000000000000000000484080000001000061020000000200000010000808080000000000000020000001000000000000000000000002001044000060880800000000000000200018404000000000000002
  | 8, 4 => 0x400000008000000100000000000000020000000800080808000000400000008000000000000000000411000000000200000004000000000000000000000040000000000000010000000100000004000000080000000800c11010000000200000010000000000000002000000020004840800000008000e102
  | 8, 5 => 0x800000020000000000000008000808080000000000000020000001000000008000000000000004000000000000000800000010000000200000000000000200000001000000080000000400000010000000000000002000000080000000800000010001c20000048404000000100012100
  | 8, 6 => 0x4000000040009081000000040000000800000000000000080002101000000020000000000828810000000000000000002044040000000000000000000000400000000000000080000002000000020000000800000000000000200000002000000040040881000000010000000000038408000000080000000
  | 8, 7 => 0x10000000080000004000000080002840800828810000000200000008000084040000000000000000001c2040001840400000000000000100000004000000000000002000000040000c2020002840000000000000000100000000000184080000000800000010010220400000000000000100000000
  | 8, 8 => 0x80000001000000020000000000000008000908100000002000202020000001000000018000000200000002000000080000001000061020001420000000010000000200000001000000000000001000000010000a10100000004002044080042080000000000000000200000000000000080000002
  | 8, 9 => 0x102204000000000000001000000000000000400000000000000000000004000142040000840400000010000000400000008000000000001081000000040000000400048404000000080015102000000020000000800000010000210200024202000000080000001000000040000000000000004000708100000000
  | 8, 10 => 0x800000000000000200104400000108000000002000000000000000400000010000000100000002000484080000000800000000000000200000000000000100000002000000080002840400000008000000000000000000000080000001000000000000000000000000000508100105102
  | 8, 11 => 0x2000000000000001000000020000000200058408000000080000002000a82040002840400000010000000000000002000000000007080000541020010220400048404000000080000002000000000000001000000000000e10100000002000184000042080800000010000000400008404000000200000001
  | 8, 12 => 0x1840400000008000000200000002000000000000002000000000000000000000008000000100000001000000020000000000030800000000400000008000284040000000800000020002420400414408000b081000000020000000000000004000108000000000
  | 8, 13 => 0x18220200008400000000100000000000000040000001000000008000000100000008000000080000000800000010000000200018404000000100000001000042040041440800000008000000100000004000000040000000800000030000000400000008000000200000002000000000004840000000010000e101
  | 8, 14 => 0x40000000000000000000000000020202000000000000000000000020000000200008404000000100105102000000020000000400000000000000100000000000000000000001000121010001c200000000000000000800541020000c200000000100000000000000000001c20200040404000000000012100
  | 8, 15 => 0xc200000000080000001000000010000000400000004000000100000000000000020000000400050810000000100000000003044040000002000000010000000200028404000000000012101000000000005840800010810000000200014202000000000000000800000000000000000000008000000080000000
  | 8, 16 => 0xa8204000000040003080000000000000000800018408000000200000004001822020000000000000008000000000000000000000040001080000000040000000000000008000000100000000000000000000000400000000000000200000004000000040000002000000000000000400000008000000000012100
  | 8, 17 => 0x200000000000000080000002000000000003840400000010001210000000002000000040000000800000000001c2040000000800000000000000100000002000000080000000800161020001c2040000000000000008000000400000002000000040000001000000000000000400018408000000000000002
  | 8, 18 => 0x1c20200000000000000100000003000000040004840000000008000000200000004000284000000000000000000001420400000000000000080000004000000040000000800000008000000100000004000000040000000000000010000000200000008000108100000004000000040000000800000000000e101
  | 8, 19 => 0xa8204000000040000000000121020000000800000010000000100000000000000020000000400050800000000200004202000000080040881000c510200000004000184040000000800000020000c204000000080040881000000020000c200000000100000001000000020000000200000004000000080000002
  | 8, 20 => 0x14202000000040000000800000000000000000000000000000200000004000000000030440400000020004110000000004000084040000000800c1101000000040000000400000000000a1020000000000058408000000000000000000000080004840800000010000a1010000000000008408000000200000002
  | 8, 21 => 0x2c20400000004000000200000001000000020000000400000020000000400000008000284080000002000000000001420000000004000000100041100000000040000000400000008000210200000004000000080000000800000010000000000000008000000000000000000000020000000400000008000e100
  | 8, 22 => 0x100000008000000000000000800000010000c20200000004000108000000000000000020000000800000010000e100
  | 9, 0 => 0x2000000040000000800000010000000400000000000000080000002000000040000000800000000000000000000004000000000000000800000010000000000000000000000100000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 402 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 402 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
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
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1570 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1568 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1570 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))))) (range_split (range_split (range_split (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))))) (range_split (range_split (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264))) (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360)))) (range_split (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456))) (range_split (range_split z7_1472 (range_split z7_1488 z7_1504)) (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)))))))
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
private theorem z8_752 : ∀ i, 752 ≤ i → i < 758 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 752 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 758 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split z8_720 (range_split z8_736 z8_752))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 45 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 45 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920784856706035172422000312320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100277__k11_aux

theorem PEqualNP.Outside.V_meta_100277__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920784856706035172422000312320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920784856706035172422000312320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100277__k11_aux.upper, PEqualNP.Outside.V_meta_100277__k11_aux.lower⟩
