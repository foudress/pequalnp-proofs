import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110832__k11_aux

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

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xecc0ecc000000000ecc0ecc000000000ecc0ecc000000000ecc0ecc000000000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xaaa0aaa0aa00aa00a000a00000000000aaa0aaa0aa00aa00a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffa0a0ffff0000f0f0000000000000ffffa0a0ffff0000f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcf0ecc000000000fcf0ecc000000000fcf0ecc000000000fcf0ecc000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xeee0eee0aa00aa00ecc0ecc000000000eee0eee0aa00aa00ecc0ecc000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffe0e0ffff0000f0f0c0c000000000ffffe0e0ffff0000f0f0c0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaaa0ffffaa00f0f0a00000000000ffffaaa0ffffaa00f0f0a00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffccc0ffff0000fcf0ccc000000000ffffccc0ffff0000fcf0ccc000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffeee0ffffaa00fcf0ecc000000000ffffeee0ffffaa00fcf0ecc000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_47
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (10, 42), (11, 43), (13, 45), (14, 46), (15, 47), (34, 38), (34, 42), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46)]
def r1sG : List Nat := [6, 7, 10, 11, 13, 14, 15, 34, 34, 35, 35, 36, 37, 37, 40, 41, 41, 44, 44]
def r2sG : List Nat := [38, 39, 42, 43, 45, 46, 47, 38, 42, 39, 43, 38, 39, 45, 42, 43, 45, 45, 46]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40832944908838, 45230924310058]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80f80f98e1cc03f79b65a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffcaf9cebce6ff7bb65a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_109
def pairsG : List (Nat × Nat) := [(9, 73), (13, 45), (13, 77), (37, 45), (37, 101), (41, 45), (41, 105), (44, 45), (65, 73), (69, 77), (69, 101), (72, 73), (76, 77), (97, 101), (97, 105), (100, 101), (104, 105), (108, 109)]
def r1sG : List Nat := [9, 13, 13, 37, 37, 41, 41, 44, 65, 69, 69, 72, 76, 97, 97, 100, 104, 108]
def r2sG : List Nat := [73, 45, 77, 45, 101, 45, 105, 45, 73, 77, 101, 73, 77, 101, 105, 101, 105, 109]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [75922764279113]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf35b571b
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc00000003030000030300000303000003030cc000000cc000000cc000000cc03030000000000000303000000000888800008888000088880000888b333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e2969ec639e809819dffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93eab6bed6fbea4bafffffff55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (36, 52), (37, 53), (37, 101), (48, 52), (48, 112), (49, 53), (49, 113), (64, 80), (65, 81), (68, 84), (69, 85), (69, 101), (96, 112), (97, 101), (97, 113), (100, 101), (100, 116)]
def r1sG : List Nat := [16, 17, 20, 20, 21, 21, 36, 37, 37, 48, 48, 49, 49, 64, 65, 68, 69, 69, 96, 97, 97, 100, 100]
def r2sG : List Nat := [80, 81, 52, 84, 53, 85, 52, 53, 101, 52, 112, 53, 113, 80, 81, 84, 85, 101, 112, 101, 113, 101, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [75957124019280, 40773288808500]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb51b061
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc0000000300030003000300030003000300030cc000000cc000000cc000000cc00030003000000000003000300000000088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fe06381fc003c7f800700dacd97fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0fea6b8bfcabfdffa82f51dacd97ff52b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 36, 52)] (by decide +kernel) (by decide +kernel) low_47

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 73), (10, 42), (11, 43), (11, 75), (13, 45), (13, 77), (14, 46), (15, 47), (15, 79), (34, 38), (34, 42), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 101), (40, 42), (41, 43), (41, 45), (41, 105), (44, 45), (44, 46), (65, 73), (67, 75), (69, 77), (69, 101), (70, 102), (71, 79), (71, 103), (72, 73), (74, 75), (74, 106), (76, 77), (78, 79), (78, 110), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107), (100, 101), (100, 102), (104, 105), (104, 106), (108, 109), (108, 110)]
def r1sG : List Nat := [6, 7, 9, 10, 11, 11, 13, 13, 14, 15, 15, 34, 34, 35, 35, 36, 37, 37, 37, 40, 41, 41, 41, 44, 44, 65, 67, 69, 69, 70, 71, 71, 72, 74, 74, 76, 78, 78, 97, 97, 98, 98, 99, 99, 100, 100, 104, 104, 108, 108]
def r2sG : List Nat := [38, 39, 73, 42, 43, 75, 45, 77, 46, 47, 79, 38, 42, 39, 43, 38, 39, 45, 101, 42, 43, 45, 105, 45, 46, 73, 75, 77, 101, 102, 79, 103, 73, 75, 106, 77, 79, 110, 101, 105, 102, 106, 103, 107, 101, 102, 105, 106, 109, 110]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [40832944908838, 78130377469257, 108917271635498]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xb00286746bd497412c92a7901a971b4c12cbb948
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff0f0f00000f0f00000f0f00000f0fffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f0000000000000f0f000000000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0x555500005555000055550000555500000000ffff000000000000fffff0f00000f0f00000f0f00000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5482a064821906582170654216065432106
  | 7, 0, 0 => 0x5482106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff03f81fe00ccfc70678783cfff0007ffe003c03f01f807fccc000061e00000f36e4007f3b0330379dd9bdbfffffe000000
  | 0, 1 => 0x3f33f21889909000fff8001fff3038f98787c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd502c016a00cca870658503cfff92c7ffed6fcabf4ffa57fccd582c69ead0eaf36e519ff3b5736f7bdd9bdbfffffe4404a4
  | 0, 1 => 0x2a324210899090006d380012933578f9a7afc3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbfea0fb9
  | 6, 0 => 0xb1606fc2a3f1d6578166842f277dd4930e741013
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x269
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00cc00cc00cc00cc, 36, 38)] (by decide +kernel) (by decide +kernel) low_117

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 37, 45)] (by decide +kernel) (by decide +kernel) low_117

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (10, 42), (14, 46), (16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 38), (34, 42), (36, 38), (36, 52), (40, 42), (44, 46), (44, 60), (48, 52), (48, 112), (50, 54), (50, 58), (50, 114), (56, 58), (56, 60), (56, 120), (64, 80), (66, 82), (68, 84), (70, 86), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (78, 94), (78, 110), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124)]
def r1sG : List Nat := [6, 10, 14, 16, 18, 20, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 34, 34, 36, 36, 40, 44, 44, 48, 48, 50, 50, 50, 56, 56, 56, 64, 66, 68, 70, 70, 72, 74, 74, 76, 78, 78, 96, 98, 98, 98, 100, 100, 104, 104, 108, 108]
def r2sG : List Nat := [38, 42, 46, 80, 82, 52, 84, 54, 86, 88, 58, 90, 60, 92, 62, 94, 38, 42, 38, 52, 42, 46, 60, 52, 112, 54, 58, 114, 58, 60, 120, 80, 82, 84, 86, 102, 88, 90, 106, 92, 94, 110, 112, 102, 106, 114, 102, 116, 106, 120, 110, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [55440380799526, 118877415952436]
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
  | 0, 0 => 0xffc007fff0000000007f80fff8f03f07070fe06cc38e006cf1e503b6d0e03cd97fffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe487fff54a7aa5b7ffc8fff8f13f07472fe06ccb8e22edf1e557b6d1e37cd97fffffc900ab58
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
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

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 73), (10, 42), (11, 43), (11, 75), (13, 45), (13, 77), (14, 46), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 38), (34, 42), (35, 39), (35, 43), (36, 38), (36, 52), (37, 39), (37, 45), (37, 53), (37, 101), (40, 42), (41, 43), (41, 45), (41, 105), (44, 45), (44, 46), (44, 60), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 80), (65, 73), (65, 81), (66, 82), (67, 75), (67, 83), (68, 84), (69, 77), (69, 85), (69, 101), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 73), (72, 88), (74, 75), (74, 90), (74, 106), (76, 77), (76, 92), (78, 79), (78, 94), (78, 110), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 102), (100, 116), (104, 105), (104, 106), (104, 120), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [6, 7, 9, 10, 11, 11, 13, 13, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 36, 37, 37, 37, 37, 40, 41, 41, 41, 44, 44, 44, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 67, 67, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 74, 74, 74, 76, 76, 78, 78, 78, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 104, 104, 104, 108, 108, 108]
def r2sG : List Nat := [38, 39, 73, 42, 43, 75, 45, 77, 46, 47, 79, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 38, 42, 39, 43, 38, 52, 39, 45, 53, 101, 42, 43, 45, 105, 45, 46, 60, 52, 112, 53, 113, 54, 58, 114, 55, 59, 115, 58, 60, 120, 59, 61, 121, 80, 73, 81, 82, 75, 83, 84, 77, 85, 101, 86, 102, 79, 87, 103, 73, 88, 75, 90, 106, 77, 92, 79, 94, 110, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115, 101, 102, 116, 105, 106, 120, 109, 110, 124]
def mpG : Nat := 0x3ffffffffffffffffffffffffffff
def pool6G : List Nat := [40901933279782, 78199096945993, 118881710919732, 106898068419664, 78199327969353, 119053511894629, 40927601763885, 62891829831210, 55440397118246, 118967962587188, 40987396427877, 40901932821030, 40816272034093, 62805934155306, 77060930614608, 40833214198822, 56209433110058]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 112
  | 7 => 835
  | 8 => 727
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x5992b7f14cda3c3f
  | 6, 0 => 0x9a9cb29f995ed58c9950a90197cb70a08fe9b47d8de436ed8b72df2388055054869ef3628436233a8413ea0f817f5a607dcabdeb7b7073f179aace6179735e89784ea7967611221673b6d81c738c7f3b708b1284700d7b216d24db0c6a9fbd8f6a7c5df8604b86fc5f4afffc5e0cd01e5df13d025be667b0599ba1d6591270ca572ef3c752eb812a4a219f0049cbcec448714e22478b0a2745d539ca41b6d7b940b7b24d386e5ce636a0c49c3202cc1b30f7bceb30d6b87e2c0753bf2ac262892a314cf6296bc30b2868188f20db29821f6bbbaf19218dad17f6bf5a148be458145bde7d0dc5911a0a74f6a70788156a03875c5b02bb5ad200956d5200123513
  | 6, 1 => 0xfcb6caa7f4155b45f3962dbaf1f034acf0cad6b6f0895f08efe22d91ee28d096ecf5bfb8eb52050fe789c95ee398693ae23d559ce1b43b4de199c325df4548b4dd1a0351d9b0febcd8b1a89dd75b2d07d1fb96add1632190d12d4ba0d0707ee6cdd2ce20cd443f56cbab55e9c58aa381c5435591c405e489c3c333fdc001035dbc3b499bb96108cfb76c9b45b7639a6fb5817e4bb481adc6b1c02771b0bcf74fadf4fb33adab2855ad1398d2a86e2489a483ec52a3da7d749f75b6159c17201c
  | 7, 0 => 0x124dbd3f122f385d12267b1d11a581a210cb24df10c2f505107bd7e2106f59aa10516370103489f20eb4685e0e41ea2f0e150fb00cebf57e0cd582ae0cd142340cb49cd00c902a490c51f0e90c49e7480c18f2de0bfa5d7b0bda75390bc281650b7737ce0b37ca880b1c73410a6e173a0a5a52d60a43a2c80a40403c0a3ba75e0a35e04f098f4acd0986335a0975d7d209380fd4092e377c090d595f090bc32608d25643082dc8af080ed28007b3f6a507778738076ca8b50752c675070c7cda0706b2c40693111505fb3df205f4b6be0562d82e04c274a20481648f043c606d03b66013037872b202d6b59702c71297028072e900e34541008cadbf0072b2ac
  | 7, 1 => 0x248359c32434e1ee23f4142323dab2aa23daaaca235fd2db2356b2fa233bb58923283cb822ee679722e00f7c22b3a1fa22290fc920d44a1520ae5540208cfc252083e3fc205b4efb2014f6c61fb56d7a1f5c86281f53d4e01ed3e9f51ed15e401e502afe1e14bd7d1df8bd821d48f2521cf51ab41cbc460c1cadccc41c1b4f211bf5e1041b61b3471aa030a61a8ed1bd1a7a4d401a5d32e51a44a1e419dea58d19a37236198ad6421931313f192eba3e18c6294d18485866183573b7179f56e0175808f01720c0661710308216ac241d166030cc165248d915ff762c15e1007b15b8cb9614e9bf2214a271321451c20913ffcb9c13d3d143137d159a12a98643
  | 7, 2 => 0x35dbc0e435a094a83575812334dbcbf634495f3b3407c4b833a2557d328181fc327afdbf31df4bba31cb1f3230fc9c9530f6cd0c30e893b330c187483056d5992ff423bb2fce003c2fa440a72f8501c02f65f83c2f0f61bb2edc79862ea2529b2e2d98992df7d7e62d62ead42d0bae422cc663a72c6d3d172c1954252bd5c8612bbf38c12bba257a2bb16ccb2b6bd6b12a9d29d62a9d14172a994cca2a8b648829e3487529cea10f29872c71297d8cc329689b0729118cb728e7344628727a442822d25f27daf6192799272d274785bf274327e326c4706526bde4b62690bff9267858ab2634f4c42604191425c807b9258e4f99254d36b0250a137524a7126b
  | 7, 3 => 0x4974c047496638ed492d7257491384b748eba98648d1af4748471d1647f3d63b47c2e0ae47a7ff08463a4cde45dc931d45d8cf74452fd3f844f1f74244a83e8944a775204474265b446036eb444ea30f44376a154365acc6434e2aa4428bfec1427f1bbf424f6c8141af5a81417fc094416478b34128b85840f22e6a4062af3140383abf3f61959f3f0ca2f23e87621b3e7a741d3dbcd7213dab0aa53d6446dd3c58ab683c2e3a943c1464d73bb7bdcc3b7a93693b56b80b3ad361f23a292a3239b52a9d399d3ed8396b9b11395d73d2390fcfdc390150a3386bca8c37e6f419372418d336c2c61036b585e236ae2358366f70bd3652973f364a855436231559
  | 7, 4 => 0x5bf9ce315bc3d2cd5bc1c96e5b73dee65b72c7095b5bdba75b2f385c5b21f82e5b0e71645a9d9cf05a5319465a25d20559df87b459df749a59cbb91359b96e77595931ac593f69f958990b0c57903a02577cac4656fee7b256be6d8f56b3e7e0567d76b855e5b3735566d9d955662b08554d3e56549c90a6545a9bac5410e65d53fe5022533d8a4952bede435283bea7527949cb51f3d5ae5143c95d50d8638350ba1ff550833f63500371b34f9572af4edfaee24eddeff44e5aeb3a4e3b135b4dec75334dac8f334cf52f104cdeec904c83a5fa4c30b8a94bdc2bbb4bd3059c4bbd02394b2528804b0369744add0e754ab5ff314aa167104a6df7934982a83a
  | 7, 5 => 0x70d40c7e708c04e07063380a705096566eb8d1a76e15f8696e1219f96def1a866dd8fdd66dc9ac696d82a8a26d6e40fc6cf2899a6cba44456c8a5b1b6bdbbe3f6bcc5de36bc734426ba53ddb6b91a0936b34f9f16af397156937a9b768e44eaa6884795d686eb7e9682c2ebb67ed2e8267828600673ef01566bb576e6627726265fb578f65c90ccd65a550f96522b22b64e4a61b642b931f6412c20e63d279b563a10d9563794d0762f358f962d1bbfe6289c89c6261d50e61dffa8f6198a0b66130fc4b6105ed1760ad96c660876a4b603392ad5fe8db155ef28c9d5e0501665de5ef405d7c42285cd8755f5c9bc5635c8581a55c2e1e3b5c13b8715c09abb4
  | 7, 6 => 0x868e905286815118860a47fc85c77d6f85bd93b885af16cb857af38a85325e86851b1d078505c93884a6760584554d618406884283fc51d983d55b4e8395fa12833e132282af60f1819bc4298191f8fd8094519480761e007f98ff3b7f7740317edf79a77ebd748f7eb5b3787e938a6b7e61588b7e5bbcb07e36fe467e36f1407e0913087cf4007c7bf6f8de7be8f14c7b5f54757b2246947b205a2c7ae5581c7a3be3f47994591678975718786ac26e783dceec7799965377805b8c7759e18376ed9d2676ce39f6768628ac75ae762f758401bd7567283f752281577473effc74737bce743459d673fcdb2e73e2558d73803e2a72d028f1710157bd70dfdc7e
  | 7, 7 => 0x9da4174a9d68ba619d65f69e9d1992669d0baa739c8253ef9c542b6c9c1267809beccdd89b33c62d9b0e5f319a9a9c9d9a8db0ae9a1ae87b99f0740999d39a8b995ed58c993a6305991dcefd9876011e97ad9c0c979656a296c3850396165ce1949f996d946cd41593e5cbe993abcbd1928f3749927c3e889248a43491d10b019181ceca910866ae90faa972903a52a2901e67d38df3f5888de4625f8dc0145e8da15e9c8d4c72af8d1a424e8cd964bb8cb338408c1bf0918bbd28898ba7fbe18b7232308ab5742a8a702b088a11c34589e0e4fd89c1a69789b5f8108973e9a4896d434e8891c55588895147884a06e787e64047875bae16874f099886a57798
  | 7, 8 => 0xb49679e9b48a66c7b372a86ab33107d2b2df2d80b2de4f3db2cebd69b2789a5bb1d82ae6b17be717b12d927fb0c1209bb070fc22b03607c1afe89d7eafc50867afae72acafa095e0af7c2f46af2f0684aefa95c5ae1b69bcad5428b2acf5c393acf3061cac65e7a8ac564c50ac52b293ab3cbb5daafa63baaa98bc22aa85986ba8e27163a8d2b317a872fa8ea7f529a7a761974ea75d8bfca71f529ca6971700a610798ba5ecd2b1a5b70c88a586cc79a5034202a500c3e0a4dd9dcda4690bd4a458f83ba385af78a3120dc9a2d4b0bba2d0fb92a2cdcad7a2202828a13bc272a0ad31b6a0aa04589fc3045b9fa377959ef5815a9e83c1c69e57715f9ddcb58b
  | 7, 9 => 0xc5c6048cc5ba0898c58aa381c56630fac55a2346c5321e52c519a402c506b13dc4a1cf13c49c02c2c47709d4c40fe739c3b495f9c33fdbf7c24064f1c1ef4465c1e6d52bc1a826a6c18604b2c1609695c1025677c0c99b53bf7ad17dbf74741ebedf9ff7bea80c7dbe8e421abe898476be7db39cbdbbc94abda6d551bd816734bd67066dbcb499b3bc7c18cebc346a2ebc1a0e58bc1030f8bbf7fd86bb0ba955bafeaf82baa00935b966b376b89a4bd5b8160f6db7fe05cdb7b5fe2fb7ae08a2b7abe818b78d3159b789a7bfb720f2d4b71603e4b7103733b660bfc9b6608a90b5ece8e1b5a3bbd3b590f1f0b574d8fab56d9259b55bb435b5422f97b532e75f
  | 7, 10 => 0xd69e9c4fd633f60ad5fe0f03d4fd1220d4fca1f7d4f474f5d4a27a0dd4550fcad41b7416d40d082cd3dd318fd3ce8abdd3984e2ad2fc7aced27663d3d240b5b8d1b788efd19027c3d182e795d15ac8aad1154594d0328d07d02018a0cfb91ec9cf27579bcf007eb0ce9b3c12ce973472ce7c4248ce7902e7ce6fb730ce1efd4ace0d0bd6cd9a948acd88a925cd7b9949cd679067cd5ae5fbcd443f56cd2dcdf1ccd5d24dccba9fc1ccab5ddbcc88d239cc057ca9cbedf5bbcb82671bcb7526edcb214f4fcb03894ccae03e26ca9d12e7c952a32ec945605bc8c84686c8bbf24cc871f6cbc861f688c793c55ac671ebdfc6639a98c661a852c647bb61c61e73d1
  | 7, 11 => 0xe9d2a346e9ba4ae3e95de944e8bdf12de8b96856e8975068e8555ecde83bfeede825346ae7f9ecdfe7e1bd1ee7cad107e6b42733e603d098e6036a68e5abbc3ae592816be58de700e5661d35e512fc49e4cb9d88e48d0c5be485ba91e45009ede441dd62e435a3c2e3de384ae3d9d697e36d6b55e3351cc2e2e37376e2e25028e2269ec9e1e899f6e1db59c8e1b677b2e123dac1e02ea024dfc005fcdfb0ad65defa8b5ededfcd84de50faa1ddcc43a5dda7b50cdd596074dd23eededcd42ee6dc203b73dc198727dc185a64db8b9fa6db8828b0db180e83da89dfb6da551fa4d9c529f5d92f797bd8d56b4ed7d4ee3dd75b2d07d74b9fccd72631afd6e6c563
  | 7, 12 => 0xfd94eb27fc6c8787fc6a6169fc699d43fc38c45cfbaa49f4fb7b65c8fb4c067bfb48fb2efb16da05fab63cc8faa06856f9ff19d6f9fb3edcf979d8bdf9573119f905cab7f8b68fc1f8b350f3f88a6de2f85763bff8444d2df7aedcd5f7a0f4e2f766e720f71cb87af6d70d67f59feb74f4d1d519f4a87c20f48dc47df4752f4af3e928d1f3e56980f2a5904bf26eee40f25253aef1ee5b8bf1e5d68df19ff405f1814993f0c94cbff0af8180f05a6807f0343b8ceefdf988eed4f82aeecbb1d5ee667abeee5c41c7ee0f2c2aedb1d2a7ed8889f2ec112b10ebfd0ee6eb7388ebeb6391cceb477ce2ead00ce4eab89a10eab5526beaafa8c7ea267ae4ea010cc7
  | 7, 13 => 0xffd52eb8ff27f417fec191f0
  | 8, 0 => 0x13172ba7127e08431203cd3d12034bf411f2fca411aa665d11a74fbc107bd7e21046f544100673930fd78a7a0fc3b1df0f4b63b70f3ad1d20f011b9a0ebf39420e5a47ce0e0fad290e0815b50dcb36fc0dadfa5a0dac57240d82bce40cd5cba30c995b070c96cc030c7be21b0c5d09e50c51f0e90bfe0a830ab35a530a7b81a90a6e173a0a39349c0a332f510a1fa6d609d68ccf09c00ece09b19a3509362f25090539cd08f35af208acfdab07db97c807c4f17b07778738072f7f9a0706b2c4069910f805c70dc804c063540449746d03b7b653039fa6b5029f3d0302211b0c020738450151f42a012c952501203cb5011ae94c00ddf2a300cfb35b00274461
  | 8, 1 => 0x2adb030f2a709c152a4383fa29c1469029bd37e2292cd5a028e43b1e28c7ba932770017726bb1858263c19f42629e4ba2617efd52603f20d254a64ef25050bbd24582c842406283b237cdf752356b2fa224ab55921973671210bef7d20e76f1520d44a152073dbac20413c611f6c42e51f598dcd1f1de2f31df284521dedaf2f1d48f2521d29cf891cf51ab41cca14431cb620801c92f1f71c4f9d401c429a3b1b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51a69146e19adf713198c707319056fde18d249fc188bc8eb18841622183573b71634e8be15ecdf7b15dc6f6415d172871526407d14e4c638143b447a13e03d4013b9b2991398ef50137f559c
  | 8, 2 => 0x44fac764446b0d1e42a966054273a13c4210a9cf41a5e610416b83fa4129e34b40fbaa5140bb7374404f1c0b4005044c3f6bf1183eeef4383ea9d6383e95daab3e1d5bad3dd5d1c13d6e44253cc69ad73c5a87423bef7fd43b6409d33b256fed3ac240543a93fdb63a5d6d8d3a4adc8f3a292a3239b5888339a40a08392c4c5d38e1339038b59803379bce5137839df33758d8c136c21e2336b8da2f36703f893670394336650291360b263135c8138a351f28e73517af4534f241283415ef4933af252d32f7a626322fe9df31e4095e316461b030ef0df930be63352efa42272ee480802ecb0af82e5ad0f42e4d59812dc2dfc42c1b908a2b7606152b1fd485
  | 8, 3 => 0x5d17af7e5d16d8ca5cf92bd15ccd19515c4f4d0e5c2e1e3b5c09abb45b642e405b4549cd5b104e755b0a368f5abc8ed05a659f515a3189ca59140b1a58afec95582b812f57a5d1315709eed656f6dacc56e4d51856b3b5c6554b87375531749d547a381d52f4ce4052da947052d7e4e852c743405259d3f651fdb13b51b693ab5184b1505169f3c250a4bc874fd860234f3dc68f4f23b3f54ef8d9b44eca5aec4ea4dd984db846f84c197ce34beff0934b7de2204982a83a4974c04748c49ed0488161e448729a8747fa03ff47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d466ebc01465f8381462a81b7460f7327455186bb454ab35b451c491b
  | 8, 4 => 0x73fcdb2e73f2d57473e2a59b739aba4d7238ba20722f1a6071ed8a39716e180b709f29e06ffb47d66fe72bac6fe334a96fbcfbd86efb5b9c6ecbe70b6e9f6f316e99fac66def1a866deb298d6ddf9bf86ddf391b6dd143dd6dc9ac696d7021b16c3fb0cc6c2af9786c21c35c6bdfc9916aad1ab56aa615616990f250698745fb6905f1de686b79bd67fe436467fd978d67c38335670c27f966a00faf668492776633c4bb65a3f96a6589e6d0650d0185648b31c7641f1403640b0b2163794d07632cf89862e4a8246256236e61c4ca0961aab76f619d587e61437d3a60de9ed75fe8db155f42f66a5f0070025ec4e5225e76f40d5e10b92b5df314645d220a4f
  | 8, 5 => 0x8679d8ee866a8faf866762fa863e8dca85e9baae85d3cf8785096e75848e733984554d618379858d833507758319792382912c53825ef9ea815d8ac98158cd25811449ba80bf2f298080963d80761e008059a252800163fe7fd0a08c7f4e6f717f3218677f07cb617edf79a77eb1fcf27e439ce07e29b6107dc3de7e7dbe67387c9d6db97c5139427c35fc257be06ce07b6994847b560a617b4f81ea7b0689127b0410d47ae5581c7a7d51517a72d5957a4a86af7a00961c79eac4a4796de2c778bbf1df789c2ad6781bbe88777bd8b37761408c7703944875f5044775ae762f75a33844759e0618757c98e97579939175091c44744b2fc67433b9e7741e5852
  | 8, 6 => 0xa01ea3699fdffdca9f8dc5079f7083209f665d639e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d4346a79bab54569af4a6149a24df759a1ae87b99f3538199e605dd99a889eb9980045f98a02c33988a940b9856c76d980b9786971b78fa971576b3961097e3943c37c093ef512a93bd7363924c0e4492251e76916cbbed90ca03d590bdf75290bb5efa909eb9969016997d8fac9e2b8f7e85b78f76f72b8e446f9c8e2a5d028d8d8c8c8d7d2b808d7050208ca08ee28bf8ef468b44b64e8b313f378af699a08af104c38abc432d8a59084f89e55ab8891d8b7388895147887fc3178836d176878f7c00873a781286b12f5d869920c3
  | 8, 7 => 0xb64c94f2b5f3d32ab5c96880b574d8fab3a73663b398956eb36f1e86b31d631cb2f97e81b2eae545b2840b19b270e6dfb12b8a76b0ba412eafe6373aafb0ccd5af9765d9aedf1bd4ae42d19aae13f666adeac070ade48d5aadb40031ad3efc7bacf5c393acd12ef0ac905a35ac857047ac0707d9ac03c689aba938e9ab8d39dcab623f55ab31a285aaab0016aa83b7faa8d2b317a86d7689a854886da850758ba8249728a7d6ccb2a7c9a9c0a787170ba7451c10a7325707a71f529ca707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a4219285a2dc573ea2816e63a23a47c4a22ad984a1f93924a1227608a11191f4a0580e3a
  | 8, 8 => 0xccf611f9ccaea0ebcb9ed109cb4cccc0cb0bf4d2caa8a944c9c2ec3ac95ae30ec9317ce4c92832a7c88e04d1c78ef939c74fc98cc665ab70c65c11b6c647bb61c5abd254c57e8c6bc56e85b2c4fea445c4c3a943c401c7bcc3c94e1ec397ce49c3951c46c35c2706c31a71ffc2797b39c24a4dcbc1c961a3c05ae385c01f313fbffa6377bf45b7d7bf258e37bf043721bed389eebe9151c1be46a967be3cff8dbe33af47be137c31bd343ab3bd29a123bceb6dddbcd86f7ebca76cc7bbe65413ba7e2584ba6412eaba5dd02cba193071ba0d321fb94a71c2b917cd8fb8ca3237b873dd03b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522d
  | 8, 9 => 0xe0183b01dffc3c88df80c0bcdf752a01df3590d5df333469deea97d0ded08536de2301cddd836026dd2676c2dcdb46dbdcae7700dc73032bdbfc84aadb9cc1d4db9571fcdb6181a4db17a115da67937eda3e4308da3bba91d980a4dad92f797bd8a058a1d886ad6cd8233b4ed76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5f04245d5a17579d56e1b5dd5615f69d54d50f2d4f48d21d4a43cbbd46d5c29d4029aa7d382f9b6d3360f72d3261dd9d303e22ad2ef6187d292fa8ed220727dd2093797d18f0176d0cad57cd0a04b2ccfa4cb5dcf7e006acf2bfc21cf0f4546cee4c0d7ce2f4783cdfdc547cd75390ecd3d5fe9cd12eb77
  | 8, 10 => 0xf7cc7253f7705476f6d70d67f6318ff3f5fca222f5d284e5f589f083f4e5aef1f4a87c20f43ab31cf3f7ad9df3af6996f2d80fa1f29d48ebf2301733f1b3c92ff16dda4df1585dc2f1551f9cf0c94cbfefced22eef8f5aa1ef602a22ef463ff4ef3c85c6ee5c5056edc89cd9edc22ff3ec49cb77ec02065ceb9a0147eb6e52dfe9c11186e98519f3e955a311e93f53c7e8975068e8509b6ce815afe5e7b46f4be7ab06f8e7919837e7489cb8e6dd75bfe6c9add1e6b6c017e6666fb2e646e807e5ca1755e5b9d19ce5b3348ae5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e45009ede3db6be9e2b31bb3e1daa23be145aa89e144e1cae0ad28e6e052c65f
  | 8, 11 => 0xff87ae4aff27f417ff1600c5fea82cddfe2600bafe1aa226fdcbb131fcfd74c7fc6c8787fc481500fbd7cab9fbb254fcfb8c9ad2fb7f6cb6fb615ed6fb443382fab63cc8fa3b72c5f9ebca26f83c1b70f81e769cf7e6f7f4f7e43a7d
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fe0183b01ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faac905a35aa83b7faa71f529ca11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe419d9378515d593211467593813753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa0000000000000000fff0fff0ff00ff00fff0fff0ff00ff00ffffffffffffffffff00ff00ff00ff00ffff0000ffff0000ffff0000ffff0000fff0fff0ff00ff00ff00ff00ff00ff00fffffffffffffffff0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffffffffffff55555555555555555555555555555555ffffffff00000000ffffffff00000000fffffffffffffffff000f00000000000ccccccccccccccccccccccccccccccccff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f000000000f0f0f0f000000000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 2 => 0xfcfcfcfc00000000fcfcfcfc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000ffffeeee00000000ffffeeee00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000
  | 0, 3 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00ccccccccc0c0c0c0ccccccccc0c0c0c00000ffff0000ffff0000ffff0000ffffff00ff00aa00aa00ff00ff000000000000ff00ff00ff00ff00ff00ff00ff00ffff00ff0000ff00ffff00ff0000ff00ff33333333ffffffff33333333ffffffffcccccccc88888888cccccccc00000000
  | 0, 4 => 0xff00aa00ff00aa00ff00aa00ff00aa00ee00ee00ee00ee00ee00ee00ee00ee000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffaaaaffffaaaaffffaaaaffffaaaaff00ff0000000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000
  | 0, 5 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0cccccccc80808080cccccccc80808080f00ff00ff00ff00ff00ff00ff00ff00fffff0000ffff0000f0f00000f0f00000ffff0000ffff0000f0f0000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f333333333f3f3f3f333333333f3f3f3fffffff00ffffff00ffffff00ffffff00
  | 0, 6 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fafafafaaaaaaaaafafafafaaaaaaaaaa0a0a0a000000000a0a0a0a000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffffffffffcccccccc00000000aaaaaaaa55555555aaaaaaaa55555555fff0fff000000000fff0fff000000000f000f000f000f000f000f000f000f000
  | 0, 7 => 0xffff0000ffff0000ffff000000000000ffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00fcf0fcf000000000fcf0fcf000000000fff0fff0ff00ff00f0f0f0f000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00f0f0f0f000000000000000000000000011111111555555551111111155555555
  | 0, 8 => 0xccccccccc0c0c0c0cccccccc00000000ff00ff00ff00ff00ff00ff0000000000dddddddd55555555dddddddd55555555aaa0aaa0aa00aa00aaa0aaa0aa00aa00aaaaaaaaaaaaaaaa5555555555555555ff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaa00000000aaaaaaaa00000000
  | 0, 9 => 0xcccccccc33333333cccccccc333333330f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f99999999999999999999999999999999ff00ff00ff00ff0000ff00ff00ff00ffffff5555ffff5555ffff5555ffff5555cccccccccccccccc3333333333333333030f030fffffffff030f030fffffffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 0, 10 => 0xff00ee00ff00ee00ff00ee00ff00ee00ffffffff0000000000000000ffffffffff00ff00ff00ff00f000f000f000f000eeeeeeeeaaaaaaaacccccccc00000000eeeeeeee00000000cccccccc00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00005555000055550000555500005555aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 11 => 0xffffffff00000000fffffffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0aaaaaaaaaaaaaaaaa0a0a0a000000000ffffaaaaffffaaaaff00aa00ff00aa0003030303ffffffff03030303fffffffffff0aaa0fff0aaa0fff0aaa0fff0aaa0ffaaffaa00000000ffaaffaa00000000aa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 12 => 0xfcfcfcfcccccccccfcfcfcfcccccccccc0c0c0c000000000c0c0c0c0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000ffffffffffffffffffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000
  | 0, 13 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0af00af00af00af00af00af00af00af00fffffffff0f0f0f0fffffffff0f0f0f033333333000000003333333300000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0fffffffff0f0f0f0ffffffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffffffffcccccccccccccccc
  | 0, 14 => 0x33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffaaaaffffaaaaffffaaaaffff0000ffffff00ffff0000ffffff00ffff0000ccccccccffffffffccccccccfffffffffafafafafafafafafafafafafafafafa
  | 0, 15 => 0xfffffffff000f000fffffffff000f0000f0f0f0f000000000f0f0f0f00000000ffffffaaffffffaaffffffaaffffffaa0000000000000000ffffaaaaffffaaaa55505550555055505550555055505550ccccccccccccccccccccccccffffffffcccccccc88888888cccccccc88888888fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 0 => 0xcccccccccccccccccccccccc00000000fefefefe00000000fefefefe00000000ffffffff00000000f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffffffffffff00000000ffffffff000000000000000000000000cccccccceeeeeeeecccccccceeeeeeeef0f0f0f0f0f00000f0f0f0f0f0f00000
  | 1, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc00fff0fff000000000f0f0f0f000000000ffffffffaaaaaaaaffffffffaaaaaaaacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000eeeeeeeeeeeeeeeeccccccccccccccccfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 1, 2 => 0xcccccccccccc0000cccccccccccc0000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fafafafa00000000fafafafa00000000000f000fffffffff000f000fffffffffffffffffccccccccffffffffccccccccffaaffaaffaaffaaffaaffaaffaaffaacccccccc0c0c0c0ccccccccc0c0c0c0cffccffccffccffccffccffccffccffcc
  | 1, 3 => 0xffffeeeeffffeeeeffffeeeeffffeeeef0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ff00ff00f000f000ff00ff00f000f000ffffccccffffccccffffccccffffccccffffffffff00ff00ffffffffff00ff0000000000fcfcfcfc00000000fcfcfcfca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505
  | 1, 4 => 0xff00ff00ff00ffcccccccccc00cc00cccccccccc00cc00ffffaaaaff00aa00ffffaaaaff00aa0011111111111111111111111111111111ffffaaaaffffaa00ffffaaaaffffaa00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccddddddddccccccccddddddddffffffff0f0f0f0fffffffff0f0f0f0f
  | 1, 5 => 0x30f030f030f030f030f030f030f030f5555555555555555550055005500550055555555550055005555555555005500fffffafafffffafafffffafafffffafaf0f0f0f0c0c0c0c0f0f0f0f000000000000000ff000000ff000000ff000000ffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f0f0f0f080808080f0f0f0f080808080
  | 1, 6 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffff0000555500005555fffff0f000000000fffff0f000000000ccc0ccc0cc00cc00ccc0ccc0cc00cc000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc000000000303030303030303030303030303030311111111111111113333333333333333
  | 1, 7 => 0xfffffff000000000fffffff000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ccccccccccffccffccccccccccffccff00000000000000005555555555555555fcf0fcf0cc00cc00fcf0fcf0cc00cc00fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f000f000f0f0f0f000000000ffffff0000000000ffffff0000000000
  | 1, 8 => 0xf000f000f000f0f0f0f0f0f0f0f0ff0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0a000a000f0f0f0f0a000a000f0f0f0f0c000c000f0f0f0f0c000c000ffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeefcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffc0c0ffff0000ffffc0c0ffff0000
  | 1, 9 => 0xff11ff11ff11ff11ff11ff11ff11ff11eeeeeeee00000000eeeeeeee00000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff03030303ffffffff03030303ffff0000ffff0000ffffccccffffccccfffff0f0ffff0000fffff0f0ffff000000000000000000003333333333333333cccccccccccccccc0000000000000000
  | 1, 10 => 0x55ff000055ff000055ff000055fffffafffa00000000fffafffa00000000000000000000000000000000fffffffff000f00000000000f000f0000000000000000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffc0c0c0c0ffffffffc0c0c0c0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 1, 11 => 0xccccccccfcfcfcfcccccccccfcfcfcfcff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffff0000ffffffffffff0000f0f0f0f0fffffffff0f0f0f0f0f0f0f000000000ff00ff0000000000ff00ff00fffffffff0f0f0f0ffffffff00000000
  | 1, 12 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0caaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a000000000f0f0f0f000000000f0f0f0f0ffffffff00000000ff00ff0000000000ff00ff00ff55ff55ff00ff00ff55ff5500000000cccccccc00000000ccccccccafafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 1, 13 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f0000ff00ff00aa00aa00ff00ff00aa00aaff0fff0fff0fff0f0f0f0f0f0f0f0f0fffff0000ffff0000ffff0f0fffff0f0faaafaaafaaafaaafaaafaaafaaafaaaf
  | 1, 14 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aff50ff50ff50ff50ff50ff50ff50ff50aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300cf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 1, 15 => 0x55555555555555555050505050505050ffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ccc0ccc000000000ccc0ccc000000000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcf
  | 2, 0 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffaaaaffffaaaaffffaa00ffffaa00f0f0f0f0fafafafaf0f0f0f0fafafafaccccccccffffffffccccccccccccccccfff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffaaaaffffaaaaffffaaaa0000000000000000555555550000000055555555ffffffffffffffffc0c0c0c000000000
  | 2, 1 => 0xf000f000f000f000f000f000f000f00f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffff
  | 2, 2 => 0xffffaaaaffffaaaaffffa0a0ffffa0a03333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0f33333333222222223333333322222222ccccccccccccffffccccccccccccfffff0f0f0f0a0a0a0a0f0f0f0f000000000ffc0ffc0ff00ff00ffc0ffc0ff00ff00ff0fff0fff0fff0fff0fff0fff0fff0f
  | 2, 3 => 0xffffffffffffaaaaffffffffffffaaaa0000000000ff00ff0000000000ff00ff00ee00ee00ee00ee00ee00ee00ee00ee0f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000000000333333330000000033333333aaaaaaaaaaaaaaaaaaaaaaaaffffffffeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa
  | 2, 4 => 0x550055005500550055005500550055f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c033303330333033303330333033303330ffffffffaaaaaaaaffffffff000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5faaaaaaaaaaaaaaaaafafafafafafafaf
  | 2, 5 => 0xffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffffffffffff00000000cccccccc00000000fffff000fffff000fffff000fffff000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5cccfcccfcccfcccfcccfcccfcccfcccf
  | 2, 6 => 0xfffcfffcfffcfffcfffcfffcfffcfffce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000ff00ff0000000000ff00ff00000000f0f0f0f0f0f0f0f0f000f000f000f000ccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffaaa0ffffaaa0ffffaaa0ffffaaa0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 7 => 0xffffffffcccccccccccccccccccccccc55555555555555550000000000000000faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 8 => 0xf0f0f0f0f0f0f0f0ffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000
  | 2, 9 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000f0f00000f0f00000f0f00000f0f
  | 2, 10 => 0xffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe000000000000ffff000000000000ffffffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa
  | 2, 11 => 0xfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffccccffffffffffffcccc00aa00aa00aa00aa00aa00aa00aa00aa
  | 2, 12 => 0xffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaa0000000000000000cccccccccccccccc
  | 2, 13 => 0x50505050505050505050505050505050ffffffffffffff00ffffffffffffff0000ff00ff00ff00ff000000000000000022222222222222222222222222222222ffffaaaaffff0000ffffaaaaffff0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000000000000000ff00ff00ff00ff00ffffffffcc00cc00ffffffffcc00cc00
  | 2, 14 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffcc
  | 2, 15 => 0x55555555000000005555555500000000ffff0000ffffffffffff0000ffffffffffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff88888888888888880000000000000000aaaaaaaaaaaaaaaa
  | 3, 0 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff033333333333333330000000000000000ffffffffffffffffffffffffffff0000fafafafafafafafaf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ececececececececececececececececfffffffffffffffffffff0f0fffff0f0
  | 3, 1 => 0xfffafffafffafffafffafffafffafffaffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaa55005500550055005500550055005500faf0faf0faf0faf0faf0faf0faf0faf0
  | 3, 2 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20180a0200801800040180802005
  | 6, 0, 0 => 0x88080a0480420c0002084400b0f84d8000a04878001d09b000080100054361360001038090580026c000781012010006d800040d044160009b000080a04838321360001014090c00026c000781014170b00180004050041c1509b000080a048042813600048080a0882c20c00078101409008398000d02018180b003000080a0480410076
  | 6, 0, 1 => 0x28122c0080026c000502456010004d80004050a8160009b000080a04800521360001014000c85426c0005024020e0e84d8000d1409c220b0830001a0408898161060003c080a0480032c000202816001284d8000f0202802000ab000080a048043e1360201814020080026e0006810220b1204d8000d02028162309b0004404050243c136
  | 6, 0, 2 => 0x101409008e826c0007888080a048058000f0502402000eb000080a0100400396000101409008e026c0402828040900801c0004050dc020e09b000080a1b0046a136000101409008bc26c001101012010d84d8000405024683309b000080a0882c641360002402000d87426c00020c4600b1784d80004050245c0009b0001a041682c00136
  | 6, 0, 3 => 0x20180a090080026e000202812010704d8000f020286e010030001a040180816006000a044210482c26c000200c12010004d8000d02028220b21b00008422082c80136000fc14090080026c001f0101411008418000d1e828220b083000080a1e02c1c13600088080a0085426c000500400150e84d800040502402000830001a04028ec16006
  | 6, 0, 4 => 0x1014340085426c0006810220b0013180004050243c0e09b000502218844161360012c080a0480426c000781014091a0058000d020282200253000080a058009213600034080a2400026c0007810143c0580180004050248e0009b0101402048cc02007068100c050102c00e000211812010004d80004050248a0109b00008210482c88136
  | 6, 0, 5 => 0xf462110580026c00020c4aa0b0004d8000405024a80009b000080a04800321360001014092980026c0002084120b0f84d8000d020281600293000080a04804a213600010121e0006c26c000202802000a84d8000421024164009b0001e0405024020060001014090094026c0002028224f0004d8000405004004e09b0001a04050449a136
  | 6, 0, 6 => 0x1014090091026c0006810145e058418000405024025d09b0001a282e044161360001014160016c26c001408814090084d8500403024020009b8001a282d044161360001012010706c26c00020283c000a84d8000421024020009b0001e04050243c00600010b2090596026c0006810ae1105841800040505c2c0e09b000080a0882c00566
  | 7, 0, 0 => 0x10146a05800be1370001014110587cbe137000101409198040013700034960a0882ca213700034080a05800d2137000340862058003660700034080a088d0d013700034080a339980013700034080a00064ca1370001014170882c1c13700034080505800ca6470018c080a04804001370001014091a0040013700034080a31000c26070001022010006cbe1370003496040502416137
  | 7, 0, 1 => 0x341400309943a13700034080a08800ee1370001014170482c0013700034080a3b02c001370001014113a9d0be13700034e604050441613700034e42205044161370001022710006cbe13700034080a381bc1613700034080b37000ca137001b4080a04878001370003c1a04051ac1600700034080a08800d813700034080a3582ca013700034142c05800ca1370001014620480400137
  | 7, 0, 2 => 0x4404050240213600034440405184ca13700034080a05800ca13700010140b00054fc13700034fa04138441613700034447c02028220b700034080a0882cf6137000101409008002607700034080a1e02c0013700034080a089e800137000100c210882c001370003c1a0405044160e7000001409008003a13600034080a089e41c13700010f00a04804001370003414111602c28137
  | 7, 0, 3 => 0x34080a048d0021370003c083105044160070001014090080026827000341441058003a1370003496040882c361370020c080a3582c008270003c1a040502416007000344404059943613700034080a049e40013700034080a0482ca013700034080a058009c13700010141140800be1370003416003286c3a13700034960405044c213700034080a4002c1c137001fc080a0482c00137
  | 7, 0, 4 => 0x34080a08a1ca01370001014860882c0013700034080a0483016007000101411428040013700010140b07194be1370003c080a08804005f700010141708800c213700034080a058010813700034502205044161070003c1a0423044160070003408460882ca01370001014670880400137000344404051041613700034502210844161370020c080a0882c1c82700010141105800b6137
  | 7, 0, 5 => 0x1b41409058003a13700034080a0482ca213700034080a058bcca13700034080a3580400137000101411048780013700034080a4702c0013700234080a0482c80137000102e11058003613700034080a46001161370020c080a0482c0082700034080a4502c0013700034080a04a24001370003408111302c1c13700034080a4402c1c13700034080a058002a1370003c1a04050450e007
  | 7, 0, 6 => 0x3450223c04416137000341411058bc3a1370003c1a043c0c0160070001014111a02cbe13700034080a40000c213700034080a48800ca1370003408091302c001370003c080a089c4005f7001b444040502416137000f8080a08804001370020c08460882c0082700034080a088041c1370003c1a04050440061700034089047800ca13700034080a08940c213700028220b07074be137
  | 7, 0, 7 => 0x88080a0482cbe13700034080a089d41610700034080a4b02c0013700010149508804001370003c1a0a05800ca1d700034080a089140213700034080a0480400137000340880058003613700010141105801281370024c080a00800ca137000a0080a04804001370003408920482cb013700028120b00074be1370003c1a040882c001b70020c080a08a1c008270003408110594036137
  | 7, 0, 8 => 0x10141100064be13700034080a08984a213700010149d0482c001370001014093400400137000100a1105800be64700270080a0b8440013700234080a08900c21370003c1a4b02028220b70026c08211002c001370003c1a2202028166570020c080a08800c282700034080a089c41c137000101411058013413700034080a05a653013700010620a088040013700034080a4b800ca137
  | 7, 0, 9 => 0x28222c05800be1370003408110586ca21370003546040504416137000344404050dc1613700010620a5102c00137002340811059003613700034080a08a840013700280080a08804001370020c0811058003682700034080a05800ca1070003408114480036137000353e04050441610700034080a4f02c00137000341437058003a13700010140030994be13700034080a058e8ca137
  | 7, 0, 10 => 0x80a1b8040013600034080a08a981c1370003c080a0b84416007000284209058003a1370003444040502cfc1370026c080a0480400137000354a04050441613700028220030874be137000341411058e83a13700034080a089d14813700034080a310040060700034140b001f83a1370001016003286cbe1370003408420882c1c1370003444042b8441613700034080a049c400137
  | 7, 0, 11 => 0x34080a04a9800137000355804051bc1613700034080a5582c001370008808110586cbe13700034440a0882d5413700034080a04838c21370026c082105800ca1370004416000d874be1370003408420482c0013700088080a108241613700034080a08aa45e13700088080a08984be13700034080a5402c001370001014a20b000be137000340811058014e64700010144105800be137
  | 7, 0, 12 => 0x34080a0880160137000101411048041c13700034960405044021370026c4211058003a13700034440405004ca1370003c1a0405200160070003c1a040504468017000340809058383613700034080a058015e137000347e0a05800ca137000341401001943a13700034080a0882d5c1370003c1a0405044f20070003c1a04050441650700034080a0882d5a13700234080a0480400137
  | 7, 0, 13 => 0x234080a089e4801370020c080a0882ca0827000101411058bcbe13700034080a0482cba137000344404051781613700034080a0580166137002c8080a0882c0013700034080a338580013700034080a1002c1c137000340811388003613700034080a0b001621370026c44041084416137000345022050241613700034080a088781c137068a008060482c0013800034080a3502c00137
  | 7, 0, 14 => 0x10141708858001370003c1a040522016007000340811071843613700000080a1e02c0013600010146a05838be137002e0080a0482c0013700034080a0882d6e1370003c080a05800ca5f7000101417088040013700034080a0882d6c517002d4080a08804001370003c1a04050441651700034080a048780013700011201147800be13700034080a04ad0001370003d1a040504416407
  | 7, 0, 15 => 0x3c1a04050440200700034080a08af40013700034080a08804a01370001014114b800be13700034080a0882d780770003c1a0449044165870003c1411058003a5f700034502205044c213700010143705800be13700034080a0482c88137000347a780882c0013700034080a5d82c00137002e8080a048040013700034080a5c82c001370003c1a04088981600700034080a08838d8137
  | 7, 1, 0 => 0x48440405044161370003c1a0405024160e700035800a0482c00137000101411058e8be13700034146b058003a137002fc080a0882c0013700034080a40004001370003450220882c3613700010140b001f8be13700000080a048d00213600034080a0482c1007700034080a5f02c1c13700034080a04800d81370003c440405044165f7000340809001843613700034080a05838ca137
  | 7, 1, 1 => 0x34084605800ca13700234080a088048013700034082005800361370020c080a088040082700034080a0482c281370003c1a0405044e200700010620a05800ca13700034080a1d82c00137000101409008001c1370001014c10482c0013700010220900800361370003408420882c8013700034080a10000c2137000344404051ac16137000100c210482c0013700010141105800be107
  | 7, 1, 2 => 0x88083105044161370030c080a0882c001370003c1a042104416007000101467048040013700034080a08820c2077000c41411058003a13700010146a00184be13700034080a43800ca13700010146a0482c0013700034080a0894c0013700010140100194be13700034080a058382a1370003408210882c3e137000101470048040013700034080a08804a21370003c1a0405045840b7
  | 7, 1, 3 => 0x3c1a04050454c0070001014881e02c0013700034080a0880192c8700034f80405044160070003408061802c001370003408110582036077000fc141105800be13700028220100074be137000340811001b03613700010d40b0006cbe13700034080a058018e1370003c1a04050441c6170001014c605800be13700034080a6282c0013700034080a6202c00137000348c11058003a137
  | 7, 1, 4 => 0x347a0a0482c001370026c08210882c3e13700034080a08aa41c13700034080a048041c1370003c1a04050240061700034080b001943613700034080a08850c21370003c1a040882c1c1b700010147100194be13700088080a08804be13700328080a048040013700034080a089500013700034080a3102c2860700000080a0480400136000344404230441613700034080a00184ca137
  | 7, 1, 5 => 0x88080a089c4be1370003c080a08824020070003496040502cca13700234080a08b381613700034f030058003a13700334080a0482c001370003c1a040482c001b700330080a0882c0013700028227100074be13700034080a2082c0013700011240a048040013700034081105850361370003c1acb05044160070023408420882c8013700010140900800266070003c1a2811028220b7
  | 7, 1, 6 => 0x34080b000543613700034080a0102c0060700344080a0482c0013700034080a0b8580013700010146b05800be13700034080a089a01cc8700034080a6802c001370003408cf0882c001370003c1a04050801600700010620a08aa400137000101409008006a13700034080a001842a1370003c1a04050443c0070003444043c0c01613700034080a04aa4001370003408590882cb0137
  | 7, 1, 7 => 0x3c1a0405044006c70003c1a0408800c21b70003c080a3502c005f700360080a0482c0013700010141705800ca13700034141105801ae13700011ac0a0882c0013700010141105838be1370201414110480400138001b4080a0482c00137000101411008002a13700010b20a0482c0013700010141105801aa8270003408066a02c0013700010141105801a613700034080a6902c00137
  | 7, 1, 8 => 0x340809008003613700088080a0b844161370003408050882c746470003c1a040502c0065700034080a3c800ca13700034080a05940ca1370003444040502416107000282e11058003a13700034502205044021370036c080a048040013700010140905800be13700010140900800801370001014da05800be13700010140905801b213700034080a049a000c870003408110083836137
  | 7, 1, 9 => 0x10146205800be60700034080a0482c3e13700034080a0882cb0107068100c0a0102c0013800034080a1000400137000341411059403a13700010141143800be13700034080a1b82c0013700000080a048780013600034080a6e02c001370003c1a040504416147000108c1105800be13700034080a0882c70137000101411048003213700034080a1a004ca13700034080a3502c1c137
  | 7, 1, 10 => 0x10146a00800be13700034080a38264c213700034440405044c21070003c1a040502c0015700034080a05994a213700010141100184be13700034080a049d4e813700234080a05900ca13700034080a05800fc1370020c080a05800ca8270001014116f800be1370003444040504416b6700034080a44800ca1370003444046f044161370001014a2048040013700034080a6e82c00137
  | 7, 1, 11 => 0x34087005a643613700034080a05801ce13700034080a5f02dcc1370001014096702c00137000101417048040013700010141100801ca1370003444040882c36107002341411059003a1370001014e40482c001370003408e30882c0013700010140905801c413700010220b0006cbe13700034082605800ca13700034080a088041007700034080a05b85c013700010f03005800be137
  | 7, 1, 12 => 0x34080a088042813700034080a05801d413700010140900801321370012c080a0882cbe13700034080a35000c2137000342226058003a13700088080a05994be13700035d20a0882c0013700034080a0887cc21370003c080a048040013700034080a00800ca13700034080a0882dd013700034089205960ca13700028160032874be1370003c1a3d05044160070003c1a0405044020e7
  | 7, 1, 13 => 0x24c080a1b8040013700034080a38800ca13700010140905801da137000345022138441613700034085a050441613700034080a2f02c0013700034080a102980013700034086a0580036137000352411059603a1370003408110587c3613700034080a05801d81370003c1a0405045520070003c1a040502402007000344404088981613700010146a38800be13700034081105801d6137
  | 7, 1, 14 => 0x80a048041c13600034080a07184ca13700034440405044e213700034080a088383213700034084205800ca1370003408050882c1c647000341411388003a13700034080a048d01613700034080a7882c0013700034080a008002a13700034080a2e04416137000101409058780013700034080a05801e0137000341409058383a13700034080a7782c0013700035dc0a0882c00137
  | 7, 1, 15 => 0x3408050482c00647000348411058003a13700048080a0882c0013700034080b07194361370003c1a0408804001b700010148005800be1370003c1a04051c0169970003414111602c1c1370001014111a004be13700010140905800fc13700034080a53000ca13700010141105bd1e613700034080a08801e41370003c080a0882c005f70001014113c800be13700010141105940be137
  | 7, 2, 0 => 0x34080a05801ec1370003c1a04051a8160070003c1a0405044161f700034220b0706c3a1370020c080a048040013700010141144800be1370003414091602c0013700034080a510581c1370003450220502cca13700034080a2082c1c13700034440421044161370003408f50882c00137000341411071843a13700034080a048003213700034080a3582c001370003414091582c00137
  | 7, 2, 1 => 0x34120b0006c3a13700010620a0882c0013700010222605800be13700010148805800be13700010620a08be80013700034440405024c213700034080a0482c0013700034080a0f000ca13700011f20a0882c0013700034080a08be0001370003c1a0405044ea7470001014f705800be137000341409001843a13700010141105944be13700010140900800ca13700000080a0b85800136
  | 7, 2, 2 => 0x3444040508016137000340800309943613700034080a0882dfe13700034080a3800532137000100c0a04804001370003444040504402107000341420058003a13700010141100800be13700088080a088240213700010141105801fcfd700034141105801f813700011241105960be1370003444040482c36137001b4080a0482c1c137000282209008003a137000344404053ec16137
  | 7, 2, 3 => 0x1014090080026397000360404050441613700010620a3102c0013700034080a20800c21370003c1a040502c1c6570001014110590202137000101409058041c13700034222c058003613700034080a08b7c0013700034089008a3c1c13700010140905838be137000101409008002a13700034080a0482e0000700034080a05820ca07700034080a001b0ca1370000008090080036136
  | 7, 2, 4 => 0x34080a05850ca13700088080a3502cbe13700034089004a3c0013700010620a0882c5e137000101411388040013700034084105800361370001014093a8040013700034080a350040013700034080a088043e137000341411001b03a13700034080a1b02c6a13700010141138800be13700034080a0482c5e1370003422003086c3a13700012060a0482c0013700028d40b00074be137
  | 7, 2, 5 => 0x341411058503a13700034080a08c1c16137000360c0405044161370003c1a0405044680b700010841105800be13700034080a05838fc13700034500a0882ca213700010150505800be137068100a0a010241600800010141182000be13700034080a08a5c1c1370003c1a0a0882c1c1d700034080a1b82c1c13700034440405044d813700034440408984361370024c080a088041c137
  | 7, 2, 6 => 0x34080a088bcc2137000101402048040013700010220b0706cbe137001b4080905800361370003c1a2202028120b70003409080882c0013700010141153000be13700034080a04a5c0013700034080a351c4001370003c1a0a0482c001d700034080a0882c1c1070001014210482c1c13700034080a0102c003970024c080a048040013700010141107184be137001b4080a04800c2137
  | 7, 2, 7 => 0x340811058bc3613700034080a00838ca137000001e0405024020060003c1a0405000c265700012160a0882c0013700010150a0882c00137000a0440a0882cbe1370003408781802c5e1370003c1a04050440019700034080a0482c00107002347c04050441613700088080a048040013700010140900184be13700034080a0482c74137000a008210482c001370003408300580212137
  | 7, 2, 8 => 0x3c1a0a08800c21d70001014110f000be137000101409008200013700034080a1b800c213700280080a05800fc1370003c1a0405800ca1b7000347e0a3582c001370003444040502c2a13700034080a08a983e1370026c08210882c1c13700010120b0006cbe1370001014a20b85800137000347a0a05800ca13700034140b000543a1370001014170882c0013700010141138801c4137
  | 7, 2, 9 => 0x34080a0882c00b67000100a0a0480400137000340910058021e1370003c1a2202028226170003c1a04052882c0070003408788702c0013700000080a008002a13600034080a8682c001370003c1a0405104160070001014c1048040013700034080a209e40013700034080a0882e1813700010142005800be13700034080a54800ca137000347e0a0882c1c137000341411008383a137
  | 7, 2, 10 => 0x34080a8902c00137000347e0a0482c00137000341409008003a1370003c1a2202044161b700034080a08800c21070001014111b804001370003409110482c0013700034080a088e8c2137000347c0405044161070003c1a1105800361d7000887c04050440213700034080a00184fc137000340837058003613700034443d05044161370026c08210482c0013700034080a089bc16107
  | 7, 2, 11 => 0x234080a2082c8013700034080a34000cac87000347e460882c0013700010621105800b013700034080a1002c3e137000340811058003610700010141105820be077000101411001b0be13700010f00a0b82c001370001022003086cbe13700034440405024021370003408111302c26077000340811058e83613700280080a00800ca13700034080b001f83613700034080a08c4c00137
  | 7, 2, 12 => 0x340801001943613700034080a088022c13700010141105850be1370003c1a0405044162f700034080a3582c1c13702028040905804001380001014be05800be1370003444040502cca10700034080a058022a60700010140b00194be1370003408030482c0013700034080a1b02d3213700000080a04800321360003c080a0882c1c5f70003cda04050241600700034080a0880228137
  | 7, 2, 13 => 0x34080a0587cca137000347e1105800361370003422010006c3a13700034080a0882c8010700034147005a643a137000101411008023413700010146a05801ca13700034080a20804001370003c080a0482c02007001b4080a058002a13700034080a0882e3213700034080a04c60161370003c1a04480451e0070003c080a0482c005f7000362e0405044161370003408f50882c1c137
  | 7, 2, 14 => 0x3c1a04050452e007068100c050482c001380047c7c04050441613700010140b00054be13700034080a3a9d0ca13700010143c0882c00137000104211058023c13700034080a0482c1c1370003c1a04050dc16007000344404088043613700034502202844161370003d26040504402007000340811058023a13700034080a088d06613700034080a058023813700034080a8d82c00137
  | 7, 2, 15 => 0x3c080a08800c25f7000a008310882c001370003c1a0405044163a70003408460882c1c13700034080a35a1c0013700034080a089c40013700034146a058003a1370003c1a040502c007e700034080a058024213700034080a4025c001370003414110587c3a13700034080a138441610700010140b008002a1370003408463582c0013700010620a0882c1c13700034080a0882e40137
  | 7, 3, 0 => 0x34080a088045e13700034080a3102c1c60700034080a35800c21370003c081105800365f700034080a088024a13700010620a0482c0013700490080a0482c0013700034080a08a1c1c137000101411048d0021370003414110580246137000f4141105800be13700034081105802441370003c080a1082416007000344404051a81613700010141100838be137001b4080a0480400137
  | 7, 3, 1 => 0x3408781802c1c137000365422050441613700010141138838be137000101421058002a13700034080a9482c0013700034086b05800361370003c1a04050040065700034080a08ca00013700034080a04a1c0013700034080a08838c2137000340811059624e13700010141154800be13700010140900800be13700034080a9302c001370003408422082c001370003408460482c00137
  | 7, 3, 2 => 0x34080a058025f2e700034080a088025a13700010140938800be13700010620a08800c213700012581105801b213700034080a0882d3210700034140b071943a1370003c1a0a08804001d7000347e0a0882ca013700034080a1b8040013700034080a04800c213700034080a0882ca210700010140905cac0013700034081105838361370003d3604108441600700034080a0880470137
  | 7, 3, 3 => 0x34080a0880400107000101411048040013700010141199800be137000106211058003613700034080a088047413700010f0311802c0013700034080a9902c00137000366204050441613700034080a1a02cca13700034080a00800fc137000340809058003613700010141134000bec8700034080a7d82c001370003c1a220202822017000101436048040013700034080a0882e60137
  | 7, 3, 4 => 0x10147005a64be13700034080a1002c0013700088080a0882cbe107
  | 8, 0, 0 => 0x341411058001c1d09c0001a040502416660004e0000d02028e00b00194270000681014a2088580013800034080a08904160009c00136040504416002f84e0009306810141105838270000681014a2088040013800034080a089c4160009c0001a0405024ea0b0004e0000d020286c11058002700006810141105801fc13800010141105a3c005f09c0001a040502c000e3284e0000d1e8101411058002700006810220b0019436138
  | 8, 0, 1 => 0x1e0d02028220b0738001a0405044160e3084e0000d020282234058002700002028220b0006cbe13800034080a08cd8160009c0001a0a31044580b0004e0000d0202822ce0580027000068101411058026a13800034080a72044160009c0001a2202028220b0704e0009306810140905800270000681014119a02c00138000001a0405044160803b800000d0202822003604dc00000681022003086c26e0000010146a05800be137
  | 8, 0, 2 => 0x34080a08804009909c034500405044120b0004e4006d02028220905800270000681014113a800c213800034080a0882c660009c000000d020297c0b0004dc000d02028220b708002700006888080a380441613800034080a01024160009c001360d02028220b0f84e0000f0681014110080027000068126e0a0882c00138000001a040502c006509b800080a0882c005f09b220008d02028220b0017c2700006828e011058003a138
  | 8, 0, 3 => 0x3408920502c006509c0001a0402828220b0704e0000d0202816003284cc100006ce8080a0882c0013800034087805044160009c0001a04089d416000d84e0000d0202a721105800270000003c1a04050241600700034080a0482c006109c00008900504416002f84e001380681014110580027000068101411058201c1380047c1a2202028220b09c000000d02028220b0a04dc000d11010140905800270000681014620882c00138
  | 8, 0, 4 => 0x24c1a040882c001b09c0001a920504416000e84e0000d020141409058002700006888080a089bc16138000001a040502c001509b8001a2802014220b0004e0000f06810141105800cb000020282209058040013800034080a0482c100009c001260d0202822003084e0000d02028220b003b42700002028220905800be1380003d060d02028220b0040001a040504416005e04e00083068101411059402700006810153b0882c00138
  | 8, 0, 5 => 0x1a0405044020e09b8001a040504416008484e0000007834080a08800c2e0006810141105838273e800034080a9e844160009c0001a043c028c40b0004e0000f06810141105800e900006810153c0882c0013800034440405044006109c0001a0488028220b0004e0000d11011240a0882c270000681014111b82c0013800035380405044160e09c00174040504416002f84e0000d02028220b0040427000068887c040504416138
  | 8, 0, 6 => 0x36c1a040502c006509c0001a040502c00403284e000000681014115480026e0000034080a048040013700034080a08820006109c000080a10844120b0004e0000d4e0101409058002700006810141105800d8138000001e0d0204416000db8001a04050467e0b0004e0000d021e01411058bc2700006810141105bd0001380003444040882c001b09c0001a040504416003f04e00000068f414110580026e0050034080a05800ca138
  | 8, 0, 7 => 0x36880405044160009c000080a0882c005f7984e0000d020282343058002700006828220b001003a13800034080a08d08160009c000080a3804416002f84e0000d02014220b0006c2700006810141100800ca1380003c1a0405044ea0b004001060d0202822010004e0000d950101411058002700006810220b040003613800034080a0882e820009c0001e0da0010141105802000040504416000717c27000068100a0a08800c2138
  | 8, 0, 8 => 0x1a0408804001b09b800000d02028e00b4c84dc000d1101014270882c2700000034440405044161070003538040882c001b09c0028c0d02028220b0004e0000002028220b0017c26e000681014113402c00138001b41a0405044160e09c0001e93068101411058020000d02029440b00194270000681014110583a8a138000001a0405044d0006438001a2202028220b2004e0000d3e810141105800270000681014110580234138
  | 8, 0, 9 => 0x34080a0882c2c0e09c0001e0d0202816003284e0000d02028220b005202700002248141105800be13800034080a0882c011509c001360d02028220b0004e0000d02028220b008382700002028220b0017c2660800034440405288220b09c0001e0d02028220b001860000f068101411a382c010000681022751302c001380003c1a2202028220b0040001a0405044160e2f84e0006d0681014090580027000068294411058003a138
  | 8, 0, 10 => 0x3408780882c005809c0011a0d02028220b0004e0008d06810144105800270000681014090580400138000001a0405044ea7409b8001e0d02028220b040020000d390101411058002700006810140905800be13800034094a05044160009c0001a040502c00993284e0000d02028220ba4800270000681014113a80400138000001a04051a8160009b800000d02028220b0f84dc000d56088080a0882c2700006812060a0882c00138
  | 8, 0, 11 => 0x34080a0882c014e09c0001a04050d8120b0004e0000d11010141105a64270000681014210882c1c138005341a0405044160009c001260d0202822010004e0006d068101411001842700006810141105801aa13800034080a4602c006509c002980d02028220b0004e0000d0504416004c8742700006888080a0882ca213800034094b05044160009c0001a040502416160004e0000f068100a0a0882c010000681014113582c00138
  | 8, 0, 12 => 0x34080a10824160009c000080a0882c00402f84e0000d11010141100800270000698c080a0882c1c13800034080a08800c25f09c0001a0405044120b0004e0000d02028220b0054c27000078353804050441600800034080a05800ca8b09c002a40d02028220b0004e0000d02028220ba880027000068a008210882c0013800034080aa8044160009c0001a04050461c0b0004e0006d06810220b0006c2700006810154f0882c00138
  | 8, 0, 13 => 0x34080505044020009c0001a0405188220b001820000d0202982110080027000ab034080a0882c00138000001a0a0882c1c1d09b8001a043c028220b0704e001550681014110580027000068101411008200013800034080a0882c009809c0001a6302028120b0004e0000d0202aa81105800270000681014620882c1c13800034081105800365f09c000000d02028160e3284dc000007834080a0880400e006d810141105800be138
  | 8, 0, 14 => 0x35740405188160009c000000d1101014090584dc000d02028220b0704d0500006810f0111802c0013800010f03105044160009c0001a040502416000981e0000006828120b0007426e0006810f00a0482c0013800034081105800375809c001060d0202816003284e0000d14010f011058002700000034080a088d0161370001014a20882c005f09c001360d02084220b0004e0000d02028c40905800270000681015570882c00138
  | 8, 0, 15 => 0x34080a0482c00134140001a2202028220b3284e0000d02028220b003242700006810220b0006e6a13800034080a38044160009c00000000202812010004d800000681014003099426e0006810140b001d0ca138000001a0405044001909b8001e6d068101411058020008306888080a0882c2700006828220b001943a138000001a040284416003238001a630202822003084e0000d02028120b0016027000418341411058003a138
  | 8, 1, 0 => 0x34080a08800c21303c0001e0d02028220b008020000d02188220b0006c27000000341411001843a13700034087805044006109c0001a04050450a0b0004e0000f06810141105800bf000ac834080a0882c00138000001a0405800ca1b09b8001a040519c220b0004e000040504416004c97c270008f834080a0882c0013800034080a31044006109c0001a630204416000d84e0000d02028220b002c42700007810141105800be138
  | 8, 1, 1 => 0x347c0405044160009c0001b5a0202816003284e000000688808110586c26e000681014113782c0013800034500405044160e09c0001a040882c001b0981e0000d02028220b002a82700006810147505800ca13800010141105800be137ec000000d0882c001b0e84dc000d021e0220b0006c2700007834080a0882c2c00800035940405044160009c000000d1101014113084dc00000681014a20b00026e0000034080a2082c00137
  | 8, 1, 2 => 0x34440405044ea0b09c000000405044160e2f84dc006d068101411008002700049834080a05800ca138005741a0405044160009c0001a2802028120b0004e000003681014090580026e0006810220b0006c268280003414113a82c001d09c0001a0405044d00b0704e0000d02570141105800270000681014111802c1c13800036b60405044160009c0001a0449028220b0004e0000d0202822003084d0500006810140b00194272e8
  | 8, 1, 3 => 0x80a0482c005f09b801360d02028220b0704e0000d4f888080a0882c27000498341411058003a13800034080a049a0160009c000000d02028220b1784dc000d020281230058002700006810141105a3c1c13800034080a08800c26c09c0001a0418828220b0004e0012406810141105800270000681014114002c0013800034080a089d4d00009c0001a0405044160e099920000d020292a11058002700007834080a1084416008
  | 8, 1, 4 => 0x34080a0882e560009c0001e0d02028220bb00020000f0681014620882c0100006810140905a3c001380020c080a0882c005f09c002be0d02028220b0004e0009306888080a0882c270000003c1a040502c0065700034095e05044160009c00000040502416010004dc00a0068101411058002700006810140b00184ca13800034080a0482c0013324000000d02240228f0004dc000d11010140b001942700006810141100800be138
  | 8, 1, 5 => 0x34080a089c4005f09c0001a0405044160e09b22000000681014114b80026e00068101411058024e138000001e0d0504416000eb8001a0405220220b0004e0000f06810f00a0882c0100046834080a0882c1c13800034080a05820006509c000000d020286e0b0004dc00004981014110080026e00068101411058383613800034500405044006109c001360d02028120b0004e00161068101411058002700002028220b00194be138
  | 8, 1, 6 => 0x2341a0405024160009c0001a0a0882c10000e84e0000d02028120b0006c2700000010141100184be13700034089005044160e09c000000d02028220b1d04dc00040504416003a17c27000024b0141105800be1380003c1a040504416002c4002c60d02028220b0004e0000006810140b001f826e0006810141134000c213800034080ab1044160009c0001a280204416000d84e000000783444040504416e00068100a0a05800ca138
  | 8, 1, 7 => 0x26c1a0405044006109c0001a040504468010004e0000d022401409058002700006a70080a05800ca13800034080a51044160009c0001a220201414110584e0000d02028220b00590270000681014110482c1c13800000081105800365f09b8001a050504416000e84e0000d0202812d4058002700006888080a0882c101380003408113402c001b09c0001a0405024160009b22000000681014110580020e000001014210482c00137
  | 8, 1, 8 => 0x1b41a04050443c0009c0001a0405046d40b0004e000004d81042110580026e0006810146208804001380001014113a82c005f09c0001aba02028220b0704e0009b06810220b0006c27000068101411198040013800035580405044160009c000000d0202802003284dc000f0681015690882c01000b4034080a0882c001380059c1a0405044160009c0001a04b3028220b0004e0000d318101411008002700006d94080a0882c00138
  | 8, 1, 9 => 0x340811058003613b6c0011a0d0204416000d84e0000d5d0101409058002700006810141100186d8138001fc1a0405044160009c000000d1101014110084dc000d02028220b0047827000068101411008002607800034080a0882c005109c0001a9c0202822680004e000000682822010007426e0006810f00a0880400138002341a0405044006109c0001b6b02028220b0004e0000d020282e11058002700006ad4080a0882c00138
  | 8, 1, 10 => 0x1e040504416002fb8001a04b8028220b0004e000040504416003097c2700006810141105802de13800034080a38044160e09c00044040504416002f84e0000d02028228c058002700007834080a089a0160080003c1a0405044600b004002dc0d02028220b0004e0000d020282209001842700006810141100800268280036c1a04050452e0009c0001e0d140101411058020000d021e014a2058002700049810141105800be138
  | 8, 1, 11 => 0x3d360d02028220b004000da0d0504416000e84e0000d02028e009058002700002028220b04000be13800034080a08880160009c000000d02028d60b0004dc000d025c81411058002700046834080a0882c8013800034080a08dc4160009c0001e0d02028220b47802000040504416002fb942700041834080a0882c0082800035740405044006109c0001a040502416000704e0000d02044120b0006c2700036834080a05800ca138
  | 8, 1, 12 => 0x34500405044020009c0001a0405044160e099820000f068101411058003700006810141105dd800138000341411058003a5f09c0001a04050441600ba84e0000d02028220bba0002700006810140b0b000ca13800036e60405044160009c0001a040519c120b0004e0006d06888080a0882c2700002014141105800be13800034080a05804006509c0001aba0204416000d84e000000681014110583826e0006810140b00194be138
  | 8, 1, 13 => 0x34080a0882c017909c0001a0405044d0010004e0009c02028220b0017c2700041834080a0882c0013800000083105044160009b8001a2202028220b2f84e0000f06810141105802f100006ddc080a0882c0013800034080a088001c6109c0001a0449028220b0704e0000d650101409058002700006810140b004bcca13800010146a0882c005f09c0001e8d06810141105802000000681014090580026e0046834080a089e400138
  | 8, 1, 14 => 0x34502205044160009c0001a0405046f80b0004e000000681014114380026e0006810141105802f613800034080a5f044160009c0001a0449028120b0004e0000d02028420b001942700006810141105802f413800000080a08804005f09b8001a04050241600099820000d02028220b0019427000078340890050441600800034080a38044006109c0001a040882c000e0d84e0000d02028220b0029c270000003408460882c00137
  | 8, 1, 15 => 0x34080a089d4161303c0001a040502dc2003284e0000d1101014210882c2700000010141138800be137005f8080a0882c005f09c000000d0202822003084dc000d05084220b0007427000068101409058006a1380026c1a0405044020009c0001a630202816003284e0000d025f41411058002700006812580a0882c00138000001a040518816003038001e0d020282209058020000d021c0220b0006c270000681014110580148138
  | 8, 2, 0 => 0x1a0a05800ca1d09b8001a043c02816003284e0000d02248141100184270000681014620882c28138002341a0405044020009c0001a0405044006109982000db068101411058382700d0201414110482c0013900034080a0882c001509c0001b8002028220b0004e0000006810220b0006c26e0006810146205800ca1380003c1aba02028220b0040001a04050441600bf84e0000006810f0300580026e00068100c0a0882c00138
  | 8, 2, 1 => 0x36b40405044160009c0001a2202028c4110584e000db0681014090580027000068101411c102c0013800034080a0482c004009c000da040504416002f84e0000d0202816002c19427000068112411058003613800034080a08e04160009c0001a0405044ea0b0004e000000692c080a0882c26e0006810220b0006c266080003414620882c001d09c000000d11010140b3284dc000da00101411058002700006810140b0019426078
  | 8, 2, 2 => 0x3c1a04051c0220b004001360d0202822a60004e0009306810141105800270000681014110018427858006101a0405044160009c0001a0a0882c00580e84e0000d02440140b001942700002028220b0017db213800034080a08824020009c0001a9f02028220b0004e0000d0202944110583827000068880878050441613800034080a05800ca134140001e0d02028220b0003a0000d0202b06110580027000069e01411058003a138
  | 8, 2, 3 => 0x1a0405044165009b8001a04050468e0b0004e000db068101411001842700006810141100100c213800034080a0882f0e0009c0001a04c3028220b0004e0000d5d010141100800270000681014110102c00138002341a0421044160009c0001a0405288120b0004e000040504416160017c2700006810140b00194fc13800035700405044160009c000080a0882c02002f84e0000d11010141105960270000001014170882c00137
  | 8, 2, 4 => 0x34080a0882c100009c000080a1084416002f84e0009b068101420058002700006810f00a08aa40013800034080ac4044160009c0001a040504416007284e000000681014800580026e006d8340811058003613800034081105800801b09c000000d0202822340084dc000405044e20b0017c2700006810146a05800be13800010141105801fc5f09c0001e0d02028220b0704e0000007834080a0882c00e0000034080a089e400137
  | 8, 2, 5 => 0x34080a0882c1d6f09c000008302028220b00209c00000681014114480026e000681014a208800c213800010141105800bee209c0001a040502416004c84e0000d0201414110580027000418347e0a0882c0013800034080a08804000e09c0001a0405304220b0004e0000f06811240a0882c0100007834080a0482c0013800034080a38044169909c0001a0405044178a0004e0000d14010140b00194270000681014110583b12138
  | 8, 2, 6 => 0x1a0408898160009b8001b441101014110584e000000681014880580026e0006810146a0882c0013800034080a05800cae009c0001a040502c0065099920000d02288220b0006c2700000010140b00194be13700034081105800376409c0001a04051c022010004e000000681014110594426e0006810146805800ca1380018c080a0882c005f09c003160d02028220b0004e0000d02028600b001942700000234080a0882c80137
  | 8, 2, 7 => 0x1a0405044020009b8001e0d0202822003084e0000d1101014113402c270000003408920882cb013700034440405044600b09c001360d0202816003284e000000504416000e97c26e00021e0141105800be13800034080a0882c018d09c0001a0405047180b0004e0000d05044d00b0007427000068282230058003a13800034080a05a3c006509c001260d020286e0b0004e0000d3e888080a0882c2700002028c41105800be138
  | 8, 2, 8 => 0x34080a0880400133040001a040882c00990d84e0000d0202816003286c2700007b6c1a0405044160080020c1a04051ac160009c0001e0d02028220b001020009b06828220b000742700006810140b001961e138000001a0405024160e09b8001e0d0204416000d84e000040504416002c17c2700006810141100264c213800034080a0882c018e09c000002202028220b2f84dc008d0681014113a82c2700002028220b0017c26078
  | 8, 2, 9 => 0x34080a0882c1c6509c0001a04c8028220b0004e0000d0263c1411058002700006888080a0882c00108000001a0405044e20009b800080a5105c220b0004e000cd068101411058002700041834080a0882c1c1380036c1a0405200160009c0001a040502c006509b220009b06888080a0882c2700006811240a088040013800036fc0405044160009c000080a0882c005f09a0a0000d4e01014a2088002700046834080a05800ca138
  | 8, 2, 10 => 0x34080505044163a09c0001a042c828220b0004e0000d48028220b000742700000034080a08838c213700034080a0482c006509c001a20d02028220b0004e0000d020282289058002700007834080a5104416008000001a0421044160009b8011a0d1101014110584e0000d1101014110586c2700041834080a0482c0013800010141105bd0005f09c0011a0d0504416000e84e0000d02240140b001942700006828220b0006c3a138
  | 8, 2, 11 => 0x34080a08804004009c00050040504416002f84e000000681014090018426e0006810140905800e81380003574040502c006509c0001b9202028220b0004e0000d05044120b000742700041834080a08a1c00138000001a040882c1c1b09b801b00d02028220b0004e0000d02028220b075fc270000688808900504416138006441a0405044160009c000000d0202822a60004dc0083068108c11058002700036834080a0882c00138
  | 8, 2, 12 => 0x64c1a0405044160009c00000040504412010004dc000d020282200309942700002028226805800be13800034080a0482c001509c000080a088c016002f84e0000f06810141105801330006da0c080a0882c0013800034080a089d4160e09c000000d0202416000d84dc00830681014110018427000068100c0a0482c00138000001a2811028220b09b801b60d0202822010004e0000d02028220b0017c2700006888080a0882416138
  | 8, 2, 13 => 0x1a04050241600098e6000000681014200580026e00068101411058025e13800010141105800be13324000000d02028221e0004dc008306810220b0006c2700006810141100186f6138
  | 9, 0, 0 => 0x6810141105a3c00138068101411058002664800010141105800be1370681014113402c001380681014111802c00138068a0080a0882c00138068101411058002682806810141105800b013800034440405044161370681014110580026078000341411058003a13706810f00a0882c001380681014620882c0013800034080a05800ca1370698c080a0882c001380681014210882c00138
  | 9, 0, 1 => 0x7834080a0882c001380681014a20882c001386d834080a0882c00138068101411058008013806811240a0882c00138068101411058002660800034080a0882c001370681014700882c00138068101411058001c13806ae8080a0882c001380681014110482c0013806811200a0882c001380681014110580026c8846834080a0882c0013806810141105800361384d834080a0882c00138
  | 9, 0, 2 => 0x6a70080a0882c00138068100a0a0882c0013806810141105820001380003c1a04050441600706810141105800c213806888080a0882c0013849834080a0882c001380681014113a82c00138000340811058003613700034080a08800c213706810141105800e813806810141105800ca13841834080a0882c0013800034080a0482c0013700034080a0882c1c1370681014110580132138
  | 9, 0, 3 => 0x681014110585800138068101411058040013806810141105800be13836834080a0882c0013800034080a0880400137
  | 10, 0, 0 => 0x34080a0882c00137
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0x71c0073b6000000000000000003fe007fe0003f003ffe1fff8007fcffffffffffffc00fe007ffe001ff000000000003fffc0001ffffff800ff801ff8000fc00fe007ffe001ff3ffffffffffc000387e0000000000007e000000003f00007800000000001c7001cedb8e3077999996656f6
  | 0, 1 => 0xfffffffffffffffffffe38ffe312471cf886666699a909ffffe000000ffffffff8000000003ffffffffffc00038000000000000007e1ce7c3803f00007f879e19ceff0007fe0003f003f801fff8007fce38000000000000e1f80000000003fffffffffff8e3077999996656f6
  | 0, 2 => 0xe3fe000000003f0e1ff80000000000000701f00000000001e007807031c7ffffffffffff1e07fffffffffc01c7001ced8000007819806606c2fffffffffff00000000000000000001ff0000003fffc779e000000000e3801f07fc00000e1f87f81fe1f0c01c7001ced800000000000000000
  | 0, 3 => 0x71c000000e38c1de66664001bd001f8701f0000fc0001fe00780703fffffffffff0000ffff8000001ffff0000000003f003f80000000000003ffe007fff03ff01ff8001ffe00ff000001fffff003f8000007ff803ff81ffffffffc0ffff87ffffffffc01f8001c0c00fc0001e000000000
  | 0, 4 => 0xfc001c007ffe001bd00000738000380007001f9f0007fc1c7fff07fc0ffff1e07ff81fe1f0c0e38800312781cc706799919aef51c0e20ff3891c7303e1e61b98bb2801c7001cedbfffc7799ffffffef6fc000000000fc00fe0000000000038e007c00000000387e1fe00007c0
  | 0, 5 => 0x7380e0001de06665981bd801f8001c0000fc0001f800600602e07fff0003f03ffe007ff8001ff000000000000000000001fe07f8000000000000000000000000000000038e0003e00fc000387e001f80783cff81e3f83fffc0ffff807fe1fe3f3f0007fe0003fffff801ffffffffc
  | 0, 6 => 0xe3801c07c000000e1f87801e01c0f8fc7001cedb8e33f7f99996656f600000000000000001e0000000000001ff001cedb8ff0779f9996656f6fffffffffff03f00007800000000001c77fe31278e30779866699a909ff800000000fc00fff8000000000380007c0000000038001fe00007c0
  | 0, 7 => 0xffff0000000000000001c70000003fffc779800000000000000000000ffff1c007ffffffbd38e000000000000387e0000000000ff801ff80000000e1f8000000000001c7001cedb800070019990006f4e3800000000000000000000000003fe00ffe3124700f886066699a909
  | 0, 8 => 0x7e1c07c0003f000078000000003f0007fe0003f003f800000000000fffe3ff8c491ff3e21f999a66a42400000000003800077819990006f40071c0073b61c73e219999a66a427f0000000003f003f8019990006f4e38000073800000e1f86601981b0801c700000038e307798000000000
  | 0, 9 => 0x7e03183c703f0000787861e631071ff8fe0ffffffc781e1ff87f8fcfff0231f0711f83e21e61e38738cbf0007fe00000ffc07fe0007ff803ff8e3ff8c49ffffe219ffffffe42401f8739f0e3f03fffe01e18798c41c7ffffffffffff1e07fffffffffc7007f07f01ff03c7801e01f81f07
  | 0, 10 => 0x1ce0000fc001c007ffe001ff3ffff800000000000001ffffffffffc001ff80000000e0007f80001f0001ff001ced80fc0001e000000000007fc00000003f0000780000000038e007c1ff03fffc781e01f80783cff8e3ff8c490000e219800000042401c7001cedb8e307798000000000
  | 0, 11 => 0x1ffffff000000007ffffffffc0000701fe0000000781fe07f87c30071c0073b6000001e0000000000001c7001cedbf0007001fff8006f41c01ffffffffc0f1e007ffffffffc0000001ce03f0007781fffff86f6fc71c000000ff8cffe6000000000000000000003800070019990006f4
  | 0, 12 => 0xe3fe1ce7c3803f0e1fff879e19cec00000000000000000000000000001c7fe0f803fffff1e07807e01e0f3f0007fe000000000000000000000fffffffffffffff00007fffffe003ffffffffffc000387e1fe07f87c3ff81e3183c7fc0ffff807861e63138e007c1ff0000000000000000000
  | 0, 13 => 0x7380000001e07f81fe1b08700003e0003f000780199f8006fcffffff07fc0ffffffffff81fe1f0ffe078000003f03fffe0000000000e3801f07fc00000e1f800000000038e007fffffc000387e1fffffffff1c7ffffffffffff1e07807e01ffffffffffffffc0fc0001fe1e78673b
  | 0, 14 => 0xff81e000000fc0ffff807861e60038e007c00000000387e1fe07f87c0007fdce7fbee3fc1de7fe7df9dffc01c0001c0c00e0000198186046320071c0073b6ffff1de67fffffe003f0000000003fffff801ffffff800007e1ffffff03f00007ffffffffff8fc77c1ffdb8e33f7f9ff97fd7f7
  | 0, 15 => 0xffffff00000ffffffffff80001f0071ff8000003fffc781e000000000fc71dfff3b6ffffffe67ffffffff800000000003fffc7799ffffffef6ff801ff8c401c00e218199a66042401f8739f0e00fc0001ffffffffff007e000703003f00007e0618118cbfe007ffff03f003ffe1fffff87ff
  | 1, 0 => 0x7e1ce7c3803f0000780000000038fff00000038ff3f7fe000000000ffffe0000000000e1f8000000000071ff83e00fffffc781e000000000fffffffffffffffffff8000000003ffff800000000000000000000000007e1ce7fbe03f00007fe7df9dfff8e000000000000387e1fe07f8000
  | 1, 1 => 0x1ce0000000000007878001ce3fe000000000000387e0000000000ffffe0073b6ffffffffe665995bd871fff3ff0fffffc781fe1ff87f3f007e00e003803f0000780780180e38e007c1ff00000387e1fe07f8000007fdce7fbe03f00007f879e19cef8e007f9ff00000387e1ffe7f87fb
  | 1, 2 => 0x7e000000003f00007f879e180038e00701f000000387e1fe07f8703e3f1c000000e38cfdfe000000000001ffffffffc0ffc001fffffffffffffffce7c38fffffffff879e19ceff1c77ffcedbfe33ff99fffe657fe007e00e003803f0000780780180e3f1f87fff0e3ffc3f81fffff867ff
  | 1, 3 => 0x7fdce7fbeffff1de7ffffffffff8e00701fe00000387e1f807e07c3fc001f00000fc00fe007f80001f0001f8739f0e3fffc001ffffffff3bfffffff8000fffffffffffe001ff000007f9ffe000000001ffe7fe7fb00000007380000001e06601981b08703883e002471cc0806006802808
  | 1, 4 => 0x3ff01ff8001ffe00c01f873800000fc0001fe1e0007380071c000000ffff1de67ffe001bd3fe008c60104700f88600608188000071c000000ffff1de67ffffffbd38ff87f9ffe00fc387ffffe7fe7fb007e1fffc7903f00007f9fbe7bcefffff83e00fffffffffe01f80783c
  | 1, 5 => 0x1c7fe01803fffff1e07800601e013fe38ffe312470038800666800108ff8e3ff80001c73e219999a0004238fc77c1ffdbfffff7f9ffffffff7e3801c07c000000e1f800000000000fff801fffc000007fe00000000300001ce7c00000000007879e01cef8e00001c000000387e1800600602
  | 1, 6 => 0x71c0073b6e3ff1dffe665fffbdfffffffffffc00038866000000109e3800000000ffffe1f800000000000000738000000000001e1e0007381c7fe000000ffff1e07807e01e0038ff80000003ffff87fe0000000001c01e018007fc0f1e000006006013fe008c60107f03fffe01e18798c4
  | 1, 7 => 0xff800000000fffffff80000000003fe007ffff00000387e1fe07f87c3007e1ce7fff03f00007f879fffcec0000000000071cf886666699a909e3801ce00000000e1f87878001ce38e007c1ff03ffff87e1fffffffc3e3801f000000000e1f80000000003f0000000003fffff800000000000
  | 1, 8 => 0x7fe00003fffff1e07807e01e0f38e007f9ffe0000387e1ffe7fe7fbe38000000000000e1f86600001b038e007000000000387e1e00000700ffffe00003fffffffff800001e00001c7001cedb8ff0779ff9f7e77ffe3fe1f07fc003f0e1ffff81fe1f0c00000000003fffc0001ffffff800
  | 1, 9 => 0xff803ff8041fc03fe187ffe063ff001ff00000038ff0779e000000000ffffe007380ffffffffe601981b0bffff806001ffffffffe00180180400000000000ffff0007fffffffcef8e000000003ffff87e1ffffff80000000000000fc0ffff807861e631001f8739f0e000000000000000000
  | 1, 10 => 0xfffffffffff0000e3ff800000042fffc70000003fe33fff800000000000000000000000000007fffffffff800000000000003800000000000000001ffffc0000000007ffffe1fff8e007c1ce00000387e1fe06607c2fffffc07c00fffffffff801e01c0f8e007c7ff1c000387e1fe1ff9fc7
  | 1, 11 => 0x7e1fe7ff803f00007fff9ff9feff0000000003f003f801fff8006f4e3801f07fc00000e1f87f80001f038e007c1fffc000387e1fe07fffc3ffffe000000ffffffffffffffe0038e007fffffc000387e1fe07f87c300001ff8000000000007ffe001ff3fffffc1ff03fffffffe000000000
  | 1, 12 => 0x1c7fe0e0038ffff1e0780780180e00000001ce00000007819806606c200001f07fc0000000007f81fe1f0fffff8000003f003f800000000000fc001ff8c49fc00fe007ffe66bff40000739f0e000000001e1e78673b1c7fe0ff3bfffff1fe7e67f99fbf801c700000db8e307018019005034
  | 1, 13 => 0xe3801ffffff0000e1f87f81fe1ffc00000000003fffc0001fffffffff000000f803f00000000007e01e0f071ff83e0003fffc781e01f80003c03ffe0073b603ff01ff800199400bf1ffffe00fffffc781e01f80783c00000000000ffff1e07ffffffe0f001ff801ceff8ffc779f999667ef6
  | 1, 14 => 0xe3801ffffc00000e1f87ffffe1ffc71ff80000dbfffc781e019005034ff801ff8c40fc00fe187ffe661ff401c77ffffff8e307799fffffffff000000073b6000000006665995bdbfe078c60003f03fffe01e18000c41c7ffcf803fffff1e07f87e01fcf071ff83e00fffffc781ffffffffff
  | 1, 15 => 0xff8e3ff8c490000e0181980660407ffffffffffc00000001fffffffff00001ffffff000000000000000003ffffffffffc000387e00000007c3e38000073800000e1f87f81fe1b080000000000000000000000000000fffe0000000fff0ffff800000000001f873ff0fc0fc0001fe1ff87f3f
  | 2, 0 => 0x71c0073b6000001e07f81fe1b0801c7001cedbfffc7001ffffffef4e3801f07ff60000e1f87fe5ff5fdc01f87fffffc0fc0001fe1e78673bff801f07fc0fc00fff87f81fe1f0c01c7001cedbfffc779800000000000001ff8c4900000000199a66a427ffffffffffc00000000000000000
  | 2, 1 => 0x1c0000f8000fc001e00007e0000f380007c0000000038001fe07f87c0e3801f07fc00000e1f87ffffffffffe38ffe312471cf8866000000000ffffe000000fc00fff80000000003ffff80000000fc387fe000000000007fe00003f03ff0007800001e003f0007fe0003f003f801fffffffff
  | 2, 2 => 0x71c0073b6ffff01e07ffffffb0bfe078c60f1ff03fffe000000000000000000000ffff1e07807e01e0f3fe078000e1bf03fffe01810610c4007e1ffffff03f00007f879e19fff8e00001ce00000387e0000000000fc001ff8000fc00fe007ffe001ff3f1ffffe00fffffff81ffff807ffc
  | 2, 3 => 0xffffe0073b6fffffffffffffffbd80000001fffc000000000007ff803007fc007fbe03fc01e78001f9c00c71ff83ffffffffc781e01ffff83fe3801f07c000000e1f87f81e01f0c00000c60f1c000000001e18798c40071c0073b6e38c1de67ffffffffc01c7001cedb8e3077999996656f6
  | 2, 4 => 0x38e2000c4900730019800066a0078e007c1ff00000387e1e00780703ff8003183c0fc00fff807861e0313ffff801cedbfffffffe000000000fffffffffff0000ffff80000000000fff801fffc0ffc07fe0000000001c7ffff8c7fffff1e0799fe67e4f401c7001cedbfffc7f9f99fe67efe
  | 2, 5 => 0xfffffffffffffff1e07807e01e0f071ff83e00fc00000000000000000ff81e3003c0fc0ffff807801e0303f0007fffffff003f801fffffffffffffe00000003f00007800000000380007c00003ffff8001fffffffc0e3801ffffc90000e1f87f9bfebf2c01fff39f0fc0ffc001fe1e787f3b
  | 2, 6 => 0xfffe1fffff8fff0ffffffffff9ffc0000701fe0000000781f807e07c303ffe00000003ff01ff80000000038e007c1ff0000038001fe00007c0007e1fffc3803f00007ffffe19fff8e007c1ff00000387e19806606c200000007380ffff1de07ffffffbd801c7001ffff8e3077999997ffef7
  | 2, 7 => 0xfffffce7c3803f00007f879e19ceffe38ffe312400000000000000000e071df073b6e38cfde67fe5995fdb8fc07c1ffc00e0387f9ff87fc7f3e3f1df07fc0e38cfdfe7f81fe1f0ff1f87fff0e3fffff81ffffffffffe3fe1fe7ff80000e1f87f81fe1f0ffffff39fefbfffffffff9f7e77ff
  | 2, 8 => 0xe1f87f81fe1f0ffffff39f0e3fffffffe000000000000e1ce0c08007000019818608427ffffffffffffffc7799ffffffef6fffffffffffe3fc1de7fe7df9dffc01c7701fedb8e307799f997e57f7fffffffffff000000007801e01c0c00000000003fffffffe000000000
  | 2, 9 => 0xffffff07fc00000e1f87f81fe1f0f8e007c1ff00000007819806606c2ffffffffc38ffffffffffffe19ffffffffffff03fffffffffffff87ffff801ffffc0fc00fe007ffe001ff3f1ff7fffefbfff3ff9fffffe77ffe3801f07fc0000000007801e01c0c71ff83e00fc0000781e00000003c
  | 2, 10 => 0xffffffffffffc00fe000000000003ffffffffffffffffffffe07f87c3ffffffffffffffffffffffe001ff38fff7f9fffb8ff3f7fffff7ff7ff00001ffffff000000000000001fffffff8000003ffffffff9990006f4007fdce7fbee38c1de66665995bdbfffffffffff8e33f7f9ff97fd7f7
  | 2, 11 => 0xffffff07ff6ffffffffffe5ff5fdfffffffffffffe33ff99fffe657fefffffff8000ffffffff8000000003f1c7001cedbfe33ff999996656f6e3fe1fe7ff8ffffe1ffffffffffec71ff83e00fffffc781fffffff83cfffffce7c38fffffffffffffffcec01c7001ced80e300798000665002
  | 2, 12 => 0xfffffffffffffffffffe665995bdbffffffe0003f003f801fff8007fcfffffffffffffff0007fffffffcec0e00001ff00000007e00007f8003ffffe007030ffffffffe0618118cbffffffffffc0fc387ffffe7fe7fbffffffff3b6ffffffffffff995ff8000000000000fc0001fe1e78673b
  | 2, 13 => 0xe3801f00c400000e0181980660407ffffffe0003ffffffffffffffffc03ffe007fff00000000000000000000070000e1b803077801810610c40071c000000ffff1de67fffffe00001c7739cedb8e307799f9f6657fe00000000000fc00fe007ffe001ff3fffff380003ffffffffe1e000738
  | 2, 14 => 0x7380ffff01e07ffffffb0b8fc77c1ffdb8e3077999996656f6fffffffffffe38c1de60000000003ffffffffffc00000001e1e000738ff801ffffc0fffffff87ffffffffff1c77ffcedbf003f801fff8007fce3fe1fe7ff803f00007f879e19ceffffffffffffffc3f81fffff867ff
  | 2, 15 => 0xff8e20000001c73e219800000000000007fffffffffc0001ffffffffffc71dff8000ff8cffe67ffe001ff001ff739f0e38ff0779fe1e78673be38003003c00000e1f807801e0303fffffffffff800070019990006f4fffffffffff0380000660618118c8000000000038e3077999996656f6
  | 3, 0 => 0xffffe0073b6e38c1de66665995bdbffffffffffff003ffe1fffff87ffff81e3183c7000000000000000003fffffffffffffffffffffffff800e3f1df07ff60000e1f87f81fe1f0f80007c1ce0000038781fe06607c2007e1ce7fb803f001e7fe79f99feffffffffffffffff87e1fffffffc3
  | 3, 1 => 0xfff1dfffff6ff8cfffe7fffff5fffffffffffffc000007819806606c2ffffe000000e38c1de60000000003ffffffffffc00038001fe00007c0ffffffe7ff8fffffffffff9ff9feff1c77ffcedb8e3077999996656f6fc001ff80001c00e200199a0004238e007c1ff038003f7e1ff97f87f7
  | 3, 2 => 0xffffffffffffffffffff879e19cefffffffffffffffff801ffffffffcffffff07fc0ffffffffffffffff0ff0007ffce03f003ff81fffe607fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24f1c52f3b6820811004445115293fedb7ff6a4bf6d7fffffffaa87fffffffffffffff6aff457fff55fff24924a9495b7fffe0241ffffff800ffb6dffda92fd20ff457ffe001ff3fffffffffff6b7fe7ebff5ffffe7497e108480027f0462fa828a00c6c93c714bcedb8e30f7999996656f6
  | 0, 1 => 0x6db5eeffaaa8aa0d6f6c38eb4312471cf086666699a909fffff084a00ffffffffaaa8aa0d6ffffffffffff692be501ff5d57fe4497e1ce7c3827f0462ff879e19ceff0927fe424bf483f915fff8007fce3925004a004895e9faaa80aa0d0ffffffffffffcf38f799dddf77ef6
  | 0, 2 => 0xebfe5084a006ff5efffaaa8aa0d6d0448701f000024100abe007807031c6daffb5ffb76a1605557f55f2f093c714bcedb0a30e7899916656e6fffffffffff924a1100555755f293ffffc212803fffffffeaaa2a835be3925f07fc04895e9faff81fe1f0edbe7bdfdffe49284401555d57ca4
  | 0, 3 => 0x24f1c52d292e38c3de66664881bd925f8721f0009fc118bfe0a78071b6db6d5ada9200007f6f8000001ffff09256a424bf483f915bbb0007fc03db6006f6d02df01ba8001ffe00ff09242095b7f483f914aaa557b58b681ef7b7ffd80fb9d057d75ff39125f8529e0c09fc118bfa1a68473b
  | 0, 4 => 0xb4208f79092fd20bc447ffe001bd1b09277a424b9481f915f9f0007fc1c6daf835c0b76a160555295412609caa94a736f854cf17399919aef5389c65d738954e62be3661b98bb2adbe7bdfdffffffef7d9ffffffef6fc249080000fd20fe452aa8000d638e497c16a012257a7ebfe02a87c3
  | 0, 5 => 0x24b0c52f392e1843de66665981bd925f8521e0009fc118bfa0a68071be0493f010ad4a4ae8407f8001ff024924a9495b76b7e0241ff5fff80092492a5256ddadf80907fd7ffe0038e4941f28fd2257a7eaab5aafb67b681e3783ffd80fb9d007d61fe393f9b6ffed7fffffffb55ffffffffc
  | 0, 6 => 0xe3925c07e004895e9fafa81ea1d0f9fcf54beedbae77f7fbbb96ed7f720904004200408429e22200880909b7ff56beedb9ff1ffbfb9b6e57fffffffffffffb7fa572ffd7ff5fefc93c729519278e30f798cccb32a52ffb6d084a00fdb5ffffaaa8aa0d6f80007c042012003a101fe00007c0
  | 0, 7 => 0x92492a5256dffff80907fffffe002dbe78010803fffef7d8aaa2a8252b669af7b5ffffffbcd47ffffffbd3aed94212801b6d7bffeaaa2a835bffb6dffda92d895f9faffd6aa1f9c93c714bcedb8c20f5119994456f4e3925004a000000010000000000024800a941124600e004046491a800
  | 0, 8 => 0x497e1c87c0027f0462ff829e01c6ff0927fe424bf483f915fff8007fcdb7e3ad4c493ff3c63fb9bae6ac6c92c314b4a4b8610f7999992206f624f1c52f3b68e39d319cccd3356b7f09256a424bf483f915bbb0007fce3925507b804895e9faee81ba1f0c93c700108038e30f798888220252
  | 0, 9 => 0x497e139c9c727f0462fad2eb46e7c71b68fe07fedda8581415f8578bc927026370713b83843661e38738cbf0927fe424a425442eb555aa84a7db4f3ad2d6dffffc299ffffffe42525f8739f0e12916a3414b452e4601449af7b5ff924a1000555755f291544ef07f01e426940abe01f81f07
  | 0, 10 => 0xfc249ff9092fd20fe457ffe001ff3ffffc21280249284400000000000fc249ff9092d800f8407fd6001f91b7ff56beeda9fe15cbfb1b6c57bf6dffd084a00a7f8572fa828a00c6f8e497c1ff0094801c1554a5504984906108080000004209800000042493c714bcedb8e30f7999996656f6
  | 0, 11 => 0xf7b5ff00000000555755f2938e497c1ff012257a7ebfe07f87c324f1c52f3b6c28c39e26645995b9adbe7bdfdffffdaaf511fffd57ef41401af7b5ff900a1000555755f292dac33dfdf4bf6d6f7d9fffff86f6fcf5d084200ffacffe72aa8880d68908214a424b8400f1119990006f4
  | 0, 12 => 0xebfe5ce7e386ff5effffaf9eb9ded04484012000024100aaa002803031c6da0f803fb76a1605007e01e0f3f0927fe424a400040015558004a4fffffffffffffff91907ffffff293fffffffffff6b7fe7ebff5ffffe7b681e3183c7d80fb9d007861e63138e497c1ff0000000401540550480
  | 0, 13 => 0xa2904f077c04895a9f27f81fe1b08f09217e424bd480f91599f8006fcffffff87fc0ffffffffffa9fe1f6eda078000803603ee7400a0028040e3925f07fc04895e9faff81fe1f0f8e497dffffd2257a7ebff5ffffe71c6da5f90bfb76a1605007e01f2f3ffffffffffedfe95cbff5ffd7fbf
  | 0, 14 => 0xb681e210345d80fb9d007861e61038e497c1ff012257a7ebfe07f87c36dffddeffbee7fc7feffe7df9dffc01c0109c0c08e001099818604632b6f9ef7f7ffffffbdf67ffffffbdbf9b6eb495b7fffffb55ffffffb58497e1fffdff27f0462ffd7ff5feff9fcf7cbffdbae77f7fbff97fd7f7
  | 0, 15 => 0xffffff85a80ffffffffffa8aa1f6c71b68200002dda8581400a000018fefdffff7fffffffff77ffffffff800000000001b6d6b3d8aaa2a8252db061ad0c401c31c219999a66042525f8739f0e09fc118bfe1e78673b497e14a783027f0462fe869a11ceffedb7ffff4bf6d7fffffffff87ff
  | 1, 0 => 0x497e1ce7c3827f0462ff879e19cefbfff4212803bff7fffeaaa2a835bfffff084a00dadff9faaa80aa0d0c71b683e00fedda8581401f80783cfffffffffffffffffffffffffffffffffc21280249284400000000000497e1defdbe27f0462ffc7df1deff8e49681bd012257a7ebfe07f8343
  | 1, 1 => 0x48241ce1010252046057878001ce3fedb42128036257e7eaaa02a8343fffff5afbb6ffffffffeeedbb5ffd75fef3ff0fedfe958bfe1ff87f3f086c00e00382760060500780180e38e497c1ff012257a7ebfe07f87c36dffddeffbea7f8572ffc7df1deffaed97f9ff41b6d7bfffffe7f87fb
  | 1, 2 => 0x497e18c6c2827f0462ff879e18c6f8e49781fd012257a7ebfe07f8743e7f3d004a00eb9dfdfeaaa0aa0d4c0124bded7fc09280001555d57ca4fffffce7e38fffffffffaf9eb9deff3d77ffcedbfeb3ff9dfffe657fe497e10e483827f0462fa878a18ceff5fa7fff2ebffc3f9bfffff867ff
  | 1, 3 => 0xfffffffffffffffffffffffffffff8e49741fe012257a7ebfa07e87c3fc249f81080fd20fe457fa8001f636dfcfbdf5f7ffff1afffffffff3bfffffffda92fffffffffffeaa1ffc00003d8d7e0000000015545564a020904507380408429e26601981b086030834002451880804006802808
  | 1, 4 => 0x9500ba8000aa000d25f873960409fc118bfe1e28073bb6f9ef7d292ffffbdf67ffeaa1bda48008840104600e0040060818800b6f9ef7f7ffffffbdf67ffffffbdbaff97f9ffe1bfd7bfffffe7fe7fb497e1ef7c7927f0462ff97be5bcefffffc3f28fffffffffeabfaafb7f
  | 1, 5 => 0x1449a01802f924a1000000601e0136c38eb43124718b0804666912908db0e3ad08001c73c219999a220427dfeffdffffffffff7fbffffffff7e3925c07e004895e9fafa81ea1d0c06490012800000004aa00000000349361ce7c1025b0462ff879e01cef8e49501e8012257a7ebaa06a8743
  | 1, 6 => 0x24f1c52f3b6e39d3dfee665bb5bdfffffffffffe49294c27555d57dadf3db7004a00ffffe9faaaa8aa0d0d24d8739604096c118bfe1e28073b1c6da0d002db76a1605007e01e063effdc212803ffffbffeaaa2a835b1401a018007900a1000000600601248008840105601ea3400e0838840
  | 1, 7 => 0xfffff084a00ffffffffaaa8aa0d6ffedb7ffff4b6257e7ebff5ff87e7497e1ce7d7d27f0462ff879f5fcec0000000000030c70866222088109ebb65ce5a106db5effffaf8aa1defcf6dfd5ffb7ffffa7ebfffffffc3e3925f05a804895e9faff80aa1f0ff9b6c200003fffffb54aaa2a8358
  | 1, 8 => 0x49200002d276a0605002801e0638e497d9ffe12257a7ebff47fe7e3e3925505a804895e9faee80aa1f0f8e4970168012257a7ebea02a8743fffff084a2dffffffffaaa8abed6c93c714bcedb9ef1ffbfb9b6e57ffebfe5f87fc06ff5efffffa9fe1f6f4d6ce95b5b7ffff02ebffffffb03
  | 1, 9 => 0xfe24bff90d3fd23fe557ffe063ff1b7ff42128039ff1ffbea8a2a035bfffff587b80ffffffffeea9ba1f6fffffc27281ffffffffeaabaa9b5f92492a5256dffffc6bfffffffec6fcf6de95bdb7ffffa7ebffffffb43000000000004805a8d002800a010125f8739f0e009000001414506420
  | 1, 10 => 0x49965084a000000432b800000042fffdf4212803fef7fffeaaa2a835b00000000000000000000000000003800040000012003a100aa000034000000f7b5d20000000055575412938e497c1ee012257a7ebfe06e87c3fffffc87e00fffffffffaa9ea1d6f8e497c7ff1d2257a7ebfe1ff9fc7
  | 1, 11 => 0x497e1fe7df827f0462ffd79f59eeff0927fe424bf483f915fff8007fce3925f07fc04895e9faff81fe1f0f8e497c1ffb52257a7ebfe07fffc3fffffad6f6dffffffffffffffed6f8e497dffffd2257a7ebff5ffffe700000f79092000000005556001293fffffe1ff03fffffffffea7f87db
  | 1, 12 => 0x1c6da0e0038b76a160500780180e092c314bce4b0210e7899916606e600000f035c0000000005501541203ffffc212803fdabfd14aaa000358fc249ff94dbfd20fe457ffe44bff00000318d0e0000000014145064203cfde5ff3bff7ee3fe7667f99fbf8118600a00da8c205010019005034
  | 1, 13 => 0xe3925f2ffd24895e9faff81fe1f9e4924a9495b7fffe0241ffffff8000000007803f00000000005601e09071b683e004adda8581401f80003c03db6006b2402df01ba8001bb400ff1b6ffe42fedda8581555f807cbc92492a5256dffff86957fffffe06093e794bceff8f38f799999667ef6
  | 1, 14 => 0xe3925f7ffd24895e9faffd7fe1f9c71b682a00dadda8581401b00503cff269ff9cd2fd31fe5dfffe661ff493c73dfdfff8e30f799dddf77ef60000052b1b6000000004445115292da078c60a0b603ee7401e18280c45c6dbcf903fb76a5605787e01fcf071b683e00fedda8581401f80783c
  | 1, 15 => 0xdb0e3ad0c491853c018999266a407ffffffffffe49284401555d57ca400000f7b5ff00000000555755f291b6db56b6a480001e5aa0000007e7e3925f07fc04895e9faff81fe1f0d24d8421200096c118bea0a28031bfffed084a00fff5ffffaaa8aa0d6d25f873ff0fc9fc118bfe1ff87f3f
  | 2, 0 => 0xb6f9ef7f7ffdadfb9f27fd7fffb9adbe7bdfdffffffef751ffffffef4e3925f2fff64895e9faffc5ff5f9d25f87fff7fc9fc118bff5ffd7fbfffb6df87fc0fdb5ffffffa9fe1f6edbe7bdfdffffffef7d9ffffffef600000a5044900000000111244a003ffffffffffe4b6944abf55fd7fa7
  | 2, 1 => 0x1c2480f8012b5201605007e0000f388007c0d7012257a341fe07f87c0e3925f07fc04895e9faff81fe1f0f6c38eb4312471cf086666699a909fffff084a00ffffffffaaa8aa0d6fffffc212803fffffffeaaa2a835b0049200002d024a0000000001e003f0927fe424bf483f915fff8007fc
  | 2, 2 => 0xb6f9ef7f7ffffffb9f27ffffffb9ada078c60f1f603ee7401e18798c400000000000252006050028000062da078420e1b603ee7401a10690c4497e1defcba27f0462ff879e19eff8e49541ee012257a7ebba06e87c3fd369ffd892fdb0fe6ffffea01ffff1b6ffe42fffdabf915fff807ffc
  | 2, 3 => 0xffffffffffffffffffffffffffffc000000095b40000000000055780001db4006f2c02dc01aa8001f9c00c71b683e95fedda8581401fd5783ce3925f07e804895e9faff81ea1f0c00000c6071c0000000014185188424f1c52f3b6e38c3de66665995bd997cf54beedb8e71f7bbb996e57f7
  | 2, 4 => 0x30a2000c4900530018800066a0078e497c1ff012257a7ebfe07f87c3b680c3183c2d805b9d007861e0313ffffd6beedbffffffffbbb6ed7ff6db6d5ada9200007f6f8000001ffc0f6d801bdb40b7c06ea0007ff8031c6daaf847fb76a1605117e45e0f093c714bcedb9eb0ff9d99b6656fe
  | 2, 5 => 0xfffffffffffb76a1705557f55f2f071b683e00fe49284000015807824b681e3003c0d80fb9d007801e0303f0927fed7fff483f915fffd57ffcfffff084a00b7fa572fa828a00c6fc924fd4d7b7ffffa341fffffffc0e3925f57fc94895e9faff93febf0d25fcf39f0f49fe918bfe1e787f3b
  | 2, 6 => 0xfffedfffffafff5ffffffffff9ffd8649741fe010251a7abf807e07c303db6004a0002df01ba8000aa000f8e497c1ff012003a501fe05507c0497e1fffcba27f0462ffd7fe19eff8e497c1ff012257a7ebfe07f87c3b6f9ef7f7ffffffbdf67ffffffbd893c714bdfff8e30f799999777ef6
  | 2, 7 => 0xfffffce7e38b7fa572ff879e19cef6c38eb4312441080000444912800e4f1df2f3b6eb8cfde67fe5995fdb8fc97c9ffc1ae57b7fbff87fc7f3e7f3df07fc0eb9dfdfeffa1fe1f4ffdfeffff7fffffffbfffffffffffebfe5fe7ff84ad5e9faffd1ff9f8ffffff7bfefbfffffffffbf7ef7ff
  | 2, 8 => 0x4895e8faaa80aa0d0ffffff39f8e3ffffffffebe7ae77b490e18c0c08047042099818608427ffffffffffffffef7d9ffffffef6ffffffffffff7fe7fefff7ffdfffd97cf74bfedb8e71f7bbf997e57f7fffffffffff92da512afd57f5fe9c00000000001b6d7bbfeaaa2a835b
  | 2, 9 => 0xffffff87fc0dadff9faff81fe1f0f8e497c1ff010210a789dc07706c2ffffffffebaffffffffffffeb9ffffffffffff4bfffffffffffff87ffffb6dffffd2fd20ff457fff541ff3f7ff7fffefbfff3ffbfffffe77ffe3925f07fc00090412afd01f41e0c309202a00480000581400000003c
  | 2, 10 => 0xfffffffffffff6aff457fff55fff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff7fbfffbbff7fffffff7ff7ff00000529092000000000000001293ffffd6b6a4bffffffffbbb2a87ff6dffddeffbee3cc3de67675d9dbdbfffffffffffef7ff7fbffdfffff7
  | 2, 11 => 0xffffffafff6ffffffffffedff5ffffffffffffffffbbff9dffff77ffefffffffda92fffffffffffeaa1ffff3d756bcedbfeb3ff9dbbb6657fefbff7ff7ffdffffefffffffffffee79b6abe95fffffe5a55ffffff83cfffffef7f7dfffffffffffffffdec03450018c900a300688000665002
  | 2, 12 => 0xffffffffffffffffffffffffffffffffffff6a4bfdabfd15fff8007fcfffffffffffffffd7bffffffffefc0e49001bd00025406ea0007f8003fffff4a7a30ffffffffeae9ab1defffffffffffffffffffffffffffffffffffffbb6ffffffffffffbb5ffc0000000000096c118bea0a28031b
  | 2, 13 => 0xc3021a00c400811c0189980660407ffffffffffffffffffffffffffff03db6006f6d024a0100000155e00092070420e1b0030e7001810610c4b6f9ea5676dffffbdf67fffffe949b3d777bcedb9eb1ff9df9f6657fe000000000006d20ee452aa8000d63fffff396843ffffffffebe2a877b
  | 2, 14 => 0xb2d96f577edffffa9f27ffffffb0b9fcf7cbffdb8e30f799dd97756f6ffffffffffff3ce3de67777ddfbdbffffffffffedda95c15f5fd57fbcffffffffffffffffffffffffffffff3d77ffcedbfca3fd15fffc457fcebfe5fe7ff827f0472ffd79f59eeffffffffffffffebfdbfffffd7fff
  | 2, 15 => 0xdb0e30808001c73c21988882204264924bded7fffffe0241ffffffca4fcf5dffd292ffacffe77ffe881ff9b7ff739f8e39ff1ffbfe9e7a677ba28043003c04805a9d007801e0303fffffffffffcd28f511dddd57ef4fffffffffffb3ca15267577d5fad8000000000018610b398888220252
  | 3, 0 => 0xfffff5afbb6f3ce3de66665995bdbffffffffffffffffffffffffffffb681e3183c7900a11000506146213ffffffffffffffffffffffffffffe7f3df2fff6ca9df9faffc5ff5f9f82417c1ce012213a789fe06607c269fe5de7fb867f46feffe79f99feffffffffffffffffe7ebfffffffe7
  | 3, 1 => 0xfff7dfffff6ffbdffffffffff5ffffffffffffff4b38e789dd5f77ee6fffff084a00f3ce3de6222088094bfffffffffff692be501ff5d57fe4ffffffe7ff8fffffffffff9ff9feff3d77ffcedbce30f799ddde656f6d8041ad00001c20c201199a0004239ecb7cbff4ba657f7fbff97f87f7
  | 3, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffff55ffffffffcffffffd7fedffffffffffffffff6ff2d37ffce4bf693ff9dfffe607fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 114 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 114 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 404 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 404 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 404 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 404 then wireAt i else 0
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
  | 5 => 2
  | 6 => 74
  | 7 => 521
  | 8 => 491
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb5a438f12e822a28
  | 6, 0 => 0xe5a556e7e07aa250de85a214de205856d7cb8dcdd7c26d99d3e2b594cf6bfe84cc1efc21cb60ca63c652374cc2ae5ccec086036dbae0d16bb8853f15b5a01d5fafc50867ab213287a5478497a4cb5813a4959035a4690bd4a22cb02e9ebc12ac97e58d3b94065dda938c9a7a92db0f4487e1ab9c858761a285363adb852ee43f838b0de77a3be3f4707902186b41256469114d6468dd4b4b657fc7c15c2e1e3b57c42faf54ef8a6952b2e2e95295406f5000b13c4b25288048f99187444ea30f42dd8746320dc6cd2ff423bb2af2173326ba5b1921c90fe41eeb2e00163fc7ea0eda84b20cb49cd00a5a52d605e72f2203eaa7e103ded20403da00aa0203faaf
  | 6, 1 => 0xfb1764fffaeb5ebcfa3e9f97f9515d1bf7fff600f4d521a4f27ad7aaea844cc2e76ca54ce60598ab
  | 7, 0 => 0x1c71e4881bff38e11ac69b8f19edad7f199e9be81935201219011df91776b7401677a176162b9d13162a77ff149189b6146ac20b1467593813a9910b1320f996130dea1f130cb9c8124bebdf124b489e12373fbc12344f22120d0f3e120bfa3c11ed677b101631ce0f682ec40f6354fd0f3ad1d20ea94ab10e22d6b90dac57240d69f8b30c7697f70bcbc8620b918e6c0aec1de60ad2e2880a8910280980b3f909717e68091783d60891d3ec07c4f17b07689f950742001e072f7f9a06702c4b060a6a3f05d205cc05adbcb60587632c053fd1390469870f04311bd2031edbc602dd727602a5da0702608f5601d9bbc60104198300bd3370002483ea0013caee
  | 7, 1 => 0x3843d314376dc58936fff84636e9b4de367418e33633f712358f61dc347febe234169700341521d833af252d3315346132f7a62632efd1de32607e9c31e4095e30fdb59830be633530166e862f89bf642f3605002f2ce4cc2eae8b412dc2dfc42d3c4e342ce16d0d2cbc7aba2c8aa4522c5edd722bf013192ba14e5f2b6264c42b4d2cc72b03cfe62ae907422ae324b12acf5be02a6230c02a17e7e3295b615628a985ec287facfb27c49a3a27b9894f27531fb926fc55d826cf67d3265d7657262484ad2616ccf424d1ae5b2490f63623ca3ab3237cdf75236a0c9222ee04ba22bcc22e22a62f72228d49a22277646120e5525020a9d5a31df284521caf0186
  | 7, 2 => 0x5c6f06355c539b3d5bb5aa935bac8a5f5b4549cd5b233ba35a9e3d925a659f5159b50b9859a76ea159775ad4586e969a57ccd25a57a5d131574f017356b5173b55e5f96d554b87375476faa352ffcd5b52d7e4e851bceae651b27c0b51234980508cb8124fa73e7e4f3dc68f4e04f6154bd606374bb054c54b49022a4a9e88914a3c541249640b98494dc8ea494aa0a1485aadf04763d51246a7880d4634331745553f8844b8afa143c02be1432590b942d1484942ce48124238d4a8421dfd193fa462ac3f4cc78b3ef440913ed82e5f3ecaee313da1925e3d6d90453d459d153c5a87423bf15eaf3b9456193b762e9939b5888339a231d3398a3a2538b4604b
  | 7, 3 => 0x7a7d51517a4dbe1a79f6d08479d4591d79a807f87966c62c78273e627713c9a17708dc6a76e2be9a76547652759e0618746f70fc74371f617318b35072e38dfd722f1a6071896e7e6fea429c6e295eb96daa3f1d6d5c74a76d0275426ba5a53a6b7f01cc6b73e6246b606f4e6b56c2126b04a4196af5956d69745b96695656b368d49d9f6884b0f467fe43646770f19465a3f96a65a2e46864e7d4c564b2fce36495105d6464774164243833641f1403640b0b2163e0daa362fb681962ccf2c4626fbeda61c56d4a61c4ca0961b2090b6143415060fd27c85fbcb2695f57bf115ee1b02f5ec9502f5e542e935d8b50955d81b6995d6411ef5d2738d75ca815a8
  | 7, 4 => 0x9adddd159ab3a5e79a552cae9a29e4b09986d3b09845fb4397033c9d94d946b693eac5e89213dceb9113a2ba90fc68cc909eb9968ff1716e8f7116658e9fe9448e51afca8e446f9c8e40b9f28e1ce3428d5a4e2c8d49539b8b9e1faa8b313f378b02c9b08a6c67b38a0b030f89e3b78289a815928943d5b088db1f0e887a3a62881bae0987ef607b87c8eeca87c41d7086d2dcde8698f6258676c0da864f6fe985ad787d848f9194847892e4846045eb841c76e082f8317e8159c9f08158cd258110468180b06233802b49f2800163fe7f16c98d7f0181c57e4b713b7dd0fff87dc3de7e7d996a0c7d6d98b07d3b79e17b92d5907b6994847b4e07a07b3f2012
  | 7, 5 => 0xb6b87180b60de1c1b5f12616b5c738d6b5a4d64fb40f1e9bb40281c5b3ce7facb398956eb363f10bb28eac9cb1bad7c1b12b8a76aedc33f9aeac7f4fae996afaae42d19aadc0bf04ad832c2ead3007c6ac9d4b7eac5bd2c7ac523555ac484c9dac2c6002ac013418abd70eb2ab8d39dcab4a57d0ab405b92aaa477dfaa1d5a1ca9873909a890d603a84df81ca84c7657a7732e94a76b286fa728727da66ecf14a668c145a5475634a53e5d47a49e2640a454e127a39e8759a355d875a323c780a28f9fb3a264db11a257c8cfa11191f4a0c97d86a00816c69f6208409ef1b5419ee8402f9dede79d9dbfc3e49d693aad9cbc98229b67fdd89b3f56e29af1e59d
  | 7, 6 => 0xd9616ea0d90dbaecd8c49050d8c02ba6d8b3a6c1d84007e4d716ea4ed70629ebd6cee20ad69cffafd64c5e49d61abb1cd5f63ab4d5f04245d59ba571d4efb751d43ee6d4d411b917d4035e0ad3eace02d3628168d1a91410d11087f0d089b05ad02833bacfcce651cfa4cb5dcf0f4546ceb9b6ddce143b7dcdd53e1bcdb5eb8acd3d5fe9cd12eb77ccf611f9c9783d58c934f044c83e3575c639282cc555c0e3c45af3f8c24e5a2fc10ff2eac0c9db77c07bc497c047c27ec03691f8be32d5b9be31eb63bdd8f3b1bd343ab3bd0f724abcd86f7ebc09f5bcbbd88bbfbb45732dbad5d967bace1b3bba7e2584b7a1f54db777c4cfb7599c14b73af671b710088c
  | 7, 7 => 0xfb48ea22fb44f4a7fa838ea4f80b89c9f7ae3510f72cb833f5ef30d3f5aa601df55246cef494a606f3fdbfd7f29d48ebf264f621f0cb14e4ef3c85c6ee9f484bee587d50ee232b98ed3781dfecfb6a2aecc76811ec3446d8ebcdba36eb81f638eab87239ea86bbddea6ddddfe88adf22e69c1567e618b202e5fdd998e2989782e270f368e144e1cae0f0d7fce01c9ac7e0183b01e0103df9dfb3d40ddf9f142bdf752a01df2f56a6deea97d0debad3e1de495e59de096a95dd85be9cdcd3cf97dc9f5b07dc3ecb7bdc2f9540dc1e7956dbef145fdb9571fcdb640746db57c61adb19108ddb17a115db126aabdaeafa2fdae8fa02da208f12d9ec8cf9d969bdae
  | 7, 8 => 0xff8e117afe2600bafdb3b671fd902d83fd5d2f32fcef2995fc792c06fc72c2dbfc5978d2
  | 8, 0 => 0x20d53b2f209f67771f521a9e1f233dd11d6cc1251bfa5e071aea0a4d1ac0a6871a8a871e1a19358c19d9378519cec221194af0fa17beeb92179e92531795e897168f19c1166637bb165c071915d5932115c9f8f41467593813d5d67113753dcd13741cbf12afea6012859ef0120d0f3e1207000811f56dd81134d98b1133706110fb98ac10cf47f70fccaf800f3fa5900f0eb80d0e0eabe20dd52f760c773f860c0d30c80b0609310a944c7d0a7c280e0a79ceff09de22d1089092cb0833f081078c2302074f616d068a02260636a78e05dedabf0542e9eb053879fc04d926380335e21d02c61e3b02aad2c502364b0c01dbcf0800e490f200e34df10028e6e6
  | 8, 1 => 0x40cb005240c7e707404bf1993ff68f7c3f3c68383f2f8ff33f2081f13ef803273ebff62d3e8e344a3e70b6583d5b38783d4653de3d421e443cecc7523c82caf53c1a0eb13ab903833958a0f3394fb8b43828b640378e462f375cae673674907335758c3a353ad8eb343d60ba340a2dc33380ffa7326090e2321af59831e4c1ee31cd2cc231caa44b316d48f43157935130f8a7682f2a78582eaf12402e8161812de250752dbc729b2d85324f2c6d94d32c54b4db2b6edaf12b61d0852a92cbe42a134ad9299e18fb298a64c92946da2728c93b4a281f543527b71d742788a41f264ef7d724ebbc02247c3e7f23c8f7f12337f35b22a83ace227957f722081eaf
  | 8, 2 => 0x6379968f62c0d36d623d59bb61ea5a3f615fcb71611f4c956067bfc35ffebdc45faa0f485ee1b02f5e46c38d5dfdfb1f5d9313835b0107145ab1743c5a9e160e5a04d7e2599a7f125985c23758d9d417586cdc5d57b36da457071c3856cab36256bc14ea55ca6f1f55c416e954faa4b653a138d5536d36bc53064a7252d9dbb35288adbf51e8ca4850a5f51e4fb656414f47666b4d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4b8bd0864b68370a4a3e12424999d4f8493fdda948812873485d335648262bfc4732c7a1467d24f346710d204518904744bce07c44a1f9124464ac9d4328eb0143007ac4426ce24241bedf3841579f7d4127055141063c87
  | 8, 3 => 0x7e6dab6a7e66cd0b7df89e587d8efbe07d7af2fe7cd1c3137bf5a68f7be7163e7be224367ba151157b9511f57b34b1e67a915ed17a73dcc579eed83c77e7dc9d775fe21d76f5200b769239d87656ba3b762e800a7610422375d9148e758352767546e97a7524f8867506df3b74b531aa748f851c7432ac4a73f5bfea73d6544573ce2ab673c806ee737eae2a723112c2712eded371219ea570c409cc709007b36ffad12e6ff842d26fdeeb236db13d6a6ce1db266ccba2d86c7230226be59fe46b6945db69a020e96992b6f7696c7d4d68cac957687be4eb6673a3f3661c891c65b7cff065a9e554658d4dec657e3cb1653f837664fe0ced63edca6b63e0daa3
  | 8, 4 => 0x9c702a6a9c2db8489b2729919a6fb15599563c299953801d973ed5bb96f806e596d0746a96bfd52d95f6170295cf9faa95beaa3695a5e4029575775e94ba15be93ed392e936e5d7d92e93b1e92e0a5cc92b76c1d925f47ca92271bc39222e770920cf37f913ca0a8904481bd8fd5b8278f50254b8ed83cbc8ebcff4e8e6174548e53f6198e51afca8dbb17a38d6ad0bf8cf9d90f8cbc55858c564a1f8bfe1f158bf9ac1f8bd5dd3d8a80765f8a5c00318a31c075890870db87d44ae6878bfb77873abcfc86ca8c498584a56f85618e778552cf1784a4eb09847d64f584515c6283f51b858335bccb8245fc6c81a96b4a81825f16817a4a4980f86743805cdfa1
  | 8, 5 => 0xc28895cfc2838668c25b793ec23db30dc2054b3fc1c7c6d9c1a17268c1162fb5bf932072bf604b5fbf203be4beaa9bedbdadf2e6bc61b383bc493651bb57e24fbb004d94baf6b536bac7e909b9797ea2b91526ddb8d96746b8c5c946b8acea46b8a6039ab87c35b6b54ee1f2b5416367b359fd8cb2f317fab29d1a79b1c03c6db1b9b89cb1835a13b074c118aec60e88ae0204a9ad2b887fac36fad4ac040c56aba72f48ab8343f3ab74272cab5143c1aae6729eaa8f5ebaaa179779aa0ea173a9dcb0daa9167427a87d0737a7b45779a570bcdca54897d8a390573ea31aba40a2856c09a02f27be9eb0b8559ea809f79e7fde839d88b8ae9d5b548d9cc887c4
  | 8, 6 => 0xe98d012ee90c618ae87f2d23e7484ecae682d354e6593239e548998ee4c3df4fe3e7eb29e39c45fae2699555e25122e0e1b418c1e04b7191e02ff8c6dff6d8e6dfdc66f4df995cf2df7e4a35df632782df3041e7def13f23dec9a6b6ddcd7784dd4e61d9db9620ccdb22e5a3db194a79d9ce1a0cd8bf007fd8a178c2d85ec19bd5785759d4950c5cd3803890d2ffd68cd2ef3c3dd170931fd134612bd12c9509cfe73cd0cf539ec1ce88a557cd087d4bcbf8a2e1cbc2a3a1cb56f0a8cb56e80ccaea6e3dcad798a1cacc134fcaada87dca5fb61aca247a61c93813c2c8056c20c7b2b977c749d4ecc6961c3bc5d12534c3fbbc62c30c1d85c2f82f95c2938dd3
  | 8, 7 => 0xff4ee851ff42f187fe120a71fdae81a5fbb7c077fbb07c3ffba678c4fad91c3efa8ae9a3fa15893bf9cf5244f98822def9305a69f8213c27f6ba45b7f6b1a46cf65a6128f50052a3f4eb2b32f4ea3e47f4d53b27f4062968f3b5d1abf3481209f2d2750bf2721ab8f11ca230f110d2ecf0ec9208f0cb414af0ca0198f09436cef08bbb4af023cf4befa70086ef56e089ed560f72ed4cb68ced407379eb937f53ea6b2033ea52f08fe9b0e5b2
  | 9, 0 => 0xf4ea3e47dec9a6b6c2f82f95aa179779a31aba40227957f712859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa08080016101000242020000840400070808000610100000002004204040000003801041010000000a0000000800000030000a101000000060042040c00000000000000484208402003104100082081000c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x4c118c232880218461090200802008c6008821
  | 6, 1 => 0x802180000082108c26004c2004003040110841
  | 6, 2 => 0x10080210421
  | 7, 0 => 0x6a88448c8122d2b29ca55b94d62ceb510e522507
  | 7, 1 => 0x690650a1055ae243bd4b02d3022de653def58c07
  | 7, 2 => 0x291ea5300d214ad5816d12893129257156459572
  | 7, 3 => 0x56b7a412528b15955554d55814ea535813d14d
  | 7, 4 => 0x5058f7bde59a9443916b534af64e6a59c805bced
  | 7, 5 => 0x2358552de75bd452b94f9b8ef5154a5164f7bce6
  | 7, 6 => 0x79e2a89a4b092b053deb536093ace97916a39567
  | 7, 7 => 0x53d4b3a9456a8a13b90d59d5229c277964a43941
  | 7, 8 => 0x7a08a49d326c52b4bca6541cb5296ea11643d224
  | 7, 9 => 0x3aa855a96b716896166b7b2a14848722e25590ea
  | 7, 10 => 0x7adea5c1657a9ea408e450d4b239ed594eb70cae
  | 7, 11 => 0x3a52a395ce5114b69484548cc8cc874a94788545
  | 7, 12 => 0x6a9660264189e85841695864b429230b5053ad6d
  | 7, 13 => 0x33cf02246b395a252c266b48c3100b415ca594ea
  | 7, 14 => 0x5cced554eb5be6b2114d8ad4b21d672296b2d288
  | 7, 15 => 0x594604a8aa3cc2aa04e73a86c62dea511ef3b54b
  | 7, 16 => 0xf5280a5b453
  | 8, 0 => 0x3a54a7ad7453def7954a2a8ae49d6a6914f7ad72
  | 8, 1 => 0x695876c9656a5af3a5aa8adeb6bdeba41ef529aa
  | 8, 2 => 0x59ce77a8f06ac8fa3daf7bd6f7bde462c87511ee
  | 8, 3 => 0x4ae077b14b5352551d473b4f373d6b5ad4da464f
  | 8, 4 => 0x43d722bde72bd0a2ad516d14453d70694ef7bdeb
  | 8, 5 => 0x22e0a390ed93e875b0ef239475bd4f6a9c57bd67
  | 8, 6 => 0x5a1f07b1ef5cd6d395ef43da77ad7171ca73bcaf
  | 8, 7 => 0x61564534afa3d646bdea3cd4d5c5eb690ea5b549
  | 8, 8 => 0x7bd4a2ad6f7d1eb6bcea42d675956b534e7295e4
  | 8, 9 => 0x7a9a76b5a5594eb3a8e451565291ab2a5b37a98b
  | 8, 10 => 0x6a54f2ac8499d442bde423da479d4f79d8a6a909
  | 8, 11 => 0x52dea6cd2d5156b245aa7a0e53a9657a9ef3ad4b
  | 8, 12 => 0x3b54f6bd2f5acea53df542dad4bda953d6d4bdef
  | 8, 13 => 0x39d52539a469c893c8e93b5f32adef51caf7bdea
  | 8, 14 => 0x51de78bca97ad6b5424a5a9ed7ad649b88a52d6f
  | 8, 15 => 0x3cef8bd49528f0
  | 9, 0 => 0x3def7bdef
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 7 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 112 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 835 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 835 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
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
private theorem z8_720 : ∀ i, 720 ≤ i → i < 727 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 727 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 53 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 53 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282019663901757337491736140491784192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110832__k11_aux

theorem PEqualNP.Outside.V_meta_110832__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282019663901757337491736140491784192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282019663901757337491736140491784192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110832__k11_aux.upper, PEqualNP.Outside.V_meta_110832__k11_aux.lower⟩
