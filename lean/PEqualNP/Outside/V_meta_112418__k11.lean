import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112418__k11_aux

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

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfaa0faa0fa00fa00a0a0a0a000000000faa0faa0fa00fa00a0a0a0a000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfae0fae0fac0fac0a0a0a0a000000000fae0fae0fac0fac0a0a0a0a000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xecece0e0ccccc0c0ececa0a000000000ecece0e0ccccc0c0ececa0a000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffccaa00ffccaa00ffcc000000000000ffccaa00ffccaa00ffcc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffa0faa0ff00fa00ffa0a0a000000000ffa0faa0ff00fa00ffa0a0a000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffecfae0ffccfac0ffeca0a000000000ffecfae0ffccfac0ffeca0a000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 37), (9, 73), (12, 76), (13, 45), (13, 77), (33, 37), (36, 37), (41, 45), (41, 105), (44, 45), (44, 108), (65, 73), (68, 76), (69, 77), (69, 101), (72, 73), (72, 76), (97, 101), (97, 105), (100, 101), (100, 108), (104, 105), (104, 108)]
def r1sG : List Nat := [5, 9, 12, 13, 13, 33, 36, 41, 41, 44, 44, 65, 68, 69, 69, 72, 72, 97, 97, 100, 100, 104, 104]
def r2sG : List Nat := [37, 73, 76, 45, 77, 37, 37, 45, 105, 45, 108, 73, 76, 77, 101, 73, 76, 101, 105, 101, 108, 105, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48556355111205, 114405736523084, 114405787051337]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x60c4f226
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc03333000033330000000000000000cccc000000000000cccc00000003030000030300000303000003030888800008888000088880000888b300000033000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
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
  | 0, 0 => 0x30c3cf7ff800fc0fc061d974334dde18000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3adfcf7ffd16fc8fd36ddbf5775fdf5bd16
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 37), (6, 70), (7, 39), (7, 71), (9, 73), (11, 75), (12, 76), (13, 45), (13, 77), (14, 78), (15, 47), (15, 79), (33, 37), (35, 39), (36, 37), (38, 39), (38, 102), (41, 45), (41, 105), (43, 47), (43, 107), (44, 45), (44, 108), (46, 47), (46, 110), (65, 73), (66, 70), (67, 71), (67, 75), (68, 70), (68, 76), (69, 71), (69, 77), (69, 101), (72, 73), (72, 76), (74, 75), (74, 78), (97, 101), (97, 105), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (100, 108), (104, 105), (104, 108), (106, 107), (106, 110)]
def r1sG : List Nat := [5, 6, 7, 7, 9, 11, 12, 13, 13, 14, 15, 15, 33, 35, 36, 38, 38, 41, 41, 43, 43, 44, 44, 46, 46, 65, 66, 67, 67, 68, 68, 69, 69, 69, 72, 72, 74, 74, 97, 97, 98, 99, 99, 100, 100, 100, 104, 104, 106, 106]
def r2sG : List Nat := [37, 70, 39, 71, 73, 75, 76, 45, 77, 78, 47, 79, 37, 39, 37, 39, 102, 45, 105, 47, 107, 45, 108, 47, 110, 73, 70, 71, 75, 70, 76, 71, 77, 101, 73, 76, 75, 78, 101, 105, 102, 103, 107, 101, 102, 108, 105, 108, 107, 110]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [76323234596428, 48556388599333, 108916801873222, 116613433402697, 116975117018441, 50764003763749, 76323234587980]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd75cb5ae
  | 6, 0 => 0xb0028674a3f1d657a3ea3b33825358d16bd4974157517cde545d1be62c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc0f0f00000f0f00000f0f00000f0fffff0000ffff0000000000000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0aaaa0000aaaa0000aaaa0000aaaaffcc0000ffcc0000000000000000
  | 0, 1 => 0x55550000555500005555000055550000000000000000ffff0000ffffaaaa000000000000aaaa00000000ff000000ff00000000000000000000000000ffff000000000000ffffffcc0000ffcc0000ffcc0000ffccf0f0000000000000f0f00000000000ff000000ff000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4327f56e4327163271d5642715c63271b564a32156329715642718564371656
  | 7, 0, 0 => 0x4327156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xc1cc07666b8bbc7fc1e1e3030ffffff8000003ffc001fff000f00f007f83fc03803e1e1cfcf01b0e6878f6f7c73c1c000000
  | 0, 1 => 0xfe4f197870908000001ffffff01b000078c003c03c00000000000fff8003fffc73c1dffaffe0e000078700003fc3fe01f00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc5cc2f666b8b9449412140030ffffffd542debffc201fff485f92f54ff83fc2bb6bedebffcf53b5e6afbf6f7f7bdff550b7a
  | 0, 1 => 0xac4a195040908000000aaf48553b0802fbd217e4bd53540b70000f7f8002debf7bdffffaffeaed0807afd2141b42ac01f00f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcff2476b
  | 6, 0 => 0xb1606fc28db902a28166842f59688df5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x90100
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
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 37), (6, 70), (7, 39), (7, 71), (18, 50), (18, 82), (19, 51), (19, 83), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (33, 37), (34, 50), (35, 39), (35, 51), (36, 37), (38, 39), (38, 54), (38, 102), (48, 50), (49, 51), (49, 53), (52, 53), (52, 54), (66, 70), (66, 82), (67, 71), (67, 83), (68, 70), (69, 71), (69, 101), (80, 82), (81, 83), (84, 86), (85, 87), (85, 117), (97, 101), (98, 102), (98, 114), (99, 103), (99, 115), (100, 101), (100, 102), (112, 114), (113, 115), (113, 117), (116, 117), (116, 118)]
def r1sG : List Nat := [5, 6, 7, 7, 18, 18, 19, 19, 21, 22, 22, 23, 23, 33, 34, 35, 35, 36, 38, 38, 38, 48, 49, 49, 52, 52, 66, 66, 67, 67, 68, 69, 69, 80, 81, 84, 85, 85, 97, 98, 98, 99, 99, 100, 100, 112, 113, 113, 116, 116]
def r2sG : List Nat := [37, 70, 39, 71, 50, 82, 51, 83, 53, 54, 86, 55, 87, 37, 50, 39, 51, 37, 39, 54, 102, 50, 51, 53, 53, 54, 70, 82, 71, 83, 70, 71, 101, 82, 83, 86, 87, 117, 101, 102, 114, 103, 115, 101, 102, 114, 115, 117, 117, 118]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [108951077532242]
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
  | 0, 0 => 0xfff000fff8003e03e03e01ff0c60e70c787c3c07803c1ddefe319d6c306e737fffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff840fffad57e53e2be95ff0e6be75e7afc3e779efe7ddefe739d6c71ee737fffffc1014aa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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
def pairsG : List (Nat × Nat) := [(9, 73), (11, 75), (18, 50), (18, 82), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (34, 50), (35, 51), (40, 56), (41, 57), (41, 105), (42, 58), (43, 59), (43, 107), (48, 50), (48, 56), (49, 51), (49, 57), (65, 73), (66, 82), (67, 75), (67, 83), (72, 73), (72, 88), (74, 75), (74, 90), (80, 82), (80, 88), (81, 83), (81, 89), (97, 105), (98, 114), (99, 107), (99, 115), (104, 105), (104, 120), (106, 107), (106, 122), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [9, 11, 18, 18, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 34, 35, 40, 41, 41, 42, 43, 43, 48, 48, 49, 49, 65, 66, 67, 67, 72, 72, 74, 74, 80, 80, 81, 81, 97, 98, 99, 99, 104, 104, 106, 106, 112, 112, 113, 113]
def r2sG : List Nat := [73, 75, 50, 82, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 50, 51, 56, 57, 105, 58, 59, 107, 50, 56, 51, 57, 73, 82, 75, 83, 73, 88, 75, 90, 82, 88, 83, 89, 105, 114, 107, 115, 105, 120, 107, 122, 114, 120, 115, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [124431163273784, 116664922880088, 124701746809176]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfff000fff0003c03c03c03ffc0f00f00fcff0c33833838fc3ec0dc0dcdacccffffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff5553eabeabdbfffcaf5af5afcff0d73973978fc3ec5dc5dcdacccffffffc242aab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 37), (9, 73), (12, 76), (13, 45), (13, 77), (21, 53), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (33, 37), (36, 37), (40, 56), (41, 45), (41, 57), (41, 105), (44, 45), (44, 60), (44, 108), (48, 56), (49, 53), (49, 57), (52, 53), (52, 60), (65, 73), (68, 76), (69, 77), (69, 101), (72, 73), (72, 76), (72, 88), (80, 88), (81, 89), (84, 92), (85, 93), (85, 117), (97, 101), (97, 105), (100, 101), (100, 108), (104, 105), (104, 108), (104, 120), (112, 120), (113, 117), (113, 121), (116, 117), (116, 124)]
def r1sG : List Nat := [5, 9, 12, 13, 13, 21, 24, 24, 25, 25, 28, 28, 29, 29, 33, 36, 40, 41, 41, 41, 44, 44, 44, 48, 49, 49, 52, 52, 65, 68, 69, 69, 72, 72, 72, 80, 81, 84, 85, 85, 97, 97, 100, 100, 104, 104, 104, 112, 113, 113, 116, 116]
def r2sG : List Nat := [37, 73, 76, 45, 77, 53, 56, 88, 57, 89, 60, 92, 61, 93, 37, 37, 56, 45, 57, 105, 45, 60, 108, 56, 53, 57, 53, 60, 73, 76, 77, 101, 73, 76, 88, 88, 89, 92, 93, 117, 101, 105, 101, 108, 105, 108, 120, 120, 117, 121, 117, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [128030432061733, 114474506532952, 124370798847288, 114474506528073, 114474456004696, 114474455999820, 114716231345481, 114716181013836, 48556357216549]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 5
  | 6 => 57
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf67cc843f4f17b52eac6aef0a1a17f123d2f5434
  | 6, 0 => 0xff52d293fbbc778bf7bf460aec092cb7ebb7bc15e269e89ce04a872dce189fc0cb8884bebdc46414b71e4c67b5cae217b598b56bb2bad32eab927ca7ab643628a2e3fcd9a0e1cb029d952cbd959baac08b634550876613cf81c111387d9a8d12745eabf9731587a772b00a0c6a15b1e25f0419fd5a1ad51756446fb4488d192b466b53f844bcb20b445cfd9b3e71d1fb3cc3300e3c4285ed3b42634e34ca3c1f34396c8b34311f7532f6eec4328aca9e3178ef1d2c07dfb32a0e0a4f29d13a272289c6312253daa81dc77ab41a3d0cf512a98a230e3ddf2e0656eec804958a0f03c590ed
  | 7, 0 => 0xf36265a2f0619e8fd61221bdce189fc0cdd223a0cccb0285c3e03a50bcf88b7eab927ca7a3933c6a8b6345508b1f343287b8ef6b82fe92577f48a6dc68cbee9b66f7d17c5d899d495588ceb150560ced459f7b623979f2f734396c8b328aca9e3012a4f71a9e14f319fc30e913fcf8380fb02c82040579be
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cccccccccccccccccf3333333000000003333333300000000444444444444444444444444444444473000000330000003300000033000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c2222222222222222222222222222222200000000cccccccc00000000cccccccf3003300330033000000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c000000000c0c0c0c000000003333003333330033333300333333003300cc00cc00cc00cc00cc00cc00cc00cf3333333333333330000000000000000cccccccccc00cc00cccccccc000000033330000333300003300000033000000
  | 0, 2 => 0xcc88cc8800000000cc88cc88000000033333333333333333300330033003300cccccccccccccccc00cc00cc00cc00cc0000000000000003333333333333333888888888800880088888888880088033333333333333332222222222222222888888888888888800000000000000033333333303030303333333330303030
  | 0, 3 => 0xcc00cc00cc00cc00cc000000cc0000033333333330033000000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc30003000300030003000300030003000cccccccccccccccccccccccc000000033333333000000000000000000000000cccccc00cccccc0000000000000000033223322332233220000000000000000
  | 0, 4 => 0xcccccccccc00cc00cccccccccc00cc0303030303030303030303030000000000000000000000000cc00cc00cc00cc033003300000000003300330000000000cccc8888cccc8888cccc0000cccc000302030203020302030203020302030200000cccc0000cccc0000cccc0000cccc3030303030303030303030303030303
  | 0, 5 => 0xcccccccc88888888cccccccc888888880003300000033000000330000003300c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ca0202020202020202020202020202020888888888888888880808080808080833332020333320203333202033332020cc00cc00cc00cc00cc00cc00000000033333030000000003333303000000000
  | 0, 6 => 0xcccccccccccccccccccc0000cccc00033333300333333003333330033333300ccccc0c0ccccc0c0ccccc0c0ccccc0c33333333333300003333333333330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x910308051880c201471840c251840c501440c20405
  | 6, 0, 0 => 0x18f38309e6006103080518f38314a618f75c08a66cf38309a618f383099618f38309863d738308a618f583080618f0c254b65063ce0c5618f3834ca63840c204a618f383491640f38d08a618c0c22ca6
  | 6, 0, 1 => 0x5063c308b618e10314a618f3a50c2618f90308061a338308a618f383095618f3a208a618e0c2840618e0c584a61840c228063ce0c204063ce0c504a618c38308a618f0a02ca618f7c308a618f3830806
  | 6, 0, 2 => 0x5063830a1618f3adb0a650f383081618f383aca61aa38308a65063ce0c2618fa4308a618f3831406a0f38308a618308b84a63c308b04a618f0c22ca624f38308a69cf90308a618f3a608a618e1030806
  | 6, 0, 3 => 0x18e0c2b8a618f0c22c0624f38308061c63ce0c265063840c2618f38580a63830a104a63ce0c204a61840c22ca6
  | 7, 0, 0 => 0x18f38348229c63ce0c229a718f74e0c229c63ce0cd08a76c63ce0c229ef18f38308a718f38308a01c63ce0c229170063ce0c2018018f38314a618f3a40c229c63ceb4308a718f38370229e718f38308a718f38308529c018e10308a6
  | 7, 0, 1 => 0x18f58e0c229c6ccf38308a70063830a129803ce0c204a61b23ce0c229c63ce0c22ca70063ce0c2299418f38308a701418f3830986c4f38308a70063c308b29863ce0c204a718f3830ac29f018f38308a7
  | 8, 0, 0 => 0x18f38308a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8ff8fffffffffff000fffc000cfc2f2cf18cc40000000003fc0c0ce0ec70bc3d303d0d30e733b000fff0003fff0700700000000
  | 0, 1 => 0xf80f80f803fe007007007f3fdec0c000c708000f8ff8ff80ffe1f8ff8ff80c021ffffff0000000fff070fffc000f80f800003fc0
  | 0, 2 => 0x37300037f4000ffffff07f3fdefffffff80c021000000fffffff30300030e731affffff30e733b303d0d0000000fffe0effffc3d
  | 0, 3 => 0x700700003fc0fff0700000000c7ce7ec7fbfff0000000703c1cfffffffffc000fff0000000000ff0ff00000000373d7d0000000
  | 0, 4 => 0xfff070fffffdec0ce0ec70800000000007f3fde07000007f0000f83f8df803fe0000c0c0703c3d07f07f07fc01f3f31f138f43c2
  | 0, 5 => 0xfffd0dffff33b07007007f001ef0ff0ff7eff3f000c0c0003039303d0d0003039f80f8cf803ff907007007f0000f8c000ff08000
  | 0, 6 => 0xfffffff803fe0ff0ff0fff3ffef8cf8eff0bffdffff80fffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x505808fb7d569fff808fffd5698e82e28e10cc4ac07c0aa53fc0d2de2ed72fc3d717d1d71ef33b0007f70002a96afa7f70482a96
  | 0, 1 => 0xfc0fc0fa53fe0afa7f7aff3fded2d808d72d429fc5fc8fa5ffe1505808500c021ffffff0482a96ffffffffffffffc0fc0aa53fc0
  | 0, 2 => 0xfff808fffd569ffffffaff3fdeffffff548eab7000000fb7d569717d1d71ef33bffffff75efbbf717d1d0082212fffe2effffd7d
  | 0, 3 => 0xafa7f7aed3fd6ffffff0482a96fffffffffffff8286268723c1cffffffffffffffff8080480000ffaff70482a96ffffff0482a96
  | 0, 4 => 0xfffffffffffffd2de2ed72fc3d000000ab71548afa000aff1548fd7fddfad3ff2d2de2ed72fc3d03f03f05ac01f2d21d128d03c2
  | 0, 5 => 0xfffd1dffff77b03a03705a001ef3ff3ff7eff3f505c0c512f039717d1d51af23bfc5fccfb7fff9afa7f7aff3fdefed808ff7d569
  | 0, 6 => 0xfffffffed3ff6ffaff7fff3ffefedfeeff7fffdffffc8fffffe9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 52 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 52 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 52 then wireAt i else 0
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
  | 5 => 5
  | 6 => 14
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe131bdb953f368f632f6eec428cb8c881c32fd6a
  | 6, 0 => 0xd7ca5fdad61221bdcc8fa5d9c600064cc3e03a50bfaa4aefb24048b3a418ba4d7151dd38663b838f345f24ad2501f3f0040579be00cc62f9
  | 7, 0 => 0xf0d71c2590b8d5e962c57de84962669d2b929a81
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x12020108100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x154
  | 6, 0 => 0xaa9aaaa
  | 7, 0 => 0x2aa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 57 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 57 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 37), (6, 70), (7, 39), (7, 71), (9, 73), (11, 75), (12, 76), (13, 45), (13, 77), (14, 78), (15, 47), (15, 79), (18, 50), (18, 82), (19, 51), (19, 83), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 37), (34, 50), (35, 39), (35, 51), (36, 37), (38, 39), (38, 54), (38, 102), (40, 56), (41, 45), (41, 57), (41, 105), (42, 58), (43, 47), (43, 59), (43, 107), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (48, 50), (48, 56), (49, 51), (49, 53), (49, 57), (52, 53), (52, 54), (52, 60), (65, 73), (66, 70), (66, 82), (67, 71), (67, 75), (67, 83), (68, 70), (68, 76), (69, 71), (69, 77), (69, 101), (72, 73), (72, 76), (72, 88), (74, 75), (74, 78), (74, 90), (80, 82), (80, 88), (81, 83), (81, 89), (84, 86), (84, 92), (85, 87), (85, 93), (85, 117), (97, 101), (97, 105), (98, 102), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 102), (100, 108), (104, 105), (104, 108), (104, 120), (106, 107), (106, 110), (106, 122), (112, 114), (112, 120), (113, 115), (113, 117), (113, 121), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [5, 6, 7, 7, 9, 11, 12, 13, 13, 14, 15, 15, 18, 18, 19, 19, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 35, 36, 38, 38, 38, 40, 41, 41, 41, 42, 43, 43, 43, 44, 44, 44, 46, 46, 46, 48, 48, 49, 49, 49, 52, 52, 52, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 72, 72, 72, 74, 74, 74, 80, 80, 81, 81, 84, 84, 85, 85, 85, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 104, 104, 104, 106, 106, 106, 112, 112, 113, 113, 113, 116, 116, 116]
def r2sG : List Nat := [37, 70, 39, 71, 73, 75, 76, 45, 77, 78, 47, 79, 50, 82, 51, 83, 53, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 37, 50, 39, 51, 37, 39, 54, 102, 56, 45, 57, 105, 58, 47, 59, 107, 45, 60, 108, 47, 62, 110, 50, 56, 51, 53, 57, 53, 54, 60, 73, 70, 82, 71, 75, 83, 70, 76, 71, 77, 101, 73, 76, 88, 75, 78, 90, 82, 88, 83, 89, 86, 92, 87, 93, 117, 101, 105, 102, 114, 103, 107, 115, 101, 102, 108, 105, 108, 120, 107, 110, 122, 114, 120, 115, 117, 121, 117, 118, 124]
def mpG : Nat := 0x1fffffffffffffffffffffffffffff
def pool6G : List Nat := [124379387482674, 116733692486985, 124431165370936, 108985571488338, 127970333968677, 108985521349959, 116914970510924, 50764003763749, 116915254601033, 109218622481734, 116682102747730, 127673628566834, 109049945859398, 124379388978488, 41933548897829, 127677925508914, 127742585156408, 116682102744396, 116914971101528]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 43
  | 7 => 424
  | 8 => 464
  | 9 => 37
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xaf23a99d7a806d9364c9b191
  | 6, 0 => 0xfba93159f71dd798eb78ddf5e780fda0e6c9c847df4548b4dbdfa143d12d4ba0cb774c26b96108cfb37c28afb23ce96ca92353dba3f82057a11ee5e99cbcbb889bda2ff18b72df2384b6e18f7f1a71fe76f783ea60691e075e0cd01e5aadffb2594311d4591270ca552fc5724ee78be14a219f004477561b30d6b87e2fdcb5752c0753bf22a6668e1c4c9a871b996eb21a444fd71976829a17f6bf5a0bee663d08702a52048d93d5005579f1
  | 7, 0 => 0x2042c9562039438d2014f6c62004a7f21ef4430f1ede54421e2d3a7e1df8bd821c71e4881c1b4f211bf5e1041be5d1a21aa030a61a689af61a49899d190ee44f190a30ae17dd4f1616cd84bf1677a176166030cc15e1007b1515ef1014e9bf2214cb4f5d14a27132137d159a132f3bae1311b13612cb213812344f2210d8a48810c2f505101329a20f5ad0bb0f3ad1d20e18e35e0e150fb00bda75390b39e2650b37ca8809dc967b091783d60891d3ec07cc807e07b3f6a5078cb0ec076ca8b5070a004906be60580693111504e6c9e204c274a20469870f040f96c803afe77803652a7202f1115b02d6b59702a8b17402a3fdd30187ef9600bd3370002d004b
  | 7, 1 => 0x48471d16472c79c246dbfe3244c55eaa428bfec1423db778421dfd194141bd0540f11cfd40e2c82d40dd82674062af313f61959f3f0ca2f23eb5fbe93e02b9c43caaae493b869eb03af7f12a3a87e91e39b58883395d73d2380742e1377e238236fff84636e9b4de36c2c6103652973f364a85543608647033c7430733a2557d33a1d4ea328181fc30c1874830acb8202f1cdf502ed47f692ecfcbc82d9ef2452cc663a72c2916912b7c21eb2b6264c42b4cf2762a9d14172a5677f529e348752992e8ff282aaa3b27de9f9a27531fb9274327e3265d765725c10396254d36b02498f40323e7ab3f23daaaca22c0eabf226f8be620a3203c208cfc25205b4efb
  | 7, 2 => 0x751cf57074d1d76374ae44da73ec8ea5722f1a607199e6aa701ae59e6f6568216e3170506df680d76de910696cf2899a6c6033e76c31e9cd6be8a20c6b34f9f16ac05b686a94869969e5f384699833d568cf74db67b585a064e4a61b64b2fce3642f99e062d1bbfe62ccf2c46105ed1760fd27c8604f0b6d5ff310fc5fc5e48b5f8e52905f57bf115e542e935e0501665ddd5f045d379e955c8581a55b5bdba75b2f385c59cac03a59b96e7759b50b985982976d5778c06b55fa010c55cbb6f254e2d8f75429d84b53fe502252e892b35167bb2f4f27baa24dc8b1cc4c83a5fa4c30b8a94a4e73654a386e6c4a2d75e249db512148eba98648d1af4748a074f0
  | 7, 3 => 0x9c2486ca9b7b2b2e9b6d139d9b3ec5bc9a9a9c9d99d39a8b998967bc97b148d0979656a297033c9d96ec295d968d516b94b35c5a945e3438944352c79388ab5b9360934e9314197e92ce3a7a929de29c9250cf14923af09791d10b0190faa972908c724c8f3183018da15e9c8d4c72af8c53eb798bb224cf8b5022a48b4b6f038b3cc0398a9398608a6c67b3886b0262884a06e787e6404787c77d85875bae16868e905285325e86847892e483fff4048395fa128225cf0180564e057f861a047f79c0247f7740317ebd748f7e9c03567e0913087ba383877b2246947aad0ea9798cf91f78c7fc7178975718786ac26e7703b2f775b65fd375835b467567283f
  | 7, 4 => 0xc1609695c10c15e7c0c99b53c03691f8bf3fe773bf3e9b05be31eb63bd67066dbd4bc386bcb84041bbe8538dbb9b624dbb8ddba7bb5d50f6baf9c3b7bace1b3bba80a4a1b94cd0e8b92fd11bb89a4bd5b7abe818b72f2cf1b710088cb6648947b63c4f16b5f12616b2df2d80b2de4f3db2ab907ab2894c5cb23ce96cb1bad7c1b03607c1b0121dedb008a03aaf7c2f46af092aa8aeb1f0d4ad49e388ac65e7a8ac52b293aafa63baaaa5fc50a9387ee9a8ba78a9a8aadf4fa7d15241a7732e94a6addebba5fa450da4c2c051a3120dc9a2d4b0bba1bba7cc9f4ced1d9f07a1fc9ee8402f9e9a6f8f9d693aad9d1992669cf576d99cde526c9c542b6c9c486fc0
  | 7, 5 => 0xe5abbc3ae5a6d24de5788833e485ba91e3f6a68ee3e75bade35afae6e2ea264ae2989782e2269ec9e1ed1569e1e899f6e123dac1dfc005fcdf9f142bdf0e1470dedd525ddebad3e1dea1723cde8dad8fde50faa1dcd3cf97dc45cb49dc3ecb7bdc1e7956dc185a64db8b9fa6db8828b0db5596eadb34f89ddb126aabdaeafa2fd9c529f5d911efe0d74b9fccd72631afd600ba5dd5fe0f03d512fa53d4a27a0dd3fd2036d275bea4d14a6fb4d0463fbbcf007eb0ceb9b6ddcd9d19fccd2dcdf1ccfe52ceccf611f9ccca2491cc88d239cb82671bc945605bc8c84686c861f688c7b61291c6de2ca1c6c7343cc5c6048cc506b13dc2931cfdc1ef4465c18604b2
  | 7, 6 => 0xffd52eb8ff8db104fe547873fc792c06fc6a6169fbccd141fb48ea22fa71e1f6fa6d2ca9fa6b5027f9573119f8d63e33f8cfcea7f85763bff8534844f7aedcd5f7ae3510f766e720f6bb2139f64e9701f574474bf4f3a7b6f48dc47df3e928d1f1ee5b8bf1c787a8f0af8180ee5c41c7edf88f7cedb1d2a7ed39578beb477ce2eab89a10e8bdf12de7e1bd1ee7d5d2bbe6bd7ad1e6ac7296e603d098e5fd3d0d
  | 8, 0 => 0x254a64ef24582c842406283b2227758f20d53b2f20d44a1520413c611f6c42e51f598dcd1f1de2f31e4504de1d6cc1251d29cf891cca14431cb620801b2c93f61a8a871e1a69146e19adf71318d249fc18c949bb189affa117beeb92179e925315ecdf7b14e4c638143b447a13e03d4013b9b2991398ef50137f559c136e7e031363b45d13172ba7127e08431147512f10cf47f70fc3b1df0f3ad1d20d35e4690c96cc030ab35a530a7b81a90a6e173a0a1fa6d609bf261d09362f25090539cd08f35af207e8d25007c4f17b069910f804c0635403adfa42039fa6b50335e21d033360f9012c952501203cb500e34df100ddf2a300cfb35b009a68d500274461
  | 8, 1 => 0x4a558d764982a83a48c49ed048729a87485d335647aa86504747e7a8466ebc01460f7327454ab35b451c491b44bce07c4464ac9d42a966054273a13c41cdcf1041bf3ebf416d3a764129e34b40c7e70740bb7374404f1c0b3f6bf1183ef803273ea9d6383e8e344a3e70b6583bef7fd43b6409d339b58883392c4c5d38b59803379bce5137839df3375cae673758d8c136703f89360b263135758c3a351f28e73517af4534f24128340a2dc332f7a62632a3cb5931cd2cc2307e3de22f6adf782ee480802de250752dbc729b2d8fa4172c1b908a2b7606152b61d0852adb030f2a709c1529c14690298a64c9292cd5a028e43b1e263c19f42629e4ba2603f20d
  | 8, 2 => 0x6ffb47d66ffad12e6fe72bac6efb5b9c6ecbe70b6e9f6f316def1a866ddf391b6dc9ac696d7021b16c21c35c6bdfc9916aa09af0698745fb6905f1de687be4eb67c38335670c27f966e9ba7566a00faf6673a3f36633c4bb65a3f96a6589e6d0653fc32e648b31c762c0d36d6256236e619d587e61437d3a5ffebdc45fe8db155fcb7c025f0070025ec4e5225e10b92b5d9313835d220a4f5ccd19515b5f44915b104e755abc8ed05a659f5158afec9557fb0ff15709eed656bc14ea561caa3e55e3622d547a381d535bbafb53064a7252f4ce405259d3f65200cbb051b693ab50a5f51e4fd860234f3dc68f4f23b3f54ef8d9b44ea4dd984beff0934b7de220
  | 8, 3 => 0x9315886a92271bc392251e76919acc22916cbbed913ca0a890ca03d590bb5efa9016997d8f7e85b78e6174548e158a828d7d2b808cbc55858ca08ee28b313f378abc432d8a5c00318a59084f8a31c075891d8b73887fc317878f7c00873a78128552cf17848e733984554d6184515c628379858d8335bccb80bf2f297f4e6f717f3218677e29b6107df89e587dbe67387d4fed507cd1c3137be06ce07b6994847b4f81ea7b0689127b0410d47a72d59579fe75a079eac4a4796de2c7781bbe887761408c770394487656ba3b762e800a75ae762f75a33844748f851c7433b9e77432ac4a73f2d57473d6544573ce2ab6726882b6722f1a6071d87357705be07b
  | 8, 4 => 0xb6b87180b6ad522db63c66bbb3a73663b36f1e86b2eae545b2840b19b270e6dfb1c03c6db1b9b89cb1835a13b12b8a76b0ba412eafe6373aaf22ab5cadeac070adb40031ad3efc7bad2b887fac03c689aba938e9ab8d39dca854886da850758ba7d6ccb2a7451c10a7325707a6c36e48a6b6a45ca69ea38aa641cd3da6132c8fa5b90342a4bc5e18a2dc573ea22ad984a1dd5d1fa1227608a0580e3aa01ea3699fdffdca9f7083209e7fde839e57715f9e3da5289e2ebeaa9d7dd3be9d74f3089cc887c49b2729919b2579739af4a6149a24df759a1ae87b9980045f99563c299953801d98a02c33986b230f980b9786973ed5bb971b78fa96d0746a93ef512a
  | 8, 5 => 0xd303e22ad2ef6187d2ef3c3dd29025d1d2353266d22a196ad220727dd134612bd0cad57cd051f780cf7e006acf539ec1cf2bfc21cdfdc547cd75390eccf611f9ccabdf2acb0bf4d2cacc134fcaada87dcaa8a944c95ae30ec93813c2c8056c20c78ef939c74fc98cc6d80480c6961c3bc5c05a0ac5abd254c577fa23c5734682c4c3a943c401c7bcc397ce49c2838668c24a4dcbc2054b3fc1c961a3c1a17268c1162fb5c05ae385c01f313fbf203be4beaa9bedbe9151c1be46a967be3cff8dbdbf2075bd29a123bceb6dddbca839f7bca76cc7bbe65413ba7e2584ba6412eaba193071b917cd8fb8c5c946b7f3667ab78bf1b0b7304f88b6e81122b6c6f64c
  | 8, 6 => 0xf2d80fa1f2301733f1585dc2f110d2ecf08bbb4af06e3af4f06af465ee1c3b25ec49cb77ec02065ceb6e52dfea6b2033ea52f08fe9c11186e98519f3e955a311e815afe5e7b46f4be6c9add1e6b6c017e646e807e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3db6be9e2b31bb3e145aa89e052c65fdff6d8e6dfb16006df995cf2df752a01df333469deea97d0ded08536de2301cddd836026dcdb46dbdba22175db9cc1d4db8f2f5dda67937eda3e4308da3bba91d94d664ed92f797bd8a058a1d7e537bfd7db7475d7cb2525d7575791d70629ebd6d9413cd64c5e49d4f48d21d49761c3d4289873d4029aa7d3261dd9
  | 8, 7 => 0xfea82cddfe1aa226fc9a46a4fba678c4fb8c9ad2fb7f6cb6fb0f5a8df7705476f6968bb6f5fca222f5d284e5f589f083f4d53b27f4a87c20f43ab31cf3f7ad9d
  | 9, 0 => 0xf7e6f7f4f1b3c92fd54d50f2d292fa8ecd3d5fe9cbc2a3a1b777c4cfac905a35aa83b7faa11191f49222e770904481bd7be7163e7b9511f56aa615616992b6f75c4f4d0e586cdc5d4d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe429b9032419d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffccf0c0ffccf0c0ffccf0c0ffccf0c0ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffcc0000ffcc0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffccffccffccffcc0000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccffccf0c0ffccf0c0ffcc0000ffcc0000aa00aa00aa00aa00aa00aa00aa00aa00fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffccffccffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5555f555f555f555f555f555f555f555faaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a00000000000000000ffffffffffffffffffccffccffccffccffccffccffccffcc55555555555555555555555555555555ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 3 => 0xffff0000ffff0000ffff0000ffffaaaaaaaa55555555aaaaaaaa555555550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0faaa0aaa0aa00aa00aaa0aaa0aa00aa00aa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 4 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffffafafffffafa0000000000000000ffff0000ffff0000ffcc0000ffcc00000033003300330033ffffffffffffffff55555555aaaaaaaa55555555aaaaaaaaaaaaaaaaaaaaaaaa555555555555555500000000ffffffff00000000ffffffffaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0
  | 0, 5 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffffff0fffffff00000000000000000faf0faf0faf0faf0faf0faf0faf0faf05555555555555555aaaaaaaaaaaaaaaaffffffff0000000000000000ffffffff00330033003300330033003300330033f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 6 => 0xffccffccccccccccffccffccccccccccffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000fffff0f000000000fffff0f000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000
  | 0, 7 => 0xffffffffffffffff0033003300330033f0f0f0f000000000ffffffff00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffff55555555ffffffff00000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ff00ff00ffffffff00000000ffffffff0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 0, 8 => 0x55505550555055505550555055505550ffffaaaa00000000ffffaaaa00000000ccccccccccccccccccccccccffffffffffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa00000000ffffa0a000000000ffffa0a000000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 9 => 0xff00ff00ff00ff00ff00ff0000000000ffffffffff00ff000000000000000000ffffff00ffffff00ffffff00ffffff00ddccddccddccddccddccddccddccddccaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00ffffffffff00ff00ffffffff00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 10 => 0xf0f0f0f000000000f0f0f0f000000000aaaaaaaa00000000ffffffff00000000fffc0000fffc0000fffc0000fffc0000ffee0000ffee0000ffee0000ffee0000ffffffff0f0f0f0fffffffff00000000ffffffffffffffffa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 11 => 0x3330333033303330333033303330333ffccffccffccffccccccccccccccccccffeeffee00000000ffeeffee00000000f000f000f000f000f000f000f000f000aaaaaaaaaa00aa00aaaaaaaa00000000ffccffccffccffccffcc0000ffcc000000000000fffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 12 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa000000f0f00000f0f0000ffff0000ffffffaaffaaff00ff00ffaaffaaff00ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0050505050505050505050505050505050f000f000f000f000f000f000f000f00
  | 0, 13 => 0xff00ff0000000000ff00ff0000000000000000000000000000ff00ff00ff00fffcccfcccfcccfcccfcccfcccfcccfcccfffcfffcfffcfffcfffcfffcfffcfffcaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaeecceecceecceecceecceecceecceeccffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 14 => 0xaa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00fffffafa00000000fffffafa00000000ccccccccccccccccccccffffccccffff00005f5f00005f5f00005f5f00005f5f5555555555ff55ff5555555555ff55ff55555555550055005555555555005500ffffffffff00ff00ffffffffff00ff00
  | 0, 15 => 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ffffffccffffffcc000000000000000000000000000000005555555555555555ffaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaacccccfcfcccccfcfcccccfcfcccccfcfffffffffffffffff555555555555555555555555555555550000000000000000
  | 1, 0 => 0xffccffccffccffccffccffcc00000000ffeeffeeffeeffee0000000000000000000f000f000f000f000f000f000f000fffffffff55555555ffffffff5555555555555555000000005555555500000000fffff0f0fffff0f0ffff0000ffff0000ffccffcc00000000ffccffcc00000000fffffff000000000fffffff000000000
  | 1, 1 => 0xff00ff00ff00ff00ff000000ff000000ffff0033ffff0033ffff0033ffff0033fafafafafafafafa0000000000000000ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a055555555555555555f5f5f5f5f5f5f5ffffffafafffffafafffffafafffffafa
  | 1, 2 => 0x330033333333330033003333333333ffffffff00000000ffffaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa0011331133113311331133113311331133ffffffffffffffffffccffccffccffccffffffff00000000ffff000000000000000000000000000000000000fffffffffffcfffc00000000fffcfffc00000000
  | 1, 3 => 0xaaafaaafaaafaaafaaafaaafaaafaaafcfcccfcccfcccfcccfcccfcccfcccfccfafafafafafafafafafafafafafafafa00330033003300333333333333333333fff0fff0fff0fff0ff00ff00ff00ff0000ff00ff00ff00ff0000000000000000ffff0000fffff0f0ffff0000fffff0f0ffffffffffccffccffffffffffccffcc
  | 1, 4 => 0xf0f0f0f000000000f0f0f0fffffaaaaffffaaaaffffaaaaffffaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00000ffcc0000ffcc0000ffcc0000ffccffeeffeeffeeffeeffeeffeeffeeffeeaa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ff00ff00ff00ff00ffffffffffffffff
  | 1, 5 => 0xfffcfffcfffcfffc0000000000000000aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaaffff0000ffcc0000ffff0000ffcc0000fafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffccffcc0000000000000000ffff0000ffff0000ffff0000ffffffff
  | 1, 6 => 0xccccccccccccccccffccffccffccffccffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0000000ff000000ff000000ff000000ffffffffff00000000fffff0f000000000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 1, 7 => 0xff00ff00ff00ff00ff00ffffff00ffffffffff00ffffff000000000000000000000000005555555500000000555555550000000000ff00ff00000000ffffffff555555555555555555555555ffffffffffffffff00005555ffffffff0000555555555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa
  | 1, 8 => 0xffffffff00000f0fffffffff00000f0f55555555555555555555555500000000ffffffaa00000000ffffffaa00000000ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a055555555ffffffff55555555ffffffff00000f0fffffffff00000f0fffffffff0000000000000000ff00ff00ff00ff00
  | 1, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaa0000000000000000000000000f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff000000ff0000ffffff00ffffff00ffff0000ffff0000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 1, 10 => 0xfffffff0fffffff0fffffff0fffffff0f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffaa00aa00ffffffffaa00aa005555555555555555fffffffffffffffffff0fff0fff0fff00000000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffaaaa00000000ffffaaaa
  | 1, 11 => 0xff00ff00ff00ff00ff00ff000000000000000000000000ffccffccffccffccaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffffffffffffff0000ffff0000fffff0f0fffff0f00000000000000000aaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff00005555ffffffff00005555ffffffff
  | 1, 12 => 0xfffff0f000000000fffff0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fff0fff0ff00ff00fff0fff0ff00ff0000550055005500550055005500550055fff0fff0fff0fff0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff00000000
  | 1, 13 => 0xff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000ffffffffaaaaaaaa0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ccccccccffccffccccccccccffccffccaaaaaaaaaaaaaaaaa0a0a0a000000000
  | 1, 14 => 0xfffff000fffff000fffff000fffff000ffffffffffff0000ffffffffffff00000f0f0f0f000000000f0f0f0f00000000faaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaa0000000000000000ffffffffffff00000000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f000000000000000000000ffff0000ffff
  | 1, 15 => 0xffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaaa00aa00aa00aa000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffffffffffffffffffffffffaaaaffffaaaa
  | 2, 0 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00000000000000ffff000000000000fffffffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaa0000000000000000fffffffffff0fff0fffffffffff0fff0
  | 2, 1 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa0f0f0f0f0f0f0f0f0000000000000000aaaaaaaa000000000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fffff0f0ffff0000fffff0f0ffff0000ffffffff00000000f0f0f0f000000000ffffffffffffaaaaffffffffffffaaaaffffffffffffffffff00ff0000000000
  | 2, 2 => 0xffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffff5555ffff5555ffff5555ffff5555fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000
  | 2, 3 => 0xffffffffffffffffaa00aa00aa00aa00fafafafafafafafaaaaaaaaaaaaaaaaaffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f00000005555000055550000555500005555ffffaaaaffff0000ffffaaaaffff0000
  | 2, 4 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffff
  | 2, 5 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0ffffffccffffffccffffffccffffffccffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000
  | 2, 6 => 0xffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1006080081540807030040aa040180802005
  | 6, 0, 0 => 0x101803040240ac0003828340f048158000403848041902b00008070103c300560001006020485c00c000201c140f0b0158000403848041502b000080709008280560004c08070900802c000201c180604815800040182804110030000e100103c12056000101c0a010240ac000200c040906801800040600c040900300016030500812006
  | 6, 0, 1 => 0x100e12010040ac000182804091080180004128280409003000080709008020060009008030500812c0003828040f118158000403828040f1130000803050243a0060001c2402008840ac000201c2402100158000409008021f02b0000e0a0103c3c056000100e12008740ac000e01c140207825800040386c1e0902b00008120180802056
  | 6, 0, 2 => 0x20bc0e12008158000403848040917300008070902002056000100e121689c0ac000201c1402078b180007050081e0915b00008070100454056000100e0a0782452c0401808120d02801c0004038081e0914300008070503c4e266
  | 7, 0, 0 => 0x100e1205008123f7000f80e0a0103c120570001c1402078f442057000f00e0a0103c22057000100e3b078242e3a7000100e0a0103c32057000102402048343e0570001c14020782472057000100e0a0782470057000100e370500822057000100e36078243a357000d00e0a0103c2205700010660a0103c22057000101402048a83e057000c8620a0103c12307000101812010243e057
  | 7, 0, 1 => 0xc80e0a2083c123070004c9407050081e097000100e12050443a057000100e0a0103c920570004c08070503c12487000101e090e85c3e057000100e0a0103c8e0570004c8c07050081e097000100e0a01114120570001024030500822057001100e0a0103c86057000106c02078243e3570201c2402048340a0080004c0807051041e097000cc840a0103c12057000100e0a2083c80057
  | 7, 0, 2 => 0x106602078242e05700010a81205008120570014c0e0a0103c12057000100e0a0103ca45170001c140f0887442057000100e0a07824a005700010240a010443e0570004c0807278081e097000102403010240a357000100e4f0103c80057000c80e0a0103c22307000c80e0a0103c124e7000109a07090243a057000100e0a0113022057000100e0a0103c96057000100e121680812057
  | 7, 0, 3 => 0x102403010242e0570001c1402048a8420570004c0807061701e0970001024020487c0a357001280e0a0103cb60570001c18120102442057000100e5a0500812057000c80e4f0103c12307001646407050081e09700028040f0887c42057001601457078243e0570004cac07050081e097000100e0a078043a05700010aa120500812057000100e12048740a357000d00e02078242e057
  | 7, 0, 4 => 0x100e1233008120570001014022f0243e05700010140207824ca057000100e640103c1a0570001c6c0207824423570018c0807051881e097000100e12048742e057000100e0a0789cc2057000100e1204874c0057000100e0a01024be0570004c080a078243a1f70001c24020483442057000100e0a2f0243a0570001cba120500812057000100e02079002e057000101402078043e057
  | 7, 0, 5 => 0x1600e120515c12057000081e090b87c42057000100e0207824dc357000100e0a010247e2a70004c08071b828040970004c6807050081e0970004c0833050081e097000100e0a36808220570001c1e090e85c42057000100e6c05020120570001024020485c3e057001ac0807050081e6a7000100e0a011a422057001a00e020790c2e057000100e120519c12057000c80e02078242e307
  | 7, 0, 6 => 0x2c0e1205008120070004c080709028121d7000100e0a011d01205700010140207824e6057000100e0a0103c7a057001c0de02078243e057000100e120500802057001340e120102442057000100e0a0103ce4057000100e0a0103c4005700010620a078243a0570004c0807050081e407000100e0a0103ce20570004c081201828040970001c240a0104442057001c00e6f078243a057
  | 7, 0, 7 => 0x4c1402078243e217000100e0a011e8120570001c14022f02442057000100e12010241a0070004c0e0a078243a217000100e0a0102454007000100e0a0103cf27870004c081205008121f7000100e1201024ee057000100e0c090081200700010ec0709008120570004cd007050081e437000c80e0a0103c803070001c140207804420570001c2402048840a357001d40e0a0103c12057
  | 7, 0, 8 => 0x1281402078243e0570001062120500812057000100e4f078243a05700010140f049203e057000100e810500812007001280e0a078243a0570002c0e120500812057000101441078243e057002000e0a0103c12057001180e0a078243a057000100e1205008fe0570001c24020485c42057000100e1205008127e7000100e0a0103cfa5170004c08073e0081e0d7000100e0a079ec90517
  | 7, 0, 9 => 0x100e87050081205700010143b078243e3a7000100e660103c1a0570004c08070103c22177000100e120500812867000100e12010250a057000100e0a1d83c923a7000100e02079ec2e517000c4140207824420570004c0807051b404097000109e02078243e057002100e0a0103d06057000109a0709008120070004c080705008d209700011040a0103c22057000100e120500822007
  | 7, 0, 10 => 0x100e8f0103c22057000100e120502490057000111c120500812057000100e120102402057000100e0a0789c0a8d7001180e12050081205700010185c078243e057000100e8c0103d16057000100e120510412057000100e02079242e057000100e0a0103d14057001c00e6f0103c7a057000100e0a0103d12057000100e0c09008020570004c0e1205008122170001110070503c4e057
  | 7, 0, 11 => 0x102403050243a057000100e0a0102528057000100e0a079240a3a7000106e0a010243e057000100e0a0103c020570001c140f04920420570004c7c07050081e097000100e930500812007000100e37050243a057000c80e92050081e097000d00e0a078243a0570001c14020782522307000110402078242e057000100e12010242e0070001d201205008120570001c14410782442057
  | 7, 0, 12 => 0x100e124d80812057001a00e0a0790c3a057000c80e0a078243a307000100e12010240a9a70001c143b07824423a7000100e0c0102454057000101402079003e0570026414020782442057002600e810500812057000100e0a010252e0570004c0807050081e4970001c9e020782442057000100e12050ec123a7002580e0a0103c12057000100e12010252a057000100e0a079003a057
  | 7, 0, 13 => 0x100e0c0902012057000100ea30500944057000100e0a0103d420570028008070900812057000100e0a0103d3e057000100e7c078343a057000100e0a4f0243a057000281e090e87c42057000100e9d0789c2e057001a014020790c3e057000c81402078243e307000100e0a01025380570001c185c07824420570004c0882050081e09700010240a048743e057000100e020483454057
  | 7, 0, 14 => 0x100e120500812a97000100e120103422057000100e1205008800570001c6e0a0102442057000cc14020782442057000100e06050081205700011500a0103c120570001c1457078254e057000100e0a0104454057000100e0c090082205700010f802078343e057000100e02078f42e057000114c0a0103d4a05700010240a0102548057000d00e1205008120570001066120500812057
  | 7, 0, 15 => 0xc80e120500812307000100e02048a80a357000105e070604812057000100e120500812af70001c140207ab95a0570001c1402079004205700048060a01024420570001158120500812057000100e360103c22357000100e0a5583c4e0570004c0807478081e097000100e0a348243a057000100e0a5503c120570001024250500812057000109a070102454057000111c0a0102454057
  | 7, 1, 0 => 0x100e120102566057001080e0a0103c120570004814020487c420570004c0807050081e3d700010040f0885c3e057002c80e0a0103c1205700010060a010240a0070001c240a0487442057000100e0a0103d6205700010146d010243e057000100e0a0103d60057000100e0f088742e057000100e0a079200a517001a00e1205008860570004c0807052741e277000101402348243e057
  | 7, 1, 1 => 0x100e0a079ec3a517002e80e0a0103c12057000100e124600812057000100e0a0103d72057000100e12010440a3570001c140207ae0420570004c08075b828040970001c1402078256cb570001cf8020783442057001600e0a2b83c22057000c414022b83c12057000105ea60503c4e057000100e12052d012057000bc8c0a0103c12057000109a070900822057000100e0a1683c4e057
  | 7, 1, 2 => 0x100e12010442e057000100ebf0103c12057000c80e0a0103c7a0570004c080a0103c221f7000100e0a079243a057000100e0a0117822057000100e0a0103c122e7000100e12010240abe7000100e120110c1a057000101402079ec3e5170004c08070503c221d70001c14020790d7a0570001c14020782578057001580e0a0103c120570000008070900802056000100e0a0103d76057
  | 7, 1, 3 => 0x1600e57078242e057000100e12050243a007000100ec40103c12057000100e0a0103d860570004c080709008120d70014c0e0a078243a057001a00e0a0103d84057000101402079243e0570001c146d01024420570004c080705008122a70001c14020782582057000105e070503c0205700010240305008120070004c080706048040970001c14023482442057002800807600081e097
  | 7, 1, 4 => 0x31c0e0a0103c12057000100e0a0103c80057000100e12010344e057000100e0a0103d8c05700010620a0103c220570004c0807078243a17700010620a2083c12057001c00e6f0103c22057000f00e0a0103c1205700010060a010201205700010240a010243e007000100e02078042e057000100e0c2e03c02057003140e0a0103c12057000100e5c078250a0570001c040f0885c42057
  | 7, 1, 5 => 0x100e0a078259a3a700090080709028040970004c0e0a0103c222170004cb0070515c1e097000100e8f078243a05700010624f0103c12057000100e1205008920570001c1402079ec425170004c084d0384804097000100e02078259805700011960709008120570004c080709028041170004c0802078242e1f7000100e0a6503d92057000100e1205008f6517000100e0a6403c12057
  | 7, 1, 6 => 0xc4140207824860570034c0807050081e7b70001104120500812057000100e12010240ad27000100e0a0103da2057000100e0a0103c122670000008030500812006000100e0a0103c28057000100e0a0103cb60570001c140207924420570004c0807050081e017000100e0a2083c220570001c140207825a00570004c08070900812357000100e0a0103d9e057000100e0a0103d9c517
  | 7, 1, 7 => 0x100e0a0103db405700208140207824420570001c240a01024420070001cde0207825b20570001c140207825b0057001280e0a0103c220570004c080705008bc09700011ae070900812057000100e0a0103c2a057000100e0a078f43a057000100e0a0792022057000106202078242e05700010149d0789c3e0570001c14d607825aa057003500e0a0103c86057001180e0a0103c22057
  | 7, 1, 8 => 0x100e41078242e0570028026040384804097000100e0207835c4057000100e0a1d83c223a7000100e1270808120570004c0e02078242e217000100e12460082205700010140207825c0057000100e0207825be057000100e4f0103c22057000101402078f43e057000100e126f02804097000100e1205009ba0570004c08070900812177000100e4f2083c1205700011b80a0103c12db7
  | 7, 1, 9 => 0x1d1e0207824420570001c140207825ce057000100e0a0103dcc057000102403010241a057000100e12052744e0570001dca0207825c8057000100e0f049202e05700010140f088743e0570004c0831050081e09700010620a0103c80057000100ee3090081205700010060a0102454057001180e02078242e05700010181201808120570004ce007378081e097000100e0c2e03c22057
  | 7, 1, 10 => 0x1c149d0789c42057000100e12050087a057000100e12048343a057003add407050081e0970001c14027482442057000100e0a0487454057000100e0a0103dd0057000100e0c090243a057
  | 8, 0, 0 => 0x114c07050081e1102c001300403848140204816000000201c1402079eca2e0002028040f048443e058000100e0a4e83c121d02c000d004038481402048160007003828040f048840b0000201c1402078240aed8000100e1205008100902c0000807053b0040f048160000403828040f04ad80b0000201c140207824ee058000100e0a07824221d02c000087603828040f048160000403a8c240a010240b0000201c040f048742e058
  | 8, 0, 1 => 0x105e0709028040902c00008073e0281e090e81600004038d81402078440b000020bdb80a0103c12058000100e0a0103c12f002c0000807050081e7b08816000000201c1402079240ae000201c240a0115c12058001c00807050081e3d02c000d007050081e09108160000405274040f0487c0b0000004c0807050081e1170001c1402078242e2102c0014c4603828040f048160000403828040f04bbc0b0000201c14ee0103c12058
  | 8, 0, 2 => 0x100e0a0103c120579c0005e07050081e09108160000403828040f04af40b000021f01402078243e058000000882050081e0902b800000403848140204801c0004050081e090f814750000201c1402078240af280004c0807050081e090ec0000807050081e09538160000705008ae0f048840b000098c80807050081e098000100e0a0103c127d02c000640403828040f200160000403829e202078240b0000201c140f3d82490058
  | 8, 0, 3 => 0x1c140207824222102c001ec04038281e090e81600004038281e09218740b0000201c240a4e808120580018c0807050081e0902c00000130201c040f0485dc0004038301402078040b0000201c140207ab812058000114c070103c121702c0000807050081e097a81600004038481402048440b0000201c6c02078240a358000100e0a0103c128502c0000807050081e11029e20000403829e802078240b000022980e7c050081e058
  | 8, 0, 4 => 0x1600807050081e1102c001d60403828040f0481600004038299402078440b000000100e8f0103c12057000114c07050081e4302c00008fa03828040f04816000f9098100e0a0103c13000023e00e0a0103c120580001c14020782442ad02c000080a0103c12430f8160000403828040f048040b000038293a020782442058000100e360103c121702c00008f703828040f0481600004038081e7b0485c0b00009811d407050081e098
  | 8, 0, 5 => 0x100e0a0103c12fd02c0000e7c050081e09108160000403828040f04bf00b0000201c1402078259a0580001c14020782442051d40002604038280462078260000403828040f04a540b000098114c07050081e098000100e0a0103c222102c000b00403828ae0f048160006b098100e0a0103c13000000100e0a4e83c4e057000100e1205008122a02c0000807050081e097d8160000403848f80a010240b0000201c240a010240a3a8
  | 8, 0, 6 => 0x3d8080709028040902c0000807090280409218160000403828040f04a440b0000201c140207824f2058004000807050081e0902c000080a0103c12270f8160000403a6c1402078240b0000201c140207824d40580004c08071b028040f04c0000807050081e0902a6a0001302028040f0487c0b000098100e0a0103cf609800011fe07050081e0902c000000403828040f1e815c000403bf81402078240b000098100e0a078243a058
  | 8, 0, 7 => 0x100e120500812a202c0000004038281e110e815c00f603828040f048840b00003828040f0490c42058002800807050081e0902c00008dc03828040f088160000403828040f04c140b0006a0100e0a0103c12058000100e0a820081e0902c000b004038081e090b816000040382a0602078240b0000201c14020782604058000100e0a0103c120580c00008a603828040f138160000403828de02078440b0000201c24810500812058
  | 8, 0, 8 => 0x80709008120d02b80008070103c12173b816000000201c1402048a80ae000201c14020783422058000c808070503c121d02c000e004039bc040f04816000000201c1812010240ae000201c15080103c12058000100e0a0103c220528c0020e0403828040f048160000002028040f0887c0ae000201c180a0103c22058004180807050081e0902c0000807050081e093081600004038287602078440b0000201c040f0485c42058
  | 8, 0, 9 => 0x100e9309028040902c0000e0a0103c122710816001090201c1402078240b000023700e02078242e058000100e0a0103c12ad02c0002607050081e091081600004038081e090bbbc0b000020bc0e0c0503c120580004cb00403828040f04c000080a0103c121d0f816000000201c6c02078246ae00190101402078243e058000100e1205008122702c0000807050081e11028c20000403828040f048149d000098100e120500812058
  | 8, 0, 10 => 0x109a07050081e1102c00008070103c121702946000000201c240a010440ae000201c14020782566058000100e0a0103c130c02c0000e0a0103c122102ad600000020081e090b87c0ae000201c1802078242e058020bc0e0a0103c124302c800090b03828040f048160000403828040f04b080b0000201c7602078242e058000100e0a014281e0902c000260403828040f04886000590201c1402078240b000000100e0f048742e057
  | 8, 0, 11 => 0x100f11050081e0902c000080746028040f04816000440201c1402078240b0000201c1402078440a358000100e0a880081e0902c000260403828de02078260000003828040f088840ae00250100e0a0103c1205800000b0070515c1e0902b80008070103c1217028c20000403c3c1402078240b0000201c14022e03c2205800000084d03848040902b80008070503c121d02c3a000042301c1402078240b0000201c1402078240b0d8
  | 8, 0, 12 => 0xc80e0a0103c122102c002280403828040f048160000403828040f048157d0000201c14020790c1a058000002604038281e090eb800080789828040f04816000048901c1402078240b000022980e0a078243a058000100e0a1d83c12051d4000e00403828040f0881600013023700e0a0103c130000201c14020790c0a518000100e1205008121d02c000000403828040f00815c00000201c2402048146ae00190100e120500812058
  | 8, 0, 13 => 0x4c0807050081e0906c000084d038081e090b8160000403828040f3c8440b0000201c6c0a078243a05800000080709008121702b800260403828040f049460000403828040f04b880b0000004c080a0103c121f70004c080706028040f04c000d00403828040f0881600004038281e7b048740b0000201c1402078442e05800000080705008bc0902b8022a0403828040f0481600007050081e090e8840b000098100e0a1d8081e098
  | 8, 0, 14 => 0x105e07050081e1102c0000807050081e2702946000700201c040f0485c0b0003184c0807050081e098000111007050081e0902c000260403829800207826001170201c1402078240b0000201e2c0a0103c12058002100807050081e0902c000080705008ae0f0881600000038081e090b8840ae000201c14020782480058000106c0a0103c121f02c000260403828040f048c200004050081e7b0487c0b00003b9414020782442058
  | 8, 0, 15 => 0x260403848140204b8000807050081e0902a3600004038081e090b81535000022980e120500812058001a008070103c121702c00008cb03828040f04816000041781c1457078240b0008d0100e0a0103c12058000100e0a0103c12d902c0000807050081e098c8160006803828040f0490c0b00019011b807050081e098000123007050081e0902c0000807050081e0d13816000041a01c1402078240b000001c00e6f0103c12057
  | 8, 1, 0 => 0x123807050081e0902c000260403828040f048d600004038486c0a010240b0000201c0457078242e0580016008070503c121d02c000001303828040f04885c0004038293a02078440b0000201c1402078240ab58000c80e0a0103c12051840014c07050081e0910816000040384814023d8240b000098100e0a011701e098003ac260403828040f04c002360403828040f0481600004039f0040f048340b000098109a07050081e098
  | 8, 1, 1 => 0x100e0a0103c12ce02c0000004038281e0924015c00046b81c1402078240b000038d814020782442058000008c07050081e0902b800082f038081e090b81600004038281e090e8840b000099c00807050081e09800160080a0103c121f02c0000e0a0103cf609108160000403828040f04815a5000000100e0a2083c12057000100f1d050081e0902c000d00403828040f2181600007050081e0910b540b000190100e0a0103c12308
  | 8, 1, 2 => 0x100e0a3783c121d02c0000807050081e098f8160000403a301402078440b0000201c040f048442e058000100e0a0103c126e02c00000040393c040f04815c00130201c140207824d5000020cc0e0a0103c12058000100e7c050081e1102c0000e0a6b0081e091081600013340100e0a0103c130000201c1402078440a3a8000009407050081e0902b800260403828040f0485e0000403828040f8f0240b00002028040f0487c42058
  | 8, 1, 3 => 0x807061701e0902b800080771828040f04816000701901c1402078240b0009001c1402078244205800010146f0103c121f02c00008dc038281e090e81600004039901402078240b0000201dca0a0103c12058000122407050081e1102c00140130201c1402078260000403a481402078240b000000100e0a1d83c123a70004c080705008ae0f04c00008074e8081e090b8160002f1a01c1402078240b0000201c14e10103c12058
  | 8, 1, 4 => 0x100e1205008122102c00008070103c1217028ea00004050ec040f0487c0b0000201c149d0103c8605800011d407050081e0902c00008070503c121d0294600000020281e090e87c0ae000201c180a078243a058000100e0a1d8081e4902c001ec0403828040f088160000403828040f218440b000024840e0a0103c1205800160080709028040902c0000807050ec1e090e81600013020bc0e0a0103c130000201c14020782506058
  | 8, 1, 5 => 0x4880807050081e0902c000080a0103c120d0f81600007050081e0910b900b000420100e0a0103c22058000100e0a078243a05184001f20403828040f04816000130201c1402078242300002028040f0487c0a518000100e0a0103c12058740000807052ac040f048160000406028040f0487c0b0000201c1402079ec12518000100e0a0103c12a502c000b007050081e091081600004038281e09068740b0000201cf802078242e058
  | 8, 1, 6 => 0x81201828040902b8000807050081f27048160000403828040f3d814a3000358100e0a0103c12058000100f26050081e0902c00008070500a4a0f048160000403828040f048164900002028040f0487c0a308000100e0a078243af502c000092303828040f0481600032038280457078240b0000201c140207824920580000008071b828040902b8002604038293a0207826000001a01c1402078240ae0000010660a0103c12057
  | 8, 1, 7 => 0x109a070503c121d02c0000807050081e1145816000130201c14020782475000020bd4c0a0103c12058000100e6c09028040902c00000040384814090e815c0007051bc040f048840b000024a00e0a0103c12058000100e0a168081e0902c00008dc03848140204816000f60201c040f0485c0b0000201c14020789c22058000100e0207824861702c0000e0a0103c12b610816000130201c1402078440b000000100e0a0103c80057
  | 8, 1, 8 => 0x100e0a078243a051ac00008070902804090294600000038281e090e8840ae000201c040f0485e5605800000081205008121f02b800092a038481402048160000403830240a010240b0006e01c1402078244205800000d007050081e4302b8000807050081e1164816000001901c14020782460e0019010620a0103c12058000100e12050ec040902c00008dc03a3c040f04816000130201cf80a0103c130000201c140207ca412058
  | 8, 1, 9 => 0x1c140207824420528c000080a0103c121f028d60000403848140204814610000201c1402078240a7880000008073e0081e0d02b800e004038281e090e81600000050081e090f8840ae000383014020782442058000100e0a0103c132d02c00008070500a580f048160000405008b80f0487c0b0000201c240a010240a0080001c143b0103c122102c000082f038281e09138160000403829ac02078240b0000201c140f04875f6058
  | 8, 1, 10 => 0x4b80807050081e0902c000640403828040f08816000049001c1402078240b00003828040f048840a308001a008070503c121d02c00008070103c12270b81600004038281e090e85c0b0000201c1402078240adb80004dec0403828040f04c000640403828820f04816000130201c14020782487000380101402078243e058000100e0a078243a6002c0002604038081e090b81600007050081e09068840b0000201c140207824a4058
  | 8, 1, 11 => 0x4c40807050081e0902c00064040393c040f048160000403cc01402078240b0000201c1402078247a058000100e0a650081e0902c000000403828da0204815c00042681c240a010240b000000100e0a011a4120570001c140207ab8122102c000d004050081e090f81600004050081e090b87c0b000698100e0a0103c12058000100e0a4e83c122702c0000807050081e110e81600004039981402078240b0000201e5e0a0103c12058
  | 8, 1, 12 => 0x1c14020782442051ac0006404038081e090b816000700201c240a010240b000022080e0a0103c120580001c14022e03c122102c000260403828040f0489e0003203828040f0490c0b0002681c14020782442058000000e1205008122102b800082f038281e090e816000049a01c1402078240b000020280457078243e058000100e0a0103c133302c0000004038081e110b815c01320201c1402078240b0000201c14020784506058
  | 9, 0, 0 => 0x201c1402078242e058380100e0a0103c120580201c1402078240a3580001c140207824420570201c14022e03c12058021340e0a0103c12058000100e1205008120570201c1402078240a3080201c1402078241a0580201c1402078240a518000101402078243e0570201c180a0103c120580201c143b0103c12058000100e0a078243a057023700e0a0103c120580201c146f0103c12058
  | 9, 0, 1 => 0x22980e0a0103c12058000100e02078242e0570201c1402078243a058190100e0a0103c12058000100e0a0103c220570201c1402078244e058098100e0a0103c120587b0100e0a0103c120580201c140207824860580201cf80a0103c120580201c1402078240a3a80201c149d0103c120580201c14020782422058020bc0e0a0103c120580201c14022b83c12058340100e0a0103c12058
  | 9, 0, 2 => 0x201c140207824420582c0100e0a0103c120580201c6c0a0103c120580201c1402079ec120580004c0807050081e097
  | 10, 0, 0 => 0x100e0a0103c12057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xff0000ff80003fc00000ffffff800000000000000001f80707ffffbff3bffffffffffff00000000000000001fffffe0000007ffffffe00000000000000000000000000000fffff78007001c07c00f81c1f80787f807c3f3c0000038007000003b803333321b7a01f8f800fc1f00000000000000000
  | 0, 1 => 0xe07c00700f8038f0eef0f0f7f17000000000000000000007ffffbc0000000000000000003b803333001b61c1ff01f0ffe0707fffe1fffff0fffffffff007e0fbfffffff000000000007e00003f00001fff807fff803fc07001cf9807391c03b837333339b7a000000000000007e01c1fe01e0fce
  | 0, 2 => 0xff03ffff81ffffc000ff0000ff80781fe0670ffe0c06008816619e4f637fffffc7ff8fffffc47fcccccde484000001c0038000000001980190d8d0000000000003ffffffffffffffff807e3e003f07c01ffff77ffffbfffb8ffe3067f8c6e3fc47c8ccccc648401f801ff03ff807ffe000001ff00f
  | 0, 3 => 0xffff007fffc03fffff0000007ff8e00398cff18c3807706999998c9087ff1fc1ff83f1f03fc3c03fc1e060000001fffffffffffffe0000000001f007f07800fc7ff000fff0007fe07001c003ff07fc1f8078007f83c0c00000000000000003b803333001b61c607183300637181dde5999863db2
  | 0, 4 => 0xe001c000000000cc00c86c6ff81f9ffc0ff200000000000000003fc0003fe000000000003ffffde001fe0707ff03e0fffffffffffffffffe3ff8ce601ce78ff11f2ccccce6de8e0039f300e73c7f88f9199998c908000003ffffff00000003ffffffffe380001cc03800e01dc0199999cdbd
  | 0, 5 => 0xff0380ff81f03fff00f0fffffffe7ffffc07ffff8000000000000000003800e03e007c0e0ffbbc3ff33e1fffc7ff1833fc630e01dc1b99999cdbdffffff00000000000000fffffffffff81c1ffc0f83fe000088000040007800e03e007c01f03fc3c03fc1e06001f80000fc007f8001fe0001ff00f
  | 0, 6 => 0xfc7c00700f803fffeef0f0f7f177fffffffffffe01fff807fff803fc003f00001f80000000000000000001fe07000000007ffe01e0000000000ff0000ff81c03fc00000ffffffec6ffffffffffffffffffff8000000003fc0003fe0000ff000000000000001fffffe00000000000000000000000
  | 0, 7 => 0xffffffffffffffc00011000008000f001c00000001fffffff80000000007001cc0000001c03b837333001b61fffffe33fc637ffffffe000000000fffffffffffff83f00f0ff00f87e7f001c07c00f800000000000000000003f003ffffff00000003ffffffffe3ff8fe0ffc1f8e01dc1a01980c030
  | 0, 8 => 0xe0ff80187e30383f11f03333301217f80398000001fe0770680000000000381f001c03e00e3c3bbfffffffffffffffcc039cfffffffe0000000001c00730000000700ee0d0000000007f80000000001fe000000000000003800e03e007c0e0fc03c00000000003800e7cc039c8e01dc1a000000000
  | 0, 9 => 0xfc00007e00003fff000000000007fffff803f00000000000000000003fff003fff800fffffc03fffffffe001f8f800fc1f007fe3dde7e7efe6e1c0073e600000700ee0dccccce6d87fffff803f001fffffff80000000007001cf98073900000003300321b1bc00701f003e000000001980190d8d
  | 0, 10 => 0xe00380000000383f00f00000000000e00398000001fffffff8000000003800003e00000e0000003fffffe000380001cc00000e000001ffffff000ffffff07fe0fffffffff0000000007fffffffffffe000000066006436347001cf980739000000000000000003ff8fe0ffc1f8f81fe1e000000000
  | 0, 11 => 0xff1f83ff8ff07fc00f11000f08008807e3e003f07c01c787778787bf8b873f1fc0000001cffffbc000000000000000000000007e0001fe0000fc01c00730000000700ee0d000000000007e3e003f07c00000007ffffbc000000003ffffffffffffffffffffffffffffff003e07ffffffffe01f0fcf
  | 0, 12 => 0xe001c0003f00e0ff00f87e7807e00703fe0001fff807fffe43ff403f1fc01f83f00fffffc000001ffe39f8e600fc000e7ffe1bfffe00ff0e00380f801f03ffffffffffffffff8000000000001c1f80787f807c3f3c0ff03007f8060300440800cc0600001f80000fc000001fe0001fe00030
  | 0, 13 => 0xfc00000000003fff000000000000000000000001fe0007f80007fc03c0381f001c03e00ffc3bbffc3dffddc1fff9f0ffff707ffffdfffffffff1c0073e601ce7ffffffffffffffff80000000000003807706e6666736f40381f001c03e00e3fbbbf3f3dff7dffffffcc039cffffffff99999cdbd
  | 0, 14 => 0x1c0073e601ce4700000d0000ce006ff80007fc0001fe077007ffffff6c3fc0fcc000000ffffbbf400000000001c0f800e01f007fffffe1e1effff00ffff007e3fc03fffff00000013971ffc67ffffffc7f88f91999ffc93f8ffe3001f800e3fc47c8cccc00481fffffe00fc007ffffffffffe00ff0
  | 0, 15 => 0x70e001ce0000ee0cccccce6defffe3e7fff07c00000000000000000000000000000e3fc47c8ccccc648439f8e7ccff9c8e7ffe1bffff9cffdffffffffffffc700ee0dccccce6de807e3f803f07e01c7ff7f8787bf8fbffffffffffffe3fc47c8ccccc6485c7ff1833fc6300000000000000000
  | 1, 0 => 0xfc7c007e0f803fffee0000000000e7e3ff33fe7e000000000000000007c01fc1e003f1f00003c00001e001fffffe33fc637ffffffe666663242e3ff8c00000038ff11f20000000007f81c07fc0f81fe000007fffffc00003f1f000000000ffffb8000000001ffff000000007fffffe0000000000
  | 1, 1 => 0xfc00007e0000000000ffff000007f81c1ffc0f83fe00008ffffffc007f00fcff807f900000000000000001c7ff1833fc6371ffffe5fffe63ff200fc00007e00003f11003333001200e0039f300e72380000066666736378ffe3067f8c6fffffffccffcde4e5fe07e7ff03fcffffddfbfffffffff
  | 1, 2 => 0xff0383ff8ff07fc000110f0f080e8ffffff8000001fe0770680000000007000039800001c03b803333339b61fe3f07ff1fe0ff8e0222060610041ffffffffffffc03fffeefffff7fff7fffff8000001fe00000000000000000000000000000000003fffffffffc1fff8000000707ffffc000000000
  | 1, 3 => 0x1f007fe781cfc7c0ee0fcccccfede807e3e003f07c01c7ff7787ffbf8fbf00fcff807f9fcffbbf7ff33f9ffffe0707ff03e0ff8e1e221e1e101d1e0ff80f87ff0003fff00ffff007f87f81ffffc0ffe00000000000000003fc0003fe07c0ff000003fffffff9ffffffe00fc1f7fffffffffffefffe
  | 1, 4 => 0x7fe0fc000000000ff078187f8039ffc0e73fe07706fffffff6f47000039807001c000003333339b1a01f8f800fc1f007fffdc000000ffe1cfc7fe67fcfc73fffeffffffffff8000380000070000770666666336f07001cf9807391c03b83733333800001f80000fc007ffffffffffffffff
  | 1, 5 => 0xe0fffcf87fff800000000000000000e0039ffffffe3807706fffffffffc00000398073900000003333339b7bfe00000000007f800001ffffef000fc03f3fe01fe783f00f0ff00f87e7f001c07c00f81c7f88f97f99fcff3ffffffc01f83e00000000000000001fe0001ff00007f800001fffffffff
  | 1, 6 => 0xe07c00700f803fffeefffff7fff7fffffffffffe00000007ffffffffc000003ffffff00000000000000001c00700000000707e01e1fe01e0fce0003ff0001ffc00000ff000000007ffffff8000001fff807800000000007001cf8007001c03b837333321b7a3800e7cc039c8001dc01999990dbd
  | 1, 7 => 0xfc00007e00003fffffffff007fffffe007fff0000000000000000000000000067f8c600000000ccccc6484000001ff03ff80000001fffffffffe3ff8c19fe31b8ff11f2fffffffffffffff803f18dfffffff800000090b8ffe3067f8c6e0fc03c0cc00c04843800e7fc03fc8e01dc1bff99fcfff
  | 1, 8 => 0xffffff007e0fffffffff00000001871ffc60cff18dc7f88f90000000003fff1cc000000fffffc3400000000001f80000fc00007ffe01fffffffff1c0073e601ce4700ee0dcc00c86c6f1ffc67ffffffc7f88f97ffffffffc03f1ffffffff0003fc3fffffffffe000000000000007ffe01fffe00ff0
  | 1, 9 => 0x1c0073e601ce4700ee0dcccc006d87fffffffffffe380770680000000000000000000001f03fc3c03fc1e061fe07ffff03ffff8000000001ff000fffc00fffe003fc00000ffffff80071ffc67cfff8dc7f88f97f99fcff3f800e006000c0e0fc03c0cc00c0485c00701f003e0707e01e1fffffffff
  | 1, 10 => 0xffff80fffff03ffffff0ffffffffff001c07ffffffc1f80787ffffffffc000003e007c000000003fc03e1f9ffffffe0000007fffffff999800db0e3ff8c19fe31bfffffffffffffffff07fc07c3ff80000000000000000007001cf9807391c03b837ffffffffe000001ff039c80000001ffffffdbd
  | 1, 11 => 0xff03ffff81ffffc000ff000000000000000000000001ffff77ffffbfff87001cc0000381c03b837333319b79ffffffffffffff800001ffffff000ff0380ff81f0000000000000000000e0039f300e723e07f87e67fe7f6f4000003fe07ff000000000003fe01e01ff19ffffff807e23e5fffffffff
  | 1, 12 => 0xff81f000000000fffffffe78e0039ffc0ffe3807706e6667ff6fc03f003ffffff00fffc03ffffffffe00000000fc0000000001fffe00ff0e0ff80007e00383ffff0ffff007f87181c60cc018dc600079000018c00b83fe03e1ffc0e0fc03c3fc03e1f9e01fffe00ffff807ffffe000000000
  | 1, 13 => 0xff03ff0000003fc000ff0000000007fffff800000001fff800000000003ffffff98073900000000000000001f807e7cc039cfe7fddfb99999cdbdffffff0000003ffffffffffffffff8000000000001fffffff80000000000381f001f83e00e3c3bbffffdfffc3800e7cc039c80000000000000000
  | 1, 14 => 0xff0000ff80003fff0000fffffffe07fffffffc0001fffffffffffffc0007ff1fc0000001f03fc3c0000000003800e7cc039c8e7fdc1bff999cffd1cfc73e67fce400000000000000007fffffffc000000000000000000003f00fcfe007c0fcffbbf7fc03e1f9e000000000000007ffffe000000fff
  | 1, 15 => 0xfffc00ff80003fffff00ffffff800707fc07c00f81c1ffff87f807c3f3c03f1fc01f83f0003fc3c0000000603800e7cc039c8001dc01999800db01c007306000e4700ee0d00cc060187ffe39ffffe73fffff86fffffffff7fc0003fe0000fffffffffffffffffffffffffffffff81dc1bffffffdbd
  | 2, 0 => 0xffffffffffffffffffffff00f87e7ffffffffffffffffffffffff803fc000000001ffff00000000000001ffffffffffffffffe7fddfbff99fcffffffffff801f0383f00f0ff00f87e78e0039f300e7238000006666670003fc01cffe073900000000000000001fffffff0ffe07ffffffffffff0fff
  | 2, 1 => 0x1cfc73e601ce473fff0dccccce6de8ffe3f83ff07e000000000000000007001cc000000000000000000000003800e7c003800e01dc1b980190d8dff0380ff80003fff00f0ffffff8007fffff8000001c1f80780000000003fffffffe0739ffffffffffffffb7bffffffffffff807ffe00000000000
  | 2, 2 => 0xffffffffffffffffffffccccce6deffffff803f00001fff807fff803fc3ffffff99ff39ffffffffffff39ffbfffffffc03fcffffffffff99fcfffffffffffffffc73fff0dffffce7feffffc67fff18dfff88f97fffffc90b83fe00000000e0ffffc0000000001f807e60000007e7fddfa000000000
  | 2, 3 => 0xffffffffffffc000ee00cccc006d87e01f9ff00ff23807706e6666736f473f1cf99ff3900fffc03fffc01fe1fe00e7ff039cff800001ffffff000fffffffffe003fffffffffffffff87fffff8000001fffffffff80003f0003fe3001f8c600fc47c8000000485fe00e7ff00007f81dc1bffffff000
  | 2, 4 => 0xffffffe601ce4700ee0dccccce6defffffffffffffc1ffff87ffffc3fffffffffffffffe0fc03c0000000001fffffff003e000000000000000000fffc000000003fffff000000000007fffffffffffffffffffffffffc003fffffffffffffffc03c3fffffff9ffe0001ffffffff800001fffffffff
  | 2, 5 => 0xfcfff3fe7ffe7f3ffffdfffffe7fffffffff000e01fffffffe600643637fffffc0000001c03b834000000001ffffffffffff807e0001fe0000fc0e00380f801f0380000f00000f8007fffe3e7fff07dffffff77ffffffff873f1cf99ff391c03b837333339b7bffffffff00007f800001ffffff000
  | 2, 6 => 0x1fffffffffffffffffe01ffffffff01c0073e600000700ee0dccccce0007ffffffc00f81fffffff8000000003fffffffe07c0fffffffffffffff9e39f8e60000000e7ffe1a000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff9048ffc8093fd2554affffff8006bedae3ff67ddaffbbf77ffffbff3bffffffffffff00922202aaaa956f5ffffff0002007ffffffeaaaab5485d790487fc80935d2554afffff78007425cafc12f95d1f917aff807c3f3ce092cf904f193827b8d7333321b7baffefcfffdff8049110155554ab7a
  | 0, 1 => 0x45e17c2af05f9178f0eef0f0f7f176bedae3ff67ddafb2ae57ffffbed28409089104a111027b803333001b61f5ff6ffaffedfd7fffebfffff0ffffffffffffffffffffffffffffffffc97f112abf52325fff807fff803fc0f093cf984f393c27b8f7333339b7b809628f049e5607e45c9fe01e0fce
  | 0, 2 => 0x6d01ddaa815b9b4000ff0000ff80795c84cf0e4e18564999be619e4f6371f6d306fb0e6c7d84728ccccde484704967c8278c9413546b991190dbd0000000000003fdb777f55555aa42ebffbf3fff7ffafffff77ffffbfffb0f6c3067b0c6c3d84708ccccc648525fc445500b7497ffe00aaab4a48a
  | 0, 3 => 0x6fb70037f6c02daab50000007ff9e1279ccf698c784f71eb333359b1c5ed1a81f68351703742803fc1e060000000fffdffffb6eefffffffffff854a4852a4a9217f220aff0007fe07425cac3ed86bd1f917aaad52e92d4e092cf104e113827b8d7333121b6aa24a5c99252ba893dd85999863db2
  | 0, 4 => 0x280091e001c20a092235cc00c86c6ffffffffffffe0124440555552adebfe4123ff2024d749552bffffde0005001030002007fb6eefeaaaab5485c3db0c6612ce70f611c2999994c9c1e1279f309e738694ca14cccca64e0000001fffbff00000002aaaa956f47849e7cc279c9e13dc7b99999cdbd
  | 0, 5 => 0xffdbddffedfbbfff77fffffffffe7ffffffffffffe0124440555552adebe1bedff0dfdbf8ffbbd7ff33e1fff87b61833d8631e5acd7accccd66c7ffffff80010000248880000000000140040c00080050000088000040007a12e57e097ca1791562aa9568b69525fc44aafd48b6c910ff5554b5b75
  | 0, 6 => 0xd7ff7e2af05fb5ffffeef5f5f7f577ffffffffffff25fffc07fffd2bfea4bf88955fa9100922002aaa8016e1ffb7bb0002007ffeeffeaaaab5485ff90d9ffc9cb3fdb777fffffffec6fffffffffffffffffffffffffffffffe4123ff2024ff49552bfffffe001ffffff00020000491100000000000
  | 0, 7 => 0xffffffffffffca248891aaaaad5bdf425cac000801fffbbffaaaaad5214f093cf104e113c27b8f7333129b6bffffff33da637ffffffeeeeef76c7fffffffffffffa3faaf5ffaafd7fff425cafc12f9401200405500502d2a4bf889fffbff00922002aaaa956f42f68d40fb41a8a01981001dc0e030
  | 0, 8 => 0xc2db04196c30b0b611c03333301217fda7dc000801fedffbfaaaaad52151785f0abc17e45e3c3bbc3c3dfc5dffffffcc279cffffffffbbbbbddbd3c24f38001000f09ee3d44444a242ffc86cc000801fedbbbfaaaaad5217a12e57e097cae8fc8bd7fc03e1f9e7849e7cc279c9e13dc7b99999cdbd
  | 0, 9 => 0x92fe22557ea464bfff00ffff007f87fffffeabfd2201244405555002dc3fff9abfffab5fffffd2bfffffffe18ff6f877f8ff63fde3dde7e7efe6e3c24f3e6138c4f09ee3dccccce6daffffffeabfd23fffffffffffad7fd4f093cf984f392826a8d7322331b7bd0972bf04be5145a456bdc01d0fcf
  | 0, 10 => 0xe84b958001003a3f22f55500582429e1279c000801fedffbfaaaaad5217fe4123ff2024ff49552bfffffe001ff2091ff90127fa4aa95ffffff000ffffff87db0d7fffffff55ff5fa5affffffffffffe516d55af75576bffcf093cf984f39000220022222112702f68d40fb41a8b81ba1401fe0f030
  | 0, 11 => 0x3a1483850b004e800d11000f08008ebffbf3fff7fe8be7c777d7d7bfdfbfffffe000400fffffffd55556a90b009400a04940407e4401fe0000fc03c24f3c413844f09ee3dcccc4a6daebffbf3fff7ffafb6ee57ffffbede8000001fffbffff6dddffffffffffffffffff04be57ffffffffeabf5fcf
  | 0, 12 => 0xe84b95f825f2ba3f22f5ff00f87e7dd7f59fabff3375fff9affffe43ff40090880048110026a8d400000096b7dfde7aaff48df7ffe7bfffe94ff5e84b95f825f2bfff77ffff55fafe78000000000001d0d913aaa802c12140e40200720040300440800cc060002568440ab4088901ba0001fe00030
  | 0, 13 => 0x92fe2200000024bfff005555002400000000000000da0003f80002d401717adf1ebd3fec5ffcbbbffc3dffddfffffffffffffffffffffffffffff3c24f3e613ce7fdbff7fdddddeede8000000000000784b31ea2222512155795f9bbcb7f55e7fbbbf3f3dff7dffffffcc279cffffffffbbbbbddbd
  | 0, 14 => 0x2c00d1a2014a0b00003d0000ce006ffda357fed46bfedffa57ffffff6c3fffffe000400fffffffd55556a90a8bc2f855e0bf22f3e5ffe1e1efeaf006f26003634c024888000000013961ed861df63dd87b08e11999dac92b0f6c3045b080c3d84708cccc42481ffffffaaff48fffffffffffeb5ff5
  | 0, 15 => 0x3c24f3e613ce4f09ee3dccccce6deffffbf7fff7fe0124440555552ade8000000000000c34845084444420017dfde7eeffdcdf7ffe7bffff9cffdffffffffffffcf2deebdeeeeef7ffa2f2bf15792fe8bc7c7778787bf8fbffffffffffffc3da670aeeeed76f587b61833d86300480100444442242
  | 1, 0 => 0xd7ff7e7ffefff5ffffeefffff7fff7fffffffffffe0124440555552ade81401200a00240500002800001e001ffffff33da637ffffffeeeeef76c7c3db0c00000030f611c21111108007fedeefff6fddffb2ae57fffffed2b5ffdf8000000d7ffffb955554a909ffffff0002007ffffffeaaaab5485
  | 1, 1 => 0x92fe22557ea464b6dd00ffff005b87fc864ffe4849fe92aadffffffc007f1bfdff8dffb00922202aa22916f5a7fe5cbbfd6be9ffff85fffe63ff282da00116c2020b611003333001201e1279f309e72784f71ee6666736f70f6c3067b0c6d7d95728cddcce485fffffffffffffffffffffffffffff
  | 1, 2 => 0x280081d50fa04a0000110a0a080a8ffffffc000801fffffffaaaaad5214f0918b984a313c27b823333339b61543503221a40550c0222060610041fffffffffffff5ffffeefffff7fff7fffffc000801ffb6ee52aaaad400000000000000000000000000000001ffffff0002007ffffffeaaaab5485
  | 1, 3 => 0x3d24fbe693cf4f49ee3fcccccfedeabfabf17fd2feafc7ef7787ffbf8fbf1bfdff8dffbfcffbbf7ff33f9ffe5001030002005d060e220a0a10081faffb7fd7ff6e4bfff80ffffa07fd3680eed540adc0000040000052802bfe4123ffb3eeff49552bffffff695fffffffffffffffffffffffffffff
  | 1, 4 => 0x7da0d4000000000aa050187fda7dffede7bfedffbffffffff6f4f003479807283c2598f7333339b1a00de6c006ded805b5548000000ffefffffffffffffffffffffffffffff8a12393309672284f71666666336f0f093cf984f393c27b8f7333339b7b25fc44aafd48fffffefffffeb5ff5
  | 1, 5 => 0xffffffffffffc0248880aaaaa55bd1e1279ffffffe784f71ef77777bffc000001984b3900000002222211271ff2091ff90127fa4aa95ffffff000fc6ff7fe37fefa3faaf5ff88fc7fff425cafc12f95d7f99fbff88fc7f3fffffffffffff00922202aaaa956f5ff2091ff90127fa4aa95ffffff000
  | 1, 6 => 0x45e17c2af05fb5fbf7eef5f5f7f577fffffffffffe0124440555552ade8000001fffbff00000002aaaa956f5d0972bf04be5747e45ebfe01f0fcf000195000152800000b5000000007ffffffc000801fffffffaaaaad5214f093cf904f193c27b8f7333329b7a7849e7cc279c9c13dc6b999998dbd
  | 1, 7 => 0x92fe22557ea464bfff35ffff007faffff357fff56a0124400555552adc000000067b0c6000000008888844840000005500b70000000000014a00ac3db0c19ec31b0f611c23333319217fffffc012985fffffffaaaaad5b1f0f6c3067b0c6c0d80300cc88c44847849e7fc6ffd9e13dc7bdd99dcfff
  | 1, 8 => 0xffffff8013047fffffff55555aa5ae1ed860cf618d87b08e1199998c90bfffbee000400fffffdfd55556a90b25fc44aafd48c97ffe01fffe00ff03c24f3e613ce4f09ee3dccccce6dee1ed863fff7ff87b08e15ddddaede8009089fffbff00022002aaaa956f40000000000004936ee00aaaa00480
  | 1, 9 => 0x3c24f3e613ce4f09ee3dccccce6deffffffffffffe796f75ef77777bffc0000000000001701542801540a000da03bb5502b7368001940001ff00afffe6afffead7ff6dd4affffffdb875edcefcf6f9dd7f99fbff99fcff3f012c106090c2c0d80300cc00c0485d0972bf04be5747e45ebfe01f0fcf
  | 1, 10 => 0xffffffffffffffffffffffffffffff425cafffffffd1f917affd57ebffc000001e093ca00000002a80281695ffffff882708ffffffffbbbab5db5c3db0c19ec31bfff77ff77777bb63fd7fdbfebffb601244405555502de8f093cf984f393c27b8f7333339b7a000000ffb59e8000000155554a938
  | 1, 11 => 0x6d01ddaa815b9b4000ff0000ff8078000000000001aedbbb72aaaa95210f093cf984f393c27b8f7333339b7bffffffffffffffedbb95ffffffb7affdbddffedfb80240080aaaaa55a51e1279f309e727e4ff9fe66ee776f4000000aa016e00000000000294014009608fffdff8048010155554ab7a
  | 1, 12 => 0x7fecfb80000000aaaaa55a51e1279f749efe784f71ee66677b6fe4bf889fffbff92fffc03fffe95ff4000000aafd4880000001555400b70faffb7d57fa47ebffff5ffff587faa08086044008c8200061000018c00bebfedff5ffdbe8feabd7feabe1ffe00df6e006fed805b556a000000fff
  | 1, 13 => 0x6d01dd8001001b4000ff00005a802ffffffc00080125fffc02aaa801203ffffff984f3900922202222211271f8dfefcc279cfe7fddfbbb99bcdbdffffff8001003fffffff55555aa428000000000001fedbbbfaaaaad52151785f1fffbff45e3c3bbebebdfefc7849e7cc279c9413546b991198dbd
  | 1, 14 => 0xffda48ffeca93fff774afffffffe07fffffffe4849fffffffffffffd2145ed1a80000001703742801540a00178dde7ec6fdcde7fdc7bff999cffdbefef3f77fee40248800aaaa845bc7fffffffe484801244405555528003f1bfdfe097cafcffbbf7fd13e9f9e0000000000000012446a000000485
  | 1, 15 => 0xfffe6affc8093fffff4affffffa407d7fdbfc12f95f5ffffaffaafc3f3c009088004811000220000000000607849e7cc279c8813dc01999908db814246206120c4500cc0800cc060187fff7dfffff7bfffffbffffffffff7fe4123ff2024ff6dddfffffffe90bfffffffffffffffffffffffffffff
  | 2, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000dbdb000000000000016f5fffffffffffffe7fddfbffddfeffffffffff825f2ba3faaf5ff00f87e79e1279f309e72780660466666724e3fed3efff6f3d00022002aaaa95271fffffffaffedfffffffffffff5fff
  | 2, 1 => 0xbefef3e613ce6fbfff3dddddce6de8bda3503ed06a000440000550280c0f093ce000400000220000000000007849e7c003841e13dc7b988994d8dffdbddffc9093fff77ffffffffa42ffffffc000801d1fd57aaa802c1217ffffffff6f3dffffffffffffffb7bffffffffffffc97fff01ffff4affa
  | 2, 2 => 0xfffffffffffffffffffffffffffffffffffeabfd2325fffc07fff803fc3ffffffddffb9ffffffffffff7bffbfffffffc6ffdffffffffffbbfdfffffffffffffffefbfffbdffffef7ffffeda67ff61cdffb2ae57fffffc90bebfede000400faffffd555556090bf8dfef0002007e7fddfaaa88b4485
  | 2, 3 => 0xffffffffffffc42dee80eeeea57fd7e37fbff1bff6796f75ef766773ffefbfbcfddffb992fffc03fffe11ff1ff69f7ffb79effa5ba95ffffff938ffffffffffad7fffffffffffffffaffffffe812d01fffffffffaaad7f14012c100090c200900200000000485ff69f7ff92127fb7feffffffff485
  | 2, 4 => 0xffffffe613ce4f2deebdccccce6deffffffffffffff5ffffafffffebfffffffffffffffe8feabd7feabf5ffffffffff04be500491101540140b4afffe6a8000003fffff4a55555aa407ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2091fffdffffa4aa95ffffffb7a
  | 2, 5 => 0xfefff7ff7ffeffbffffdfffffe7fffffffff000e11fffffffeeaaed7637fffffe0004003cb7baf511112890bffffffffffffc07f5501ff554affa680195a801529a0000f50000f8007ffffbf7fff7ffffffff77ffffffffafbfbcfddffb93cb7b8f7bbbb39ffbffffffff92127fedbb95ffffff000
  | 2, 6 => 0x1ffffffffffffffffff95ffffffffa3c24f3e601080f09ee3dccccce242fffffffc12f95fffffffffaafd7f3fffffffffb7eefffffffffffffff9f7dfde70002005f7ffe7aaaaa94485
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 117 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 117 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 309 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 309 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 309 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 309 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 11
  | 7 => 261
  | 8 => 405
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf331b5b4f075ad20def5e533acbde0ab9e991949936889264df6acf627ed327724653b7c1d2d63150d861cc9
  | 7, 0 => 0x43c02be14345d1d1428ebcaa41b325513f0028873da1925e3d9558c63d6d90453bdd40a63af99c2c369c324d36683034347febe23315346132607e9c30be633530166e862f2ce4cc2ea2529b2d8fa4172bb7946e2b0f830c29d8b8d129b9032428e734462899f5ac26bde4b626041914222cbc9920ae5540203dc7d21eff0e2f1caf01861cadccc41c484835199cc2f119574436193520121931313f19011df918cccf8b18c949bb18b6038018534658179f56e0175808f016d9da46168d29e015e7beba152fb4ee152b014d146ac20b12244500120d0f3e0ddfca3d0d9376f60d69f8b30c51f0e90a35e04f06702c4b04597f0c0285c8da01d9bbc600e34541
  | 7, 1 => 0x82af60f182649a20800a23d07f16c98d7e36f1407d475ee27ceb1ffd7cea26557c909a017c27ddbd7b205a2c79666fff776d562d746f70fc73a42ebe7318b35071e3825271d873577165625d708c04e070833a4e705096566fdf32616e295eb96de45cc86cf2dada6c8eccdd6c6df3a36bc734426b7f01cc6a24140c69b08a8368e0721d688104866613f98e63e0daa36107235260ba6fd45ef28c9d5d81b6995c6f06355c07c1b45a25d20559c0a2355958c006577cac4656b3e7e055e5f96d55e3622d54c5c3a15476faa351b27c0b510967b8500991ba4ee0995c4e04f6154d005ddb4bb054c54b49022a485aadf045db94ff45553f88446036eb44052520
  | 7, 2 => 0xc1b2fdc6c13a6001c11c134cbf22fa52bda6d551bd816734b846c6edb805080eb78e6097b777c4cfb745e89db73af671b5a4d64fb5912182b55bb435b514ae47b4ae3d10afa095e0aec08c48adc0bf04ac9d4b7eac5bd2c7ab8d39dcab4ccaebaa1d5a1ca9adeff5a92d13a9a890d603a6f2a527a6cced3ca6b6a45ca5efcd55a58c0bbda55672b6a54d5282a4bc5e18a22673e6a1dd5d1fa1a99967a11191f49f0c4dd99ef5815a9e57715f9e0bca2b9d3b690a9b86401d9a552cae993a630598df513a948a120593da54a1928f37498eff2d2a8e9086588d32f1478a4be14e896d434e87ef607b8698f625848f919483d55b4e83ce9d0783b5fb2483b1fbbd
  | 7, 3 => 0xfb44f4a7fad5b815fa4d8e88f905cab7f88a04c2f6d0cfe9f66e5f27f5ef30d3f55246cef47418e3f367cc98f264f621f19517eaf10f8f43f0b3f493ee9f484bee630395ee587d50ee0f2c2aed853575ed10be9eeb7388ebeab87239ea9f905be9d2a346e8b96856e5d3c32de2bad37ce0dbc101e03cf6cadedfcd84dec127e9dc9f5b07dbbbd8b2db57c61adae8fa02da208f12d9ec8cf9d969bdaed8c49050d8b3a6c1d77898e0d739dc77d6cee20ad40d082ccf5bf914ce8cb071cd955fcccd88a925cd3d5fe9cc478247cbacd149cb214f4fc952a32ec799ca83c639282cc577fa23c5734682c56630fac45af3f8c3569fdbc24e5a2fc1e6d52bc1b73a56
  | 7, 4 => 0xff8e117afee3b517fc5978d2fbb3eaeffb7b65c8
  | 8, 0 => 0x2946da27281f54352770017725050bbd23d66c0123c8f7f1224ab559209f67772073dbac1f233dd11e7b260f1dedaf2f1cf51ab41c4f9d401bfa5e071b7a5e6c1b5837d81afe2ed51aea0a4d19cec221194af0fa19056fde1795e897168f19c1166637bb165c071913d5d6711383d22813741cbf1203cd3d12034bf411aa665d1134d98b1133706110fb98ac100673930fd78a7a0f3fa5900f0eb80d0e0815b50dd52f760d82bce40c773f860c5d09e50c0d30c80bfe0a830b0609310a39349c09de22d1089092cb07db97c8078c2302072f7f9a068a022605dedabf04d9263803b7b653031a46c5029f3d030207384501dbcf08011ae94c00e490f20028e6e6
  | 8, 1 => 0x52d9dbb352c743405288adbf51e8ca485169f3c24fb656414f47666b4d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34b8bd0864a0329c54999d4f84881287348262bfc47e83f48479eb2bf477d573b4729fcca4719203d46710d20455186bb44fac76444e8ce4a43007ac44210a9cf41bedf38416b83fa41579f7d40fbaa513ff68f7c3f3c68383e95daab3d4653de3d421e443cecc7523c82caf53c1a0eb13ac240543a93fdb63958a0f3394fb8b438e1339036b8da2f36749073366502913415ef493380ffa7326090e2321af59831e4c1ee316461b03157935130f8a7682ecb0af82e5ad0f42e4d59812c54b4db2b6edaf12a4383fa2a134ad9299e18fb
  | 8, 2 => 0x757c98e9757993917506df3b74a06e0473f5bfea73c806ee739aba4d716e180b712eded370c409cc709007b36ff842d26fe334a96fdeeb236f534a0a6e99fac66e1c139a6ddf9bf86ce1db266c7230226c3fb0cc6c2af9786be59fe46b70b38d6b6945db6aad1ab569a020e96990f250696c7d4d68f2e2c168cac957686b79bd67fd978d6722695266849277661c891c658d4dec657e3cb1653f8376650d018564fe0ced63e0daa3632cf89862e4a82461c4ca0961aab76f611f4c9560de9ed75faa0f485f42f66a5e76f40d5e46c38d5dfdfb1f5c09abb45b642e405ab1743c5aa50f235a3189ca58d9d417586cdc5d56f6dacc54faa4b653a138d5536d36bc
  | 8, 3 => 0x9c702a6a9c2db84899f3538199e605dd99a889eb988a940b9856c76d971576b396bfd52d95f6170295cf9faa95beaa3695a5e4029575775e936e5d7d92e93b1e92b76c1d924c0e44904481bd8fd5b8278e51afca8d8d8c8c8cf9d90f8bfe1f158bd5dd3d8b485b348af104c38a80765f890870db88d0581687d44ae6878bfb77873abcfc86ca8c49869920c38679d8ee863e8dca85618e7785096e75841082cd82912c538245fc6c81a96b4a81825f1680f8674380761e008059a2527fd0a08c7e66cd0b7e439ce07c5139427be224367ba151157b34b1e67a915ed17a73dcc57a4a86af79eed83c789c2ad6775fe21d76f5200b769239d87610422375835276
  | 8, 4 => 0xca247a61c9c5b1c5c88e04d1c7b2b977c749d4ecc665ab70c5d12534c3c94e1ec35c2706c31a71ffc28895cfc25b793ec1c7c6d9c1b2fdc6bffa6377bf932072bf043721be33af47bc61b383bc493651bb3c7291baf6b536bac7e909bac266c8ba5dd02cb94a71c2b91526ddb8d96746b8a6039ab873dd03b5f3d32ab54ee1f2b5416367b359fd8caf890e33aedf1bd4aec60e88ae42d19aacd12ef0ac905a35ac857047ac0707d9aba72f48ab8343f3aaab0016aa8f5ebaa9dcb0daa9167427a87d0737a8249728a7b45779a787170ba4a1cf37a4219285a2856c09a1f93924a02f27bea010f3a39f665d639ea809f79ddc40279d99e6009d5b548d9d4346a7
  | 8, 5 => 0xf3b5534ff2721ab8f1551f9cf11ca230f0cb414af0c94cbff023cf4befced22eef602a22ef56e089ef463ff4ed4cb68ceb9a0147eb693e5be98d012ee90c618ae8518078e7919837e7484ecae682d354e2699555e1daa23be1b418c1e04b7191e02ff8c6dffc3c88dfdc66f4df7e4a35df632782df4c7c1bdf3041e7def13f23dd4e61d9dd2676c2dcae7700dbadbba2db22e5a3d9ce1a0cd980a4dad8bf007fd8a178c2d85ec19bd85dc771d76b586dd744e4e4d7202886d5785759d56e1b5dd513ef94d3360f72d170931fd0a04b2ccf56029bcee4c0d7ce88a557ccaea0ebcbf8a2e1cb9ed109cb56f0a8cb4cccc0cb1b126ccaea6e3dcad798a1ca6f605d
  | 8, 6 => 0xff42f187ff1600c5fdae81a5fcfd74c7fc481500fbd7cab9fbb7c077fb443382fad91c3efa8ae9a3fa3b72c5f8213c27f7e6f7f4f7a2ccccf7965a78f6ba45b7f6b1a46cf65a6128f4ea3e47f4e5aef1f4873ac1
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6ddcd7784cd087d4bc56e85b2c2f82f95be137c31b398956eb2f317faaa179779a31aba4085e9baae63e0daa34328eb013f2081f1343d60ba2efa4227227957f712859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c20281200800006a0808580a2006280440101400800000508045514200000042020a03880000840808000a1010b22a401804548000c05100460c52006c8804000e0488000000001800c510103024400060388010a42100000000028a81440055150802b062900b249420000000000c8210801904a100650c5201
  | 1 => 0x82a08400c50488012a4a1000014c10101024400020388000403100314062000b1aa401804248000064080104402000002c203883548022a091003540a2006c8a8400d5008800004a080600552008a81c400160088002a0a10045406200001002001631480000000008080a20000200202c5028800000908082812200
  | 2 => 0x822000045440000848800010510000102200000384000003080000951000002a200004504000060880000c91000002c200004044000042880000841000000420000048402324a100621152002c02a40118304801aa0910045402200c222a40109420803188a900058122006a80c400160388002c0310060085200
  | 3 => 0x2008000100100000a820000314400000a0800010d1000020820000154400006a88000108100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1420006000820004000
  | 7, 0 => 0x2e48b151a50414182040c26481911a4078d103868c102c509100c386
  | 7, 1 => 0x62118d44846a11a8060c2e7c18e067871d2e70183166cd18326068d
  | 7, 2 => 0x5abc4035cb560856215251aa54214e986831a8c62520946a52a8520d
  | 7, 3 => 0x68cd28310c92881a3588d6034a944ab469c1a20b171034688109488d
  | 7, 4 => 0x1a30688108d2bb06e840d1a319b91021c081881b836c5069f10d4188
  | 7, 5 => 0x322018076fdf0d1a806881a34b0d1a451973e846a47a31e0d32206a5
  | 7, 6 => 0x3ef06c666cca0d8a70e8d403040d11121c084201972a2209f103600d
  | 7, 7 => 0x983468806326cc1b2c6b3949648d1a363b21b20195891d98d063442f
  | 7, 8 => 0x254884408
  | 8, 0 => 0xa60c6cea40d28806219d107392cfa00c427326440310367ce4b38417
  | 8, 1 => 0x4a969d80636b99ac34408a74cbd5113c6a51a6419f10952a3a622a19
  | 8, 2 => 0x1094403320c68db6206a19f3c453b4ccf974a646a5a7667b34b5d2a5
  | 8, 3 => 0x333acda105cca51a652df28b679f6636719a764188117845d4b712d9
  | 8, 4 => 0x1036c9f4e346d34a0f2d3b546d642f8f1331b66c8d3b846cf11812a5
  | 8, 5 => 0x116468d0652d4f4a952a110213d507646a5b53d2d129992d61a31288
  | 8, 6 => 0x293f0ddb23445432346adb53a7cea18a7b34b6a9a5a89698d9c0cf8d
  | 8, 7 => 0x4a0ec4e11669e3323418d0635683333a9a14b48ca566b67254a30c83
  | 8, 8 => 0x4a346684a0c459a77d08d9c96d25a73ed0819652d91a34403cf4ca66
  | 8, 9 => 0x4a967034b38408ab3c1a5426440311a4f88105068cb79c6834a20425
  | 8, 10 => 0x76ac8d3294ca54a0c659b82044ecc21288cd3868807912e81a501e1
  | 8, 11 => 0x105ed034b3e788ca869dab20c68d1966783b5a46971b4c6a5425700d
  | 8, 12 => 0x191066f599c9678307792ce1a2069f4b6af0d
  | 9, 0 => 0x30695283060d283060c1a5060c183060d2a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 424 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 464 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 37 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 37 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340183609412443565547102852895077302272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112418__k11_aux

theorem PEqualNP.Outside.V_meta_112418__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183609412443565547102852895077302272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183609412443565547102852895077302272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112418__k11_aux.upper, PEqualNP.Outside.V_meta_112418__k11_aux.lower⟩
