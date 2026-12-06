import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27357

def neg (l : ℕ) : ℕ :=
  if l % 2 == 0 then l + 1 else l - 1

def setBit (T u : ℕ) : ℕ := Nat.lor T (Nat.shiftLeft 1 u)

def subMask (C F : ℕ) : Bool := Nat.beq (Nat.land C F) C

def litVal (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) == (l % 2 == 0)

private def ClauseSat (a : ℕ → Bool) (C : ℕ) : Prop :=
  ∃ l, C.testBit l = true ∧ litVal a l = true

private def AllFalse (a : ℕ → Bool) (F : ℕ) : Prop :=
  ∀ l, F.testBit l = true → litVal a l = false

private theorem setBit_testBit (T u l : ℕ) :
    (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  change (T ||| (1 <<< u)).testBit l = _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem subMask_sound {C F : ℕ} (h : subMask C F = true) :
    ∀ l, C.testBit l = true → F.testBit l = true := by
  intro l hl
  have heq : Nat.land C F = C := Nat.eq_of_beq_eq_true h
  have htb : (C &&& F).testBit l = C.testBit l := congrArg (fun x => x.testBit l) heq
  rw [Nat.testBit_and, hl] at htb
  simpa using htb

private theorem litVal_neg (a : ℕ → Bool) (l : ℕ) : litVal a (neg l) = !litVal a l := by
  unfold neg litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    simp [h1, h2, h3]

private theorem conflict_sound {a : ℕ → Bool} {C F : ℕ}
    (hF : AllFalse a F) (hC : ClauseSat a C) (hs : subMask C F = true) : False := by
  obtain ⟨l, hl, hval⟩ := hC
  have hf := hF l (subMask_sound hs l hl)
  rw [hf] at hval
  exact Bool.false_ne_true hval

private theorem unit_sound {a : ℕ → Bool} {C F : ℕ} {u : ℕ}
    (hF : AllFalse a F) (hC : ClauseSat a C) (hs : subMask C (setBit F u) = true) :
    AllFalse a (setBit F (neg u)) := by
  have hu : litVal a u = true := by
    obtain ⟨l, hl, hval⟩ := hC
    have hm := subMask_sound hs l hl
    rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hm
    rcases hm with hFl | rfl
    · have hf := hF l hFl
      rw [hf] at hval
      exact False.elim (Bool.false_ne_true hval)
    · exact hval
  intro l hl
  rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with hFl | rfl
  · exact hF l hFl
  · rw [litVal_neg, hu]; rfl

def getC (T : List (List ℕ)) (i : ℕ) : ℕ :=
  (T.getD (i / 32) []).getD (i % 32) 0

def runHints (T : List (List ℕ)) (lim : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | F, [], hc => decide (hc < lim) && subMask (getC T hc) F
  | F, (h, u) :: hs, hc =>
      decide (h < lim) && subMask (getC T h) (setBit F u) &&
      runHints T lim (setBit F (neg u)) hs hc

private theorem runHints_sound {a : ℕ → Bool} (T : List (List ℕ)) (lim : ℕ)
    (hAll : ∀ i < lim, ClauseSat a (getC T i)) :
    ∀ (hs : List (ℕ × ℕ)) (F : ℕ) (hc : ℕ),
      AllFalse a F → runHints T lim F hs hc = true → False := by
  intro hs
  induction hs with
  | nil =>
    intro F hc hF hr
    simp only [runHints, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact conflict_sound hF (hAll hc hr.1) hr.2
  | cons p hs ih =>
    obtain ⟨h, u⟩ := p
    intro F hc hF hr
    simp only [runHints, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact ih (setBit F (neg u)) hc (unit_sound hF (hAll h hr.1.1) hr.1.2) hr.2

def checkSteps (T : List (List ℕ)) : ℕ → List (List (ℕ × ℕ) × ℕ) → Bool
  | _, [] => true
  | lim, (hs, hc) :: rest =>
      runHints T lim (getC T lim) hs hc && checkSteps T (lim + 1) rest

private theorem checkSteps_sound {a : ℕ → Bool} (T : List (List ℕ)) :
    ∀ (lim : ℕ) (steps : List (List (ℕ × ℕ) × ℕ)),
      (∀ i < lim, ClauseSat a (getC T i)) →
      checkSteps T lim steps = true →
      ∀ i < lim + steps.length, ClauseSat a (getC T i) := by
  intro lim steps
  induction steps generalizing lim with
  | nil => intro hAll _ i hi; exact hAll i (by simpa using hi)
  | cons st rest ih =>
    obtain ⟨hs, hc⟩ := st
    intro hAll hchk
    simp only [checkSteps, Bool.and_eq_true] at hchk
    have hCur : ClauseSat a (getC T lim) := by
      by_contra hnot
      have hF : AllFalse a (getC T lim) := by
        intro l hl
        cases hv : litVal a l with
        | false => rfl
        | true => exact False.elim (hnot ⟨l, hl, hv⟩)
      exact runHints_sound T lim hAll hs (getC T lim) hc hF hchk.1
    have hNext : ∀ i < lim + 1, ClauseSat a (getC T i) := by
      intro i hi
      by_cases hlt : i < lim
      · exact hAll i hlt
      · have heq : i = lim := by omega
        simpa [heq] using hCur
    have hRes := ih (lim + 1) hNext hchk.2
    intro i hi
    exact hRes i (by simp only [List.length_cons] at hi; omega)

def asgn (f : ℕ → Fin 3) (x : ℕ) : Bool := decide ((f (x / 3)).val = x % 3)

def aloMask (v : ℕ) : ℕ :=
  (List.range 3).foldl (fun acc c => setBit acc (2 * (v * 3 + c))) 0

def edgeMask (u w c : ℕ) : ℕ :=
  setBit (setBit 0 (2 * (u * 3 + c) + 1)) (2 * (w * 3 + c) + 1)

def unitMask (v c : ℕ) : ℕ := setBit 0 (2 * (v * 3 + c))

private theorem foldl_setBit_mem (v : ℕ) :
    ∀ (cs : List ℕ) (acc : ℕ) (c : ℕ),
      (acc.testBit (2 * (v * 3 + c)) = true ∨ c ∈ cs) →
      (cs.foldl (fun a x => setBit a (2 * (v * 3 + x))) acc).testBit (2 * (v * 3 + c)) = true := by
  intro cs
  induction cs with
  | nil =>
    intro acc c h
    rcases h with h | h
    · exact h
    · cases h
  | cons x xs ih =>
    intro acc c h
    apply ih
    rcases h with h | h
    · left; rw [setBit_testBit, h]; rfl
    · simp only [List.mem_cons] at h
      rcases h with rfl | hx
      · left; rw [setBit_testBit]; simp
      · right; exact hx

private theorem alo_sat (f : ℕ → Fin 3) (v : ℕ) : ClauseSat (asgn f) (aloMask v) := by
  refine ⟨2 * (v * 3 + (f v).val), ?_, ?_⟩
  · exact foldl_setBit_mem v (List.range 3) 0 (f v).val (Or.inr (List.mem_range.2 (f v).isLt))
  · unfold litVal asgn
    have hdiv : (2 * (v * 3 + (f v).val)) / 2 = v * 3 + (f v).val := by omega
    have hmod : (2 * (v * 3 + (f v).val)) % 2 = 0 := by omega
    have hlt : (f v).val < 3 := (f v).isLt
    have hq : (v * 3 + (f v).val) / 3 = v := by omega
    have hr : (v * 3 + (f v).val) % 3 = (f v).val := by omega
    simp [hdiv, hmod, hq, hr]

private theorem edge_sat (f : ℕ → Fin 3) {u w : ℕ} (hne : f u ≠ f w) (c : ℕ) (hc : c < 3) :
    ClauseSat (asgn f) (edgeMask u w c) := by
  by_cases hu : (f u).val = c
  · have hw : (f w).val ≠ c := fun h => hne (Fin.ext (hu.trans h.symm))
    refine ⟨2 * (w * 3 + c) + 1, ?_, ?_⟩
    · unfold edgeMask; rw [setBit_testBit]; simp
    · unfold litVal asgn
      have hdiv : (2 * (w * 3 + c) + 1) / 2 = w * 3 + c := by omega
      have hmod : (2 * (w * 3 + c) + 1) % 2 = 1 := by omega
      have hq : (w * 3 + c) / 3 = w := by omega
      have hr : (w * 3 + c) % 3 = c := by omega
      simp [hdiv, hmod, hq, hr, hw]
  · refine ⟨2 * (u * 3 + c) + 1, ?_, ?_⟩
    · unfold edgeMask; rw [setBit_testBit, setBit_testBit]; simp
    · unfold litVal asgn
      have hdiv : (2 * (u * 3 + c) + 1) / 2 = u * 3 + c := by omega
      have hmod : (2 * (u * 3 + c) + 1) % 2 = 1 := by omega
      have hq : (u * 3 + c) / 3 = u := by omega
      have hr : (u * 3 + c) % 3 = c := by omega
      simp [hdiv, hmod, hq, hr, hu]

private theorem unit_sat (f : ℕ → Fin 3) {v c : ℕ} (hc : c < 3) (h : (f v).val = c) :
    ClauseSat (asgn f) (unitMask v c) := by
  refine ⟨2 * (v * 3 + c), ?_, ?_⟩
  · unfold unitMask; rw [setBit_testBit]; simp
  · unfold litVal asgn
    have hdiv : (2 * (v * 3 + c)) / 2 = v * 3 + c := by omega
    have hmod : (2 * (v * 3 + c)) % 2 = 0 := by omega
    have hq : (v * 3 + c) / 3 = v := by omega
    have hr : (v * 3 + c) % 3 = c := by omega
    simp [hdiv, hmod, hq, hr, h]

def origClauses (E : List (ℕ × ℕ)) : List ℕ :=
  (List.range 30).map aloMask ++
  E.flatMap (fun e => (List.range 3).map (fun c => edgeMask e.1 e.2 c)) ++
  [unitMask 7 0, unitMask 17 1]

private theorem orig_sat (f : ℕ → Fin 3) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2)
    (ha : (f 7).val = 0) (hb : (f 17).val = 1) :
    ∀ C ∈ origClauses E, ClauseSat (asgn f) C := by
  intro C hC
  simp only [origClauses, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with (⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩) | (rfl | rfl)
  · exact alo_sat f v
  · exact edge_sat f (hE e he) c hc
  · exact unit_sat f (by decide) ha
  · exact unit_sat f (by decide) hb

def swap (x y z : Fin 3) : Fin 3 :=
  if z = x then y else if z = y then x else z

private theorem swap_invol (x y z : Fin 3) : swap x y (swap x y z) = z := by
  unfold swap
  by_cases h1 : z = x
  · simp [h1]
  · by_cases h2 : z = y
    · simp [h2]
    · simp [h1, h2]

private theorem swap_ne {x y a b : Fin 3} (h : a ≠ b) : swap x y a ≠ swap x y b := by
  intro he
  have := congrArg (swap x y) he
  rw [swap_invol, swap_invol] at this
  exact h this

def E0 : List (ℕ × ℕ) := [(0, 8), (0, 10), (0, 14), (0, 25), (1, 10), (1, 20), (1, 29), (2, 12), (2, 13), (2, 20), (2, 21), (3, 5), (3, 7), (3, 18), (3, 28), (4, 16), (4, 19), (4, 22), (5, 12), (5, 13), (5, 27), (6, 10), (6, 14), (6, 26), (6, 29), (7, 13), (7, 17), (7, 28), (8, 9), (8, 11), (8, 15), (9, 20), (9, 24), (10, 15), (11, 23), (11, 24), (11, 25), (12, 16), (12, 22), (13, 17), (14, 20), (15, 20), (16, 27), (17, 21), (17, 28), (18, 21), (18, 26), (18, 27), (19, 20), (19, 27), (20, 22), (20, 23), (20, 25), (21, 28), (23, 29), (24, 26), (24, 29)]

private def b0 : List ℕ := [0x15, 0x540, 0x15000, 0x540000, 0x15000000, 0x540000000, 0x15000000000, 0x540000000000, 0x15000000000000, 0x540000000000000, 0x15000000000000000, 0x540000000000000000, 0x15000000000000000000, 0x540000000000000000000, 0x15000000000000000000000, 0x540000000000000000000000, 0x15000000000000000000000000, 0x540000000000000000000000000, 0x15000000000000000000000000000, 0x540000000000000000000000000000, 0x15000000000000000000000000000000, 0x540000000000000000000000000000000, 0x15000000000000000000000000000000000, 0x540000000000000000000000000000000000, 0x15000000000000000000000000000000000000, 0x540000000000000000000000000000000000000, 0x15000000000000000000000000000000000000000, 0x540000000000000000000000000000000000000000, 0x15000000000000000000000000000000000000000000, 0x540000000000000000000000000000000000000000000, 0x2000000000002, 0x8000000000008]
private def b1 : List ℕ := [0x20000000000020, 0x2000000000000002, 0x8000000000000008, 0x20000000000000020, 0x2000000000000000000002, 0x8000000000000000000008, 0x20000000000000000000020, 0x80000000000000000000000000000000000002, 0x200000000000000000000000000000000000008, 0x800000000000000000000000000000000000020, 0x2000000000000080, 0x8000000000000200, 0x20000000000000800, 0x2000000000000000000000000000080, 0x8000000000000000000000000000200, 0x20000000000000000000000000000800, 0x80000000000000000000000000000000000000000080, 0x200000000000000000000000000000000000000000200, 0x800000000000000000000000000000000000000000800, 0x2000000000000002000, 0x8000000000000008000, 0x20000000000000020000, 0x80000000000000002000, 0x200000000000000008000, 0x800000000000000020000, 0x2000000000000000000000000002000, 0x8000000000000000000000000008000, 0x20000000000000000000000000020000, 0x80000000000000000000000000002000, 0x200000000000000000000000000008000, 0x800000000000000000000000000020000, 0x80080000]
private def b2 : List ℕ := [0x200200000, 0x800800000, 0x80000080000, 0x200000200000, 0x800000800000, 0x2000000000000000000000080000, 0x8000000000000000000000200000, 0x20000000000000000000000800000, 0x2000000000000000000000000000000000000080000, 0x8000000000000000000000000000000000000200000, 0x20000000000000000000000000000000000000800000, 0x2000000000000000002000000, 0x8000000000000000008000000, 0x20000000000000000020000000, 0x80000000000000000000002000000, 0x200000000000000000000008000000, 0x800000000000000000000020000000, 0x2000000000000000000000000002000000, 0x8000000000000000000000000008000000, 0x20000000000000000000000000020000000, 0x2000000000080000000, 0x8000000000200000000, 0x20000000000800000000, 0x80000000000080000000, 0x200000000000200000000, 0x800000000000800000000, 0x80000000000000000000000000000000080000000, 0x200000000000000000000000000000000200000000, 0x800000000000000000000000000000000800000000, 0x2000002000000000, 0x8000008000000000, 0x20000020000000000]
private def b3 : List ℕ := [0x2000000000002000000000, 0x8000000000008000000000, 0x20000000000020000000000, 0x2000000000000000000000000000002000000000, 0x8000000000000000000000000000008000000000, 0x20000000000000000000000000000020000000000, 0x80000000000000000000000000000000002000000000, 0x200000000000000000000000000000000008000000000, 0x800000000000000000000000000000000020000000000, 0x80000000080000000000, 0x200000000200000000000, 0x800000000800000000000, 0x80000000000000080000000000, 0x200000000000000200000000000, 0x800000000000000800000000000, 0x2000000000000000000000000000000080000000000, 0x8000000000000000000000000000000200000000000, 0x20000000000000000000000000000000800000000000, 0x82000000000000, 0x208000000000000, 0x820000000000000, 0x80002000000000000, 0x200008000000000000, 0x800020000000000000, 0x80000000002000000000000, 0x200000000008000000000000, 0x800000000020000000000000, 0x2000000000000000080000000000000, 0x8000000000000000200000000000000, 0x20000000000000000800000000000000, 0x2000000000000000000000080000000000000, 0x8000000000000000000000200000000000000]
private def b4 : List ℕ := [0x20000000000000000000000800000000000000, 0x80000002000000000000000, 0x200000008000000000000000, 0x800000020000000000000000, 0x80000000000000000080000000000000000, 0x200000000000000000200000000000000000, 0x800000000000000000800000000000000000, 0x2000000000000000000080000000000000000, 0x8000000000000000000200000000000000000, 0x20000000000000000000800000000000000000, 0x80000000000000000000080000000000000000, 0x200000000000000000000200000000000000000, 0x800000000000000000000800000000000000000, 0x2000002000000000000000000, 0x8000008000000000000000000, 0x20000020000000000000000000, 0x2000000000000002000000000000000000, 0x8000000000000008000000000000000000, 0x20000000000000020000000000000000000, 0x80000080000000000000000000, 0x200000200000000000000000000, 0x800000800000000000000000000, 0x2000000002000000000000000000000, 0x8000000008000000000000000000000, 0x20000000020000000000000000000000, 0x2000000080000000000000000000000, 0x8000000200000000000000000000000, 0x20000000800000000000000000000000, 0x80000000000000002000000000000000000000000, 0x200000000000000008000000000000000000000000, 0x800000000000000020000000000000000000000000, 0x80000080000000000000000000000000]
private def b5 : List ℕ := [0x200000200000000000000000000000000, 0x800000800000000000000000000000000, 0x2000000000000000080000000000000000000000000, 0x8000000000000000200000000000000000000000000, 0x20000000000000000800000000000000000000000000, 0x80002000000000000000000000000000, 0x200008000000000000000000000000000, 0x800020000000000000000000000000000, 0x2000000000002000000000000000000000000000, 0x8000000000008000000000000000000000000000, 0x20000000000020000000000000000000000000000, 0x80000000000002000000000000000000000000000, 0x200000000000008000000000000000000000000000, 0x800000000000020000000000000000000000000000, 0x2080000000000000000000000000000, 0x8200000000000000000000000000000, 0x20800000000000000000000000000000, 0x80000000000080000000000000000000000000000, 0x200000000000200000000000000000000000000000, 0x800000000000800000000000000000000000000000, 0x2002000000000000000000000000000000, 0x8008000000000000000000000000000000, 0x20020000000000000000000000000000000, 0x80002000000000000000000000000000000, 0x200008000000000000000000000000000000, 0x800020000000000000000000000000000000, 0x80000002000000000000000000000000000000, 0x200000008000000000000000000000000000000, 0x800000020000000000000000000000000000000, 0x2000000000080000000000000000000000000000000, 0x8000000000200000000000000000000000000000000, 0x20000000000800000000000000000000000000000000]
private def b6 : List ℕ := [0x80000000080000000000000000000000000000000000, 0x200000000200000000000000000000000000000000000, 0x800000000800000000000000000000000000000000000, 0x2002000000000000000000000000000000000000, 0x8008000000000000000000000000000000000000, 0x20020000000000000000000000000000000000000, 0x80000002000000000000000000000000000000000000, 0x200000008000000000000000000000000000000000000, 0x800000020000000000000000000000000000000000000, 0x40000000000, 0x100000000000000000000000000, 0x80000, 0x80000000000000000000, 0x2000000000000000000000000000000000000000000, 0x200000000000000000000, 0x200000000000000000000000000000000, 0x8000000000000000000000000000000000000000000, 0x400000000000000000000, 0x10000000000000000000000000000000000000000000, 0x20000, 0x800000000, 0x800000, 0x800000000000000000000000000000000, 0x100000, 0x40000000000000000000000000000000, 0x200000000, 0x8000000000000000000000000000, 0x2000, 0x2000000000000000000000000000, 0x40000000, 0x4000, 0x10000000000000000000000000000]
private def b7 : List ℕ := [0x2000000000000000000, 0x80000000000000000000000000000000000000000, 0x8000000000000000000, 0x8000000000000000000000000000000, 0x20000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000, 0x10000000000000000000, 0x8000000000000000000000000, 0x200000000000000000000000000000, 0x20000000000000000000000000, 0x20000000000000000000000000000000000, 0x1000000000000000000000000, 0x2000000, 0x400000001002000000000004, 0x800000000000020000000008000000000000000000000, 0x400000000000000000000100001000000000008, 0x800000000000020000000000000000000000000000000, 0x2000000000000000000000000000000, 0x10000000000000000000000000000000, 0x800, 0x800000000000000, 0x20000000000000000000000, 0x800000000000000000000000, 0x800000000000000000000000000000000000, 0x800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000, 0x200000000000000000000000000000008000000000000, 0x8000000000000, 0x2000000000000000000000002000000000000, 0x2000000000000, 0x10000000000000]
private def b8 : List ℕ := [0x20, 0x800000000000000000, 0x200000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000, 0x80, 0x2000000000, 0x80000000000000000000000000000000000, 0x100, 0x100000000000000000000000000000000000, 0x8000000000000000, 0x200000000000000000, 0x8, 0x1, 0x2000000000000000, 0x2000000000000000000000, 0x10000000000000000, 0x4000000000000000000000, 0x20000000000, 0x8000000000, 0x0]

def tbl : List (List ℕ) := [b0, b1, b2, b3, b4, b5, b6, b7, b8]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem orig_ok :
    (origClauses E0).length == 203 &&
    (List.range 203).all (fun i => getC tbl i == (origClauses E0).getD i 0) = true := by
  decide +kernel

private theorem sym_edge_mem : (7, 17) ∈ E0 := by decide

private theorem final_empty : getC tbl 275 = 0 := by decide

set_option maxRecDepth 16384 in
private def steps0 : List (List (ℕ × ℕ) × ℕ) := [
  ([(201, 42)], 66),
  ([(201, 42)], 105),
  ([(201, 42)], 111),
  ([(202, 104)], 148),
  ([(202, 104)], 160),
  ([(202, 104)], 163),
  ([(206, 81), (204, 79)], 13),
  ([(208, 171), (205, 169)], 28),
  ([(209, 82)], 56),
  ([(209, 82)], 89),
  ([(210, 172)], 74),
  ([(210, 172)], 191),
  ([(213, 23), (203, 19)], 3),
  ([(214, 131), (207, 129)], 21),
  ([(215, 20)], 64),
  ([(215, 20)], 70),
  ([(216, 126)], 60),
  ([(216, 126)], 165),
  ([(217, 33), (212, 35)], 5),
  ([(219, 13), (211, 17)], 2),
  ([(220, 109), (218, 111)], 18),
  ([(221, 30)], 84),
  ([(221, 30)], 90),
  ([(222, 14)], 52),
  ([(222, 14)], 58),
  ([(223, 112)], 170),
  ([(223, 112)], 173),
  ([(225, 163), (229, 167)], 27),
  ([(226, 75), (224, 73)], 12),
  ([(230, 164)], 157),
  ([(230, 164)], 178),
  ([(231, 76)], 143),
  ([(231, 76)], 146),
  ([(232, 99), (234, 101)], 16),
  ([(236, 96)], 75),
  ([(30, 1), (120, 91), (0, 4), (15, 92), (35, 65), (130, 63)], 10),
  ([(228, 161), (188, 155), (155, 95), (125, 59), (200, 149), (104, 41), (37, 3), (97, 39), (6, 36), (93, 61), (99, 157), (238, 49), (26, 158), (196, 147), (24, 144), (126, 55), (135, 67), (9, 56), (115, 51), (8, 52), (32, 5), (119, 71), (0, 0), (11, 68), (39, 151), (139, 153)], 25),
  ([(31, 51), (40, 153), (8, 52), (25, 150), (119, 71), (138, 67)], 11),
  ([(228, 161), (200, 149), (104, 41), (125, 59), (152, 89), (155, 95), (188, 155), (239, 87), (14, 84), (36, 1), (96, 37), (6, 38), (94, 63), (100, 159), (26, 156), (195, 145), (24, 146), (127, 57), (136, 69), (9, 54), (114, 49), (240, 3), (0, 4), (32, 53), (35, 65), (8, 50), (10, 60), (121, 93), (129, 91)], 15),
  ([(233, 117), (235, 137), (237, 25), (174, 115), (180, 133), (19, 118), (22, 134), (80, 29), (82, 27)], 4),
  ([(242, 121), (227, 123)], 20),
  ([(243, 124)], 47),
  ([(243, 124)], 125),
  ([(243, 124)], 152),
  ([(243, 124)], 155),
  ([(243, 124)], 185),
  ([(243, 124)], 188),
  ([(243, 124)], 241),
  ([(245, 59), (248, 143), (115, 57), (9, 54), (126, 145), (118, 69), (193, 141), (199, 147), (23, 138), (24, 148), (132, 67), (137, 71)], 11),
  ([(247, 95), (250, 179), (244, 11), (246, 89), (31, 3), (121, 93), (15, 90), (129, 61), (251, 177), (29, 174), (48, 7), (102, 37), (1, 8), (43, 63), (10, 64), (35, 5), (95, 41), (0, 0), (6, 38), (36, 85), (97, 87)], 14),
  ([(228, 161), (250, 179), (244, 11), (247, 95), (246, 89), (120, 91), (15, 92), (130, 63), (195, 157), (198, 175), (26, 158), (29, 176), (100, 39), (49, 9), (1, 6), (42, 61), (238, 2), (10, 64), (37, 87), (95, 41), (14, 84), (6, 36)], 96),
  ([(245, 59), (248, 143), (250, 179), (244, 11), (247, 95), (246, 89), (114, 55), (117, 67), (120, 91), (9, 56), (15, 92), (127, 147), (130, 63), (253, 145), (24, 148), (137, 71), (11, 68), (133, 141), (23, 138), (192, 175), (29, 176), (49, 9), (103, 39), (1, 6), (42, 61), (238, 2), (10, 64), (37, 87), (95, 41), (14, 84), (6, 36)], 96),
  ([(254, 49), (252, 51)], 8),
  ([(255, 52)], 32),
  ([(255, 52)], 119),
  ([(244, 11), (248, 143), (257, 71), (249, 155), (256, 5), (246, 89), (49, 9), (103, 39), (193, 141), (1, 6), (23, 138), (42, 61), (132, 67), (11, 68), (139, 153), (25, 150), (39, 1), (0, 2), (34, 63), (37, 87), (10, 64), (14, 84), (95, 41), (96, 37)], 6),
  ([(258, 177), (250, 179)], 29),
  ([(259, 174)], 48),
  ([(259, 174)], 102),
  ([(259, 174)], 192),
  ([(260, 7), (244, 11)], 1),
  ([(262, 139), (248, 143)], 23),
  ([(263, 8)], 43),
  ([(264, 140)], 133),
  ([(266, 69), (254, 49), (249, 155)], 240),
  ([(267, 3), (256, 5)], 0),
  ([(268, 0)], 33),
  ([(268, 0)], 36),
  ([(269, 61), (265, 63)], 10),
  ([(270, 85), (246, 89)], 14),
  ([(271, 64)], 95),
  ([(272, 86)], 97),
  ([(273, 41), (274, 39), (261, 37)], 6)
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem seg0 : checkSteps tbl 203 steps0 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem refute (f : ℕ → Fin 3)
    (hE : ∀ e ∈ E0, f e.1 ≠ f e.2)
    (ha : (f 7).val = 0) (hb : (f 17).val = 1) : False := by
  have hOrig := Bool.and_eq_true_iff.mp orig_ok
  have hLen : (origClauses E0).length = 203 := Nat.eq_of_beq_eq_true hOrig.1
  have hEq : ∀ i < 203, getC tbl i = (origClauses E0).getD i 0 := by
    intro i hi
    have := List.all_eq_true.mp hOrig.2 i (List.mem_range.2 hi)
    exact Nat.eq_of_beq_eq_true this
  have hAll : ∀ i < 203, ClauseSat (asgn f) (getC tbl i) := by
    intro i hi
    rw [hEq i hi]
    have hi' : i < (origClauses E0).length := hLen.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact orig_sat f E0 hE ha hb _ (List.getElem_mem hi')
  have hAll : ∀ i < 276, ClauseSat (asgn f) (getC tbl i) :=
    fun i hi => checkSteps_sound tbl 203 steps0 hAll seg0 i (by rw [show steps0.length = 73 by decide]; exact hi)
  have hBot : ClauseSat (asgn f) (getC tbl 275) := hAll 275 (by decide)
  rw [final_empty] at hBot
  obtain ⟨l, hl, _⟩ := hBot
  simp at hl

end PEqualNP.Outside.L_lib_27357

theorem PEqualNP.Outside.L_lib_27357 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 8), (0, 10), (0, 14), (0, 25), (1, 10), (1, 20), (1, 29), (2, 12), (2, 13), (2, 20), (2, 21), (3, 5), (3, 7), (3, 18), (3, 28), (4, 16), (4, 19), (4, 22), (5, 12), (5, 13), (5, 27), (6, 10), (6, 14), (6, 26), (6, 29), (7, 13), (7, 17), (7, 28), (8, 9), (8, 11), (8, 15), (9, 20), (9, 24), (10, 15), (11, 23), (11, 24), (11, 25), (12, 16), (12, 22), (13, 17), (14, 20), (15, 20), (16, 27), (17, 21), (17, 28), (18, 21), (18, 26), (18, 27), (19, 20), (19, 27), (20, 22), (20, 23), (20, 25), (21, 28), (23, 29), (24, 26), (24, 29)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let f1 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_27357.swap (col 7) c0 (col v)
  have hf1 : ∀ e ∈ PEqualNP.Outside.L_lib_27357.E0, f1 e.1 ≠ f1 e.2 := fun e he => PEqualNP.Outside.L_lib_27357.swap_ne (h e he)
  have hf1a : f1 7 = c0 := by simp [f1, PEqualNP.Outside.L_lib_27357.swap]
  have hf1ab : f1 17 ≠ c0 := by
    intro heq
    exact hf1 (7, 17) PEqualNP.Outside.L_lib_27357.sym_edge_mem (hf1a.trans heq.symm)
  let f2 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_27357.swap (f1 17) c1 (f1 v)
  have hf2 : ∀ e ∈ PEqualNP.Outside.L_lib_27357.E0, f2 e.1 ≠ f2 e.2 := fun e he => PEqualNP.Outside.L_lib_27357.swap_ne (hf1 e he)
  have hf2a : (f2 7).val = 0 := by
    have h01 : c0 ≠ c1 := by decide
    have hne : c0 ≠ f1 17 := Ne.symm hf1ab
    have hval : f2 7 = c0 := by simp [f2, PEqualNP.Outside.L_lib_27357.swap, hf1a, hne, h01]
    rw [hval]
  have hf2b : (f2 17).val = 1 := by
    have hval : f2 17 = c1 := by simp [f2, PEqualNP.Outside.L_lib_27357.swap]
    rw [hval]
  exact PEqualNP.Outside.L_lib_27357.refute f2 hf2 hf2a hf2b
