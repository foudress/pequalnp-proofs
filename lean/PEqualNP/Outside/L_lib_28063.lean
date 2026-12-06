import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28063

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
  (List.range 100).map aloMask ++
  E.flatMap (fun e => (List.range 3).map (fun c => edgeMask e.1 e.2 c)) ++
  [unitMask 3 0, unitMask 31 1]

private theorem orig_sat (f : ℕ → Fin 3) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2)
    (ha : (f 3).val = 0) (hb : (f 31).val = 1) :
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

def E0 : List (ℕ × ℕ) := [(0, 23), (0, 40), (0, 51), (1, 5), (1, 17), (1, 88), (1, 98), (2, 12), (2, 28), (2, 60), (2, 93), (3, 24), (3, 31), (3, 32), (3, 36), (3, 37), (3, 41), (3, 42), (3, 43), (3, 57), (3, 63), (3, 74), (3, 77), (3, 78), (3, 81), (3, 85), (3, 99), (4, 55), (4, 62), (4, 66), (4, 89), (5, 19), (5, 29), (5, 69), (6, 27), (6, 62), (6, 68), (6, 89), (7, 35), (7, 59), (7, 75), (7, 83), (8, 17), (8, 46), (8, 70), (8, 98), (9, 15), (9, 18), (9, 19), (9, 92), (10, 16), (10, 47), (10, 54), (10, 92), (11, 33), (11, 53), (11, 56), (11, 71), (12, 22), (12, 70), (12, 78), (13, 24), (13, 81), (13, 82), (13, 94), (14, 42), (14, 63), (14, 84), (14, 87), (15, 64), (15, 65), (15, 95), (16, 23), (16, 38), (17, 47), (17, 67), (18, 38), (18, 40), (18, 65), (19, 88), (19, 95), (20, 23), (20, 38), (20, 40), (21, 58), (21, 72), (21, 76), (21, 91), (22, 52), (22, 60), (22, 61), (23, 28), (23, 44), (23, 48), (23, 54), (23, 86), (23, 93), (24, 34), (25, 52), (25, 61), (25, 64), (25, 95), (26, 41), (26, 57), (26, 59), (26, 97), (27, 30), (27, 75), (27, 83), (28, 71), (29, 50), (29, 72), (29, 98), (30, 36), (30, 89), (30, 99), (31, 47), (31, 54), (31, 67), (32, 73), (32, 79), (33, 44), (33, 48), (33, 58), (34, 43), (34, 55), (34, 94), (35, 74), (35, 77), (35, 90), (36, 80), (37, 68), (37, 96), (38, 92), (39, 46), (39, 72), (39, 91), (39, 98), (40, 76), (41, 96), (42, 79), (43, 80), (44, 71), (45, 73), (45, 79), (45, 82), (45, 97), (46, 61), (46, 64), (47, 88), (48, 51), (49, 57), (49, 81), (49, 82), (49, 97), (50, 53), (50, 56), (50, 69), (51, 58), (51, 76), (52, 53), (52, 69), (53, 60), (55, 80), (55, 84), (56, 58), (56, 72), (59, 90), (59, 96), (60, 71), (61, 70), (62, 85), (62, 86), (63, 66), (64, 91), (65, 76), (65, 91), (66, 84), (66, 86), (67, 70), (67, 78), (68, 75), (68, 85), (69, 95), (73, 77), (73, 90), (74, 83), (75, 96), (78, 93), (79, 87), (80, 89), (82, 87), (83, 99), (84, 94), (87, 94), (88, 92), (90, 97)]

private theorem listSet_getD {α : Type} (xs : List α) (i j : ℕ) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD j d = if i = j then v else xs.getD j d := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.set_cons_succ, List.getD_cons_succ]
        have hi' : i < xs.length := by simpa using hi
        simpa [Nat.succ_inj] using ih i j hi'

def dbGet (db : List (List ℕ)) (i : ℕ) : ℕ :=
  (db.getD (i / 64) []).getD (i % 64) 0

def dbSet (db : List (List ℕ)) (i v : ℕ) : List (List ℕ) :=
  let b := i / 64
  db.set b ((db.getD b []).set (i % 64) v)

private def dbOk (db : List (List ℕ)) : Prop :=
  db.length = 40 ∧ ∀ b ∈ db, b.length = 64

private theorem dbSet_ok {db : List (List ℕ)} {i v : ℕ}
    (hok : dbOk db) (hi : i < 2560) : dbOk (dbSet db i v) := by
  have hb : i / 64 < db.length := by rw [hok.1]; omega
  refine ⟨by simp [dbSet, hok.1], fun b hmem => ?_⟩
  rcases List.mem_of_mem_set hmem with hmem | rfl
  · exact hok.2 b hmem
  · simp only [List.length_set]
    have hmem0 : db.getD (i / 64) [] ∈ db := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
      exact List.getElem_mem hb
    exact hok.2 _ hmem0

private theorem dbGet_dbSet {db : List (List ℕ)} {i j v : ℕ}
    (hok : dbOk db) (hi : i < 2560) (hj : j < 2560) :
    dbGet (dbSet db i v) j = if j = i then v else dbGet db j := by
  have hb : i / 64 < db.length := by rw [hok.1]; omega
  have hblen : (db.getD (i / 64) []).length = 64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
    exact hok.2 _ (List.getElem_mem hb)
  have hm : i % 64 < (db.getD (i / 64) []).length := by rw [hblen]; omega
  unfold dbGet dbSet
  rw [listSet_getD db (i / 64) (j / 64) _ [] hb]
  by_cases hbq : i / 64 = j / 64
  · rw [if_pos hbq, listSet_getD _ (i % 64) (j % 64) v 0 hm, ← hbq]
    by_cases hmq : i % 64 = j % 64
    · have hij : j = i := by omega
      simp [hmq, hij]
    · have hij : j ≠ i := by omega
      simp [hmq, hij]
  · have hij : j ≠ i := by omega
    simp [hbq, hij]

def evenMask : ℕ := 0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem evenMask_bit : ∀ u < 600, evenMask.testBit u = decide (u % 2 = 0) := by
  decide +kernel

def unitNegMask (P : ℕ) : ℕ :=
  if Nat.beq (Nat.land P evenMask) 0 then Nat.shiftRight P 1 else Nat.shiftLeft P 1

private theorem pow2_unique : ∀ (u P l : ℕ),
    Nat.land P (Nat.sub P 1) = 0 → P.testBit u = true → P.testBit l = true → l = u := by
  intro u
  induction u with
  | zero =>
    intro P l hpow hu hl
    cases l with
    | zero => rfl
    | succ l' =>
      have hP0 : P % 2 = 1 := by
        have := hu; rw [Nat.testBit_zero] at this; simpa using this
      have hsub : P - 1 = 2 * (P / 2) := by omega
      have htb : (P &&& (P - 1)).testBit (l' + 1) = false := by rw [hpow]; simp
      rw [Nat.testBit_and, hl, Bool.true_and, hsub, Nat.testBit_mul_two_succ] at htb
      have hdiv : P.testBit (l' + 1) = (P / 2).testBit l' := by
        rw [Nat.testBit_succ]
      rw [hdiv] at hl
      rw [hl] at htb
      exact absurd htb (by simp)
  | succ u' ih =>
    intro P l hpow hu hl
    by_cases hP0 : P % 2 = 1
    · have hu0 : P.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hP0]
      have hsub : P - 1 = 2 * (P / 2) := by omega
      have htb : (P &&& (P - 1)).testBit (u' + 1) = false := by rw [hpow]; simp
      rw [Nat.testBit_and, hu, Bool.true_and, hsub, Nat.testBit_mul_two_succ] at htb
      have hdiv : P.testBit (u' + 1) = (P / 2).testBit u' := Nat.testBit_succ P u'
      rw [hdiv] at hu; rw [hu] at htb; exact absurd htb (by simp)
    · have hPeven : P % 2 = 0 := by omega
      have hPpos : 0 < P := by
        by_contra h0
        have : P = 0 := by omega
        subst this; simp at hu
      have hdivpos : 0 < P / 2 := by omega
      have hpow' : Nat.land (P / 2) (Nat.sub (P / 2) 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have h1 : (P / 2).testBit k = P.testBit (k + 1) := (Nat.testBit_succ P k).symm
        have hsub : (P - 1) / 2 = P / 2 - 1 := by omega
        have h2 : (P / 2 - 1).testBit k = (P - 1).testBit (k + 1) := by
          rw [← hsub]; exact (Nat.testBit_succ (P - 1) k).symm
        change ((P / 2) &&& (P / 2 - 1)).testBit k = (0 : ℕ).testBit k
        rw [Nat.testBit_and, h1, h2, ← Nat.testBit_and]
        change (Nat.land P (Nat.sub P 1)).testBit (k + 1) = (0 : ℕ).testBit k
        rw [hpow]; simp
      cases l with
      | zero =>
        rw [Nat.testBit_zero] at hl
        simp [hPeven] at hl
      | succ l' =>
        have hu' : (P / 2).testBit u' = true := by rw [← Nat.testBit_succ]; exact hu
        have hl' : (P / 2).testBit l' = true := by rw [← Nat.testBit_succ]; exact hl
        exact congrArg Nat.succ (ih (P / 2) l' hpow' hu' hl')

private theorem lt_bound_of_testBit {P u : ℕ} (hB : P < Nat.shiftLeft 1 600) (hu : P.testBit u = true) :
    u < 600 := by
  by_contra hge
  have hle : 600 ≤ u := Nat.le_of_not_lt hge
  have hpow : Nat.shiftLeft 1 600 ≤ 2 ^ u := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_le_pow_right (by decide) hle
  have hPlt : P < 2 ^ u := Nat.lt_of_lt_of_le hB hpow
  have : P.testBit u = false := Nat.testBit_lt_two_pow hPlt
  rw [hu] at this; exact absurd this (by simp)

private theorem witness_U {a : ℕ → Bool} {F D : ℕ} (hF : AllFalse a F) (hD : ClauseSat a D) :
    ∃ u, (Nat.xor D (Nat.land D F)).testBit u = true ∧ litVal a u = true := by
  obtain ⟨u, huD, huv⟩ := hD
  have huF : F.testBit u = false := by
    cases hb : F.testBit u
    · rfl
    · rw [hF u hb] at huv; exact absurd huv (by simp)
  refine ⟨u, ?_, huv⟩
  change (D ^^^ (D &&& F)).testBit u = true
  rw [Nat.testBit_xor, Nat.testBit_and, huD, huF]; rfl

private theorem unitNegMask_sound {a : ℕ → Bool} {F D : ℕ}
    (hF : AllFalse a F) (hD : ClauseSat a D)
    (hpow : Nat.land (Nat.xor D (Nat.land D F)) (Nat.sub (Nat.xor D (Nat.land D F)) 1) = 0)
    (hB : Nat.xor D (Nat.land D F) < Nat.shiftLeft 1 600) :
    AllFalse a (Nat.lor F (unitNegMask (Nat.xor D (Nat.land D F)))) := by
  set P := Nat.xor D (Nat.land D F)
  obtain ⟨u, huP, huv⟩ := witness_U hF hD
  have huB : u < 600 := lt_bound_of_testBit hB huP
  have huniq : ∀ l, P.testBit l = true → l = u := fun l hl => pow2_unique u P l hpow huP hl
  intro l hl
  change (F ||| unitNegMask P).testBit l = true at hl
  rw [Nat.testBit_or, Bool.or_eq_true] at hl
  rcases hl with hlF | hlN
  · exact hF l hlF
  · unfold unitNegMask at hlN
    by_cases hzero : Nat.beq (Nat.land P evenMask) 0 = true
    · rw [if_pos hzero] at hlN
      have hland0 : Nat.land P evenMask = 0 := Nat.eq_of_beq_eq_true hzero
      have htb0 : (P &&& evenMask).testBit u = false := by rw [hland0]; simp
      rw [Nat.testBit_and, huP, Bool.true_and, evenMask_bit u huB] at htb0
      have hodd : u % 2 ≠ 0 := by simpa using htb0
      change (P >>> 1).testBit l = true at hlN
      rw [Nat.testBit_shiftRight] at hlN
      have hlu : l + 1 = u := huniq (l + 1) (by simpa [Nat.add_comm] using hlN)
      have hneg : neg u = l := by unfold neg; simp [hodd]; omega
      rw [← hneg, litVal_neg, huv]; rfl
    · rw [if_neg hzero] at hlN
      have hne0 : Nat.land P evenMask ≠ 0 := fun h => hzero (h ▸ Nat.beq_refl 0)
      have htb_u : (P &&& evenMask).testBit u = true := by
        by_contra hfalse
        have hfalse' : (P &&& evenMask).testBit u = false := Bool.eq_false_iff.mpr hfalse
        apply hne0
        apply Nat.eq_of_testBit_eq
        intro k
        change (P &&& evenMask).testBit k = (0 : ℕ).testBit k
        by_cases hPk : P.testBit k = true
        · have hku := huniq k hPk
          subst hku
          simpa using hfalse'
        · have hPkf : P.testBit k = false := Bool.eq_false_iff.mpr hPk
          rw [Nat.testBit_and, hPkf]; simp
      rw [Nat.testBit_and, huP, Bool.true_and, evenMask_bit u huB, decide_eq_true_eq] at htb_u
      change (P <<< 1).testBit l = true at hlN
      rw [Nat.testBit_shiftLeft] at hlN
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlN
      have hlu : l - 1 = u := huniq (l - 1) hlN.2
      have hneg : neg u = l := by unfold neg; simp [htb_u]; omega
      rw [← hneg, litVal_neg, huv]; rfl

abbrev Cont := List (List ℕ) → ℕ → Bool → ℕ → ℕ → Bool

def stop : Cont := fun _ _ _ _ _ => false

def stepHint (k : Cont) (db : List (List ℕ)) (id : ℕ) (C F : ℕ) (x : ℕ) : Bool :=
  let h := Nat.sub x 1
  if Nat.beq x 0 then false
  else if Nat.ble id h then false
  else
    let D := dbGet db h
    let P := Nat.xor D (Nat.land D F)
    if Nat.beq P 0 then
      if Nat.beq C 0 then true
      else if Nat.ble 2560 id then false
      else k (dbSet db id C) (Nat.add id 1) false 0 0
    else
      if Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 600) then
        k db id true C (Nat.lor F (unitNegMask P))
      else false

def tokenStep (k : Cont) (x : ℕ) : Cont := fun db id mode C F =>
  if mode then stepHint k db id C F x
  else if Nat.beq x 0 then k db id true C C
  else k db id false (setBit C (Nat.sub x 1)) F

def runWord (W M : ℕ) (k : Cont) : ℕ → ℕ → Cont
  | 0, _ => k
  | fuel + 1, w => fun db id mode C F =>
    if Nat.beq w 1 then k db id mode C F
    else tokenStep (runWord W M k fuel (Nat.shiftRight w W)) (Nat.land w M) db id mode C F

def runWords (W M fuelW : ℕ) (k : Cont) : List ℕ → Cont
  | [] => k
  | w :: ws => runWord W M (runWords W M fuelW k ws) fuelW w

private def Good (a : ℕ → Bool) (k : Cont) : Prop :=
  ∀ db id mode C F, dbOk db → (∀ i < id, ClauseSat a (dbGet db i)) →
    (mode = true → (∀ l, C.testBit l = true → litVal a l = false) → AllFalse a F) →
    k db id mode C F = true → False

private theorem stop_good (a : ℕ → Bool) : Good a stop := by
  intro _ _ _ _ _ _ _ _ h
  simp [stop] at h

private theorem tokenStep_good (a : ℕ → Bool) {k : Cont} (hk : Good a k) (x : ℕ) :
    Good a (tokenStep k x) := by
  intro db id mode C F hok hdb hinv h
  cases mode with
  | false =>
    unfold tokenStep at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hx : Nat.beq x 0 = true
    · rw [if_pos hx] at h
      exact hk db id true C C hok hdb (fun _ hC => hC) h
    · rw [if_neg hx] at h
      exact hk db id false (setBit C (Nat.sub x 1)) F hok hdb (by simp) h
  | true =>
    unfold tokenStep stepHint at h
    simp only [↓reduceIte] at h
    by_cases hx0 : Nat.beq x 0 = true
    · rw [if_pos hx0] at h; simp at h
    · rw [if_neg hx0] at h
      by_cases hid : Nat.ble id (Nat.sub x 1) = true
      · rw [if_pos hid] at h; simp at h
      · rw [if_neg hid] at h
        have hlt : Nat.sub x 1 < id := by
          by_contra hge
          exact hid (Nat.ble_eq.mpr (Nat.le_of_not_lt hge))
        have hD : ClauseSat a (dbGet db (Nat.sub x 1)) := hdb _ hlt
        set D := dbGet db (Nat.sub x 1)
        set P := Nat.xor D (Nat.land D F)
        by_cases hP0 : Nat.beq P 0 = true
        · rw [if_pos hP0] at h
          have hPe : P = 0 := Nat.eq_of_beq_eq_true hP0
          have hCsat : ClauseSat a C := by
            by_contra hnot
            have hCfalse : ∀ l, C.testBit l = true → litVal a l = false := by
              intro l hl
              cases hv : litVal a l with
              | false => rfl
              | true => exact absurd ⟨l, hl, hv⟩ hnot
            have hF := hinv rfl hCfalse
            obtain ⟨u, huP, _⟩ := witness_U hF hD
            change P.testBit u = true at huP
            rw [hPe] at huP; simp at huP
          by_cases hC0 : Nat.beq C 0 = true
          · have hCe : C = 0 := Nat.eq_of_beq_eq_true hC0
            obtain ⟨l, hl, _⟩ := hCsat
            rw [hCe] at hl; simp at hl
          · rw [if_neg hC0] at h
            by_cases hcap : Nat.ble 2560 id = true
            · rw [if_pos hcap] at h; simp at h
            · rw [if_neg hcap] at h
              have hidcap : id < 2560 := by
                by_contra hge
                exact hcap (Nat.ble_eq.mpr (Nat.le_of_not_lt hge))
              have hok' := dbSet_ok (v := C) hok hidcap
              have hdb' : ∀ i < Nat.add id 1, ClauseSat a (dbGet (dbSet db id C) i) := by
                intro i hi
                have hicap : i < 2560 := by omega
                rw [dbGet_dbSet hok hidcap hicap]
                by_cases hieq : i = id
                · rw [if_pos hieq]; exact hCsat
                · rw [if_neg hieq]; exact hdb i (by omega)
              exact hk (dbSet db id C) (Nat.add id 1) false 0 0 hok' hdb' (by simp) h
        · rw [if_neg hP0] at h
          by_cases hunit : (Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 600)) = true
          · rw [if_pos hunit] at h
            simp only [Bool.and_eq_true] at hunit
            have hpow : Nat.land P (Nat.sub P 1) = 0 := Nat.eq_of_beq_eq_true hunit.1
            have hB : P < Nat.shiftLeft 1 600 := by
              have := Nat.ble_eq.mp hunit.2; omega
            refine hk db id true C (Nat.lor F (unitNegMask P)) hok hdb (fun _ hC => ?_) h
            exact unitNegMask_sound (hinv rfl hC) hD hpow hB
          · rw [if_neg hunit] at h; simp at h

private theorem runWord_good (a : ℕ → Bool) (W M : ℕ) {k : Cont} (hk : Good a k) :
    ∀ fuel w, Good a (runWord W M k fuel w)
  | 0, _ => hk
  | fuel + 1, w => by
    intro db id mode C F hok hdb hinv h
    unfold runWord at h
    by_cases hw : Nat.beq w 1 = true
    · rw [if_pos hw] at h
      exact hk db id mode C F hok hdb hinv h
    · rw [if_neg hw] at h
      exact tokenStep_good a (runWord_good a W M hk fuel (Nat.shiftRight w W)) (Nat.land w M)
        db id mode C F hok hdb hinv h

private theorem runWords_good (a : ℕ → Bool) (W M fuelW : ℕ) {k : Cont} (hk : Good a k) :
    ∀ ws, Good a (runWords W M fuelW k ws)
  | [] => hk
  | w :: ws => runWord_good a W M (runWords_good a W M fuelW hk ws) fuelW w

def initDb (cs : List ℕ) : List (List ℕ) :=
  (List.range 40).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))

private theorem initDb_ok (cs : List ℕ) : dbOk (initDb cs) := by
  refine ⟨by simp [initDb], fun b hb => ?_⟩
  simp only [initDb, List.mem_map, List.mem_range] at hb
  rcases hb with ⟨_, _, rfl⟩
  simp

private theorem initDb_get (cs : List ℕ) {i : ℕ} (hi : i < 2560) :
    dbGet (initDb cs) i = cs.getD i 0 := by
  have hb : i / 64 < 40 := by omega
  have hm : i % 64 < 64 := by omega
  unfold dbGet initDb
  have h1 : ((List.range 40).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))).getD (i / 64) [] =
      (List.range 64).map (fun j => cs.getD ((i / 64) * 64 + j) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  simp [Nat.div_add_mod]

def proofWords : List ℕ := [
0x11c22b500011e0b32b40002540b02b40002000ad2b40001e80aa2b40001d60a72b40001d00a42b40001be0a12b400017c09e2b400015809b2b40001040982b40000fe0952b40000f80922b40000e008f2b40000da08c2b40000c20862b4000092,
0x100c1d710800015d1530ca04704821111102d00c1d01070001ab10b0c804703424022703b0311d81d500015d1371230cc02d2111d00480221d811110803b00c25410d0392590491651620001b11ab15310b0820471c82b50001961c52b5000148,
0x124d24700016b1441390892c924402204d2cb2ca1671610162c823a03323810c03626024b24603d03517216f01711300d11804726417403e22002f27322204204127727116c0002281b11a518718116f16b13912d12311510b04b03925610d03b,
0x104d1670162411630001cd1620f108100303923b10d03300c23710b0362cf2ce20f02d1d81d21091af1b200016b14310b0cc0b008104826211103d00c24b10a0001ab16b14004701616616104903b2582550001b116115408101717016e03d035,
0x11230f10cb00324204d0342d22290311d324002203b2cb2d30001cd16115314312d1230f10cb04700303623710a03300c23b1080390222541d600015e15314312d0cb04700106b06a0340292432040001cc1370f100300106b06a034029243204,
0x12c500022c2110410302260fe05900b2af1050fd05d0111f414002715d01515913e2c500022d2110e708e0792d52ce2d11af1b20001cd1431230f10cb0b008100324204d0342d22290311d30222401d703b25403910f2d40001cd16115314312d,
0x108f07103703624b24603d03517216f08101700311307a00d11804726417408511a04f29b2c10002341a51721431390111420fc02700b1f410405d2d810303717f13d0182d70fa00a14a0f32c600021108f0790700370302260fe05900b2af105,
0x12da1872c60002342232111a518718116f1431391150cb0b00372d617d0660001cd1430f10cb0b008e08103424222806d04d2d600120406902916001515c02714201113d0650001cd1430f10e50cb0b008c0810790632d901315e14c0002110f2,
0x108107104703703424024206d03b04d0012d12040690001cd15d0f40f108100104821111002d00c1d11080001ad1090ca04705d2d810400b1031f60271410fc2dc1490370132d917f1580182dd2db27415104227616b05c27104122202f22003e,
0x117503e21f02f22304127016b05c27727408518710c00023422321118c18116f1441391150f10cb07103700b1040fc05d0111f614202715c0151600292e01d60222df2d81491030130372d917f17915813d0652c60002111cd1ad0f10cb08f08c,
0x127108518711a04f29b2c10002342281b11a518718116f16d13912d1150cb0472cc17d17a0002281b11a518718116f16b13912d11508e04b24204d0342d224022903b0311d61d30222df20f0481ae01d2d117d1770660182e107d0032610812cd,
0x100b1040fc05d0111f614200022b0ea0610412db2e215104227605c2e424d10c2de1af1b21870002342232111a518718116f1391150cb0b00370221d42ca2cc2100481ae01d1760182e326003d08107e00307a00d11804726403e22002f222041,
0x116b1d21d500022621118718116f1391150cc0b008f0370110481ae01d07d0032610810001ab16c0ab01103406d23f0012e006902916001515c0272e62d81491032280130370312d917f17c15813d0652db2c60002111cd12508f08c081071037,
0x10182602e303d08107e00307a00d11824d0472da26403e22002f22204127105c2e91d22e511a04f29b1870851af1b22c10002342232111a518718116f1391150b00372cd2d02e820f02d17a1770182e717503e21f02f274151223042041276270,
0x108303424424004d03b1671610162eb0001cb1b116115313308300b1060fc05d0111f41400f902700a15c14b0f401501315e14c13f15a1010371812c60000f209006f03703925925404903b1651620001b11611530820482101ae02d01d179176,
0x12ef2ec17e0670001cb1b115309008306f04703705a0d50c10070050ce0b900021717602901b0452890d10560072670cf2c300019b17802902920506904d00124206b0001cb1340f10050312281d30340222411d82ed0001cb1b11531331250c9,
0x118617d17a1770002331cb1b115308e08304700f2c924402204d2cb1671610162ca2c817d17a0182f227315004227716c05c27004122302f21f03e26017503d2cd10c24d0002231b118718116f16b15314413911508b0372540392cb2562ee2ed,
0x116c0002332282231b118715308b04703700f05e29a08304f00311b07c2c100023304e00f01616b16705c04d2772740421502f20182f40002332231cb1b118715308b08304703700f2c924402204d2cb1671610162ca2c81ac01d07f00308305e,
0x10001cb1b115310909008306f03700d1171130470172651750001a517408704d00d11711304701726517503e21f02f22304127005c2f72f60812f316e23a03503324723810c0002332231b11a518718116f14413912d11508b0372730422f5277,
0x10810002332231b11a518718116f16c14311508b03700308307f05e01d1861770002330a908e00f00308307f05e01d1861770182fa20f1ac0481122f716c1502730422770002332282231b11ad18715308b03700f2ee1d12ef02d2ec17e17b067,
0x11ac11006717817b17e0002332231b11ac1a518718116f16b11509008b03703424122803b0311d61d30221d12ef02d2ec17e17b0670182fc20f1ac04811210900c25510e2fb27315004227705c27004122302f21f03e2f910a0362f626124c171,
0x124623710b17003603d2cf2621120002231b11b01ab18718116f16b14313912d12511503424122803b0311d61d30222ef1092ec00c27315025510e0422fb27705c27004122302f21f03e2f911400d07a0032f60821d11ad07e03d02d01d26020f,
0x124303104d1d42740221672410422d00162ce27616b1660492581b200022618716b15414312510b0c70b02270340312431d404d0222741672411d80420162ce27616b05c27104122202f22016603e04917425801703916f23b10d10703503300c,
0x11782fd2f81af1b20002332231a518718116f1391150b009008b03704d2431670340162411630001cd16213308100d11307b01700317208203d3011180472641740001a517216b14313900d03524616f03601724b17000016a143139087034227,
0x111704726503e30208305e18617a0183042fd2f81af1b22ea0002232111a518718116f1391150b008b03710f0392d325403b3032270311d71d42740220422d030027616b05c27104122202f22003e3021d007d02d01d2101ad0482ff2fe17e17b,
0x11ed05305124e20d03802c1de1db2bc0001e514d0d201911e18900e0231231df1251de05305f0382ad2a42a925205805513112e00f12c04027a26e0430bc0b629d12a02b20a2b62be2bb0001ed1de18f01a2dd2db2741510422d027616b05c2e3,
0x125303830929d12a02b20a2b62bb0001ed1de18f14d0d104327826e05504012f12c2be0001fd18f05800f13112f0580552ad2aa05f30811e0191e01890232511dc29d12a02b20a2b62bb0001ed1de14c0d10532a412305800e2ab12500023620d,
0x11340ef01013804213c1962712770002402282232111a51871150b008b2a130705a30b0c00bd0b70002171ed1de01c2a105a3070c030b0b700530627c05726b0bb0002172051ed1de17a01918911e0233081df05f2ad2a905805513112e00f30a,
0x11af1b200023316b1430cc0b00ad08104b03923b10d03300c23710b00015314212d0471ac04801d26207e03d2f63012f90002331ad1a517416b1431390ad0872d02dd17a2db0180002111cd16b1430b008f08b08107103730518e18b01a192041,
0x11b210b0001cd1421250cb0b008104707a00d0032f608207e03d01d2601ac0002331ac16b0ad04b07a00d0032f607e01d0821ac03d2cf24b03631100023316b15314312d0ad04b04707a00d0032f607e01d0821ac03d2cf24b0363112ce1d8109,
0x118731731617e17b17830f0002111cd16b15d1430b008b08107104b03710e31300c11204821002d1d01070223143121af00023316b14310d0c90b00ad08104b30322703b0311d71d40001cd15d1250ca0810311d42270223031072ce00c3111af,
0x115d14313a0b009008121002d0481d011202231526003d17201731611417e17b31830f0f400a16d24c31a0362450002111cd15d14313a0b008b0810390372ce3111d81091af1b20001420cc0b008104624823d0350332472380001a314413b12d,
0x131c17e01831d1f505d2b00591530140f80f531b31a0362450002111cd15d14313a0b008b08107703915e2dd2d700022d2111cd1430e70cb0b008e08126004803d21017202d0171d011402231731618717e17b17816d24c31a0362450001cd1af,
0x121002d1d002231618717e17b1780001cd1a517115d1431390cb0b009008908103e1732f90172f617108131f0002331ad1a517114313910d0c90b00ad08908103e1733100171143170002331ad1a517116b14313910d0c90b00ad089081112315,
0x11390e70b008b0890813201871780001ad1a517114313910d0c90b009008908101831d32100022d2111cd1a517115d1431390e70cb0b008b08908100a0f80f405d0131f514a00022d0e806d0390141530f505900a2b00fa00022e211077039320,
0x10001a517114313910d0c90b009008908132616f03531e16101616804d3220002111cd1c91a517114313b0e70b008b0830770393200851ae2e804820f02d2d017a17701832511100c10a03631631a1d51d210932400022d2111cd1a517115d143,
0x11a517114313b1391370f50e70b009008106d01314d14b02902715e15b0000f50e707a06d02715b14b01501315f14d02906800106c0342270311d432817e17b15a0670001a51711431391370f50e70b009008908106d0221d02d002d261210325,
0x103624516d0002331ad14313a0ad04326004803d21011217202d00c0171d010711402231731a24c10b03624516d32b17817b1871d403122703406c00106802915f01515a32a06717e0001a517114313b1370f50e70b009008106d16f329035000,
0x103e1732f90172f617108132f0002331ad1a517114312d0ad08904310e31300c11204831411432e32d0002331ad1a517116b14312d0ad08904303e1733100170002331ad1a517116b1431390ad08908701717211403d31426004811200c24c10b,
0x132d21002d1d01070221d803b16223f32c1d403122703406c00106802915f01518717e17b17815a0670182d732a24420532732332231918f18c01a1910411350f001027214f13730e27116c1af13c15719628c0002402282232111a51150b008b,
0x10002111a518917114313b0cb0b008e08b08308107705f0393051370ef18b18e1910002232111a51150b009808b05c2d732a3233220f001014f1370422742050002111ce18908e07705f04122319102f01a21f18f00018317211509b33016f035,
0x111010a1071af1b216b2760002262111ad1a51711430b008b08907705f04432332c14f20530031617e0183353222761d10222411610161632ce1b216b0002262111a517116b15414313b0cb0c70b008b07705f03932314c3272dd333167016322,
0x10480181ae1783301af16b2763370002332262111ad1a51711430b008b08907705f15104230f1370ef16b2760002262111cd16b1430b008f08b05c3182741510421370ef0100f03361611140160171631702ce03d31126211231a24c246048036,
0x12342111891430b008b08107705f33a3220002111cd1430cb0b008e08107703920f2e802d2d01d200014310b0cc0b00ab08101132314c31d2dd00022d2111cd1430cb0b008e08103932331d3220f001033814c2dd1d208102d2fc20f1ac33317a,
0x12740421af2762d016b00022d22621118716b14310b0b008b03910f0392d32543163000221d002d17e17b3382740421371af2762d026116b2100002262111ae1430b008b05c0421511370130100f30f033c14c2dd33b33317a177018187085000,
0x133f3220f001033e2d026121033933d27616b0002262111a51711430b008b08907705f10f0392d32ce30325423f3160221d002d17e17b01833a1af1b200022d2111cd14310b0cb0b008b08103910f0392d32543163000221d002d17e17b01833a,
0x106c0342270311d40221d007d02d01d17e17b17815a0672c700021118316b14313712d10b0f50cb0ab09007706d06705b04624823e0350332462370001a114213d12d3233220002110e807706d03901716d16e32932c01833324420534032314f,
0x10002311a516b14313909c0121480e404400927e0e92c70001a60670350121480e40440090e827e0e902f30221f03e17301717216e03d03524b24503634319018d01a28b19522119106004115513c1360140100f60f034232a01515f029068001,
0x123c1a107701f0f32ec00a0f50f101401015613b00023e0f209007705b0221d310903100c22810e0342ee2441691d104d02d2ef20417e17b06702901815e1580001c91b11090f508d07a04305e0832da30203e17301717203d19030116e03518d,
0x125e19902a2072ba00024724422201b1a119d06203c2b325c05b34b19902a25e2070612960dd2ba00024724521f1c40d70080dc0d803c02425a1e800021e1650d702b05c1ff16b0280161fa1640002231b20ed0830060ca0c304601428a155000,
0x10bf0002192051ed1de02501a30903830724f05129f05a0c10b81bc1ed0251b92b80001ed1de0b801e0070d60cf05a03f0bf0b900021917902501a29504b0541e30e002434b1e805b34d25e2bf00024724421f1f50d701b1a119d06203c2b325c,
0x11ac0482fc2610812da35310c1121860001a518517213911509908e04804122219102f01a22019000018517411509905e0832da30203e22002f22204119118e01a3460002311a518516b14313911509930730b0bd0b70001ed1e51de01c30c34f,
0x100024d23e1a612d03500d11a11604f0472832800441460121450302240590750721540020140790c206e0630061b60c601e1b40491150ca25801704603916d23c2391af03534324615628b1fa2001742642c12c72c500023e17215514213d0ec,
0x10d602f01314f14e0420292732042ef03424122803b0311d61d30221d102d2ec17e17b0671390f300a0f100015f1090cb09006003703323e1b004601e0c80c50060c401415205907506f0021b70792260630300ed1430710093450e915628b2c5,
0x104534c2842b900024721f1c419d0d703c25d0db0610082980df0002431c816702b03c25c0db05b0081e80d702435925d06134e1aa01c1a80df04c34c1f30262851ef0450d10cb2b900024721f19d0d70260542950e004b0081e30d82bf0001f5,
0x134e2a60641c001f1a91a301c35d35c0cd1bc00735135a1e704e28929128e05604a2670cf1cc03f02130c1ce0b90bf21221821b2c42c02c32b70002051de11001a25c35b05b0d71e80243590df04c34e1aa1a700024721f1c30d70a60261ef1f3,
0x135621f03e26328b1f720000023e1a61731551420ec02f21f0e803e35726335308400308203d24b2452362003541f719500023e18516b1431400ec00d05b2921e804a02428e1e600021f1d21b70d735b04c25c0de05b0081e80d70243590e2054,
0x10050253501b92b80001ed1de0b801901e1b50c606300607907000236400024f1a60b301f0090ee06334507707100024f1a60080302261430590120750722c500021106b00a0060ca0c604601e23c1af0001a112e0b301f23c3570460e824a02f,
0x134e2a60641c01a52911e704e28e2c42c00002471ba1790ba03f2670ce0560070cc2890d301c35c1a62911e704e28e2c32c00002471c41ba1790a70d335c00735d0cc01c1a90542a60641c01a501f1bb0d42c400024721f2181f70d70b73521ed,
0x126703f0562f12890d335c36a1bb1a301f3690bb0052911e704e28e2c32c00002471ba0b701b0192f028503f04c2f11a80cd01c35d2911e704e28e2c00002472171c31ba1790a301b35b04c25c0de05b0081e80d70243590e20541a901c35d368,
0x13453550e803e02f35422219200018518416f13911508e06704835b04c25c0de1a605b00801c1e80d70cc34e0240072941e30d004b3692951ab0e201f3671bb0d430d36b1e704e29128e04a1cc0213661ce21221821b2bf2c02b70001de110019,
0x107300b36234328b0601550c200023f14213d0b307401a18b18f36f03e2650470ea00921e0e602f2231930001a518611708e0480351ac0482fc26108130208305e2da10c1121860001a517213908e0481453630300021430712c500021106800b,
0x12391af00022521118b15512e0b308e07303b00b1642ce0162d116c16805c04d27527204215001320514e32a15e2d73420f200a0f60142b015406600022521621118b15408e07303b00207506e05936215434301428b15600023e21114213d0b3,
0x107200024f06a0350070592240750300021450732c500021506c0070c93430061af0c500014213d0b002304f28311a04400d27e11611504701726417403e21e02f0eb0e82c12c70001731170850360060c406e0140021530750593730c603901e,
0x12592561d60390221d210e2df02d00c20f1102e817a1772610001b316c15108e08304701101717411503e00d2631160470ea11a04f2832800440091460e301237837519001a22219216d18b2c12c700024f18413a06b0070630ec0790090020e4,
0x110700c25510e03937b0001b318b1511210e90c908307904700102714915c01301515016014e04202927220306904d00124406d0342280311d502223f1d603b1681620161640492592560001b318b1561210e90c908307900101616416204903b,
0x125925603937d0001c91b31511210c908304704d16824401603423f16122803b0311d81d502210700c25510e0001c91541210c908304702714915c01301515016014e04202927220306904d00116824406d01603423f16122803b0311d81d5022,
0x126f2211342610001b318216c15111708f04704101100a0f20f101301015013804227237e0f92e614b37c2df17c17915813d06501837a27716c2610002281b316c15108f05b0470410110312281d503402224423f1d604d03b168162016164049,
0x10e907906f03925610e03b00c1d61070221d503122803406d00106902916001515c02716214901601324220316715137e37c0001b31511210e90c908307906f0470012df37d17c17916701803901637a2591660491fa0281fe16b05c37f1f902f,
0x100106d06903402924220304d3843833821691633812df2e617c17915813d06500022b1b31ad18715108c06f04704101315114c0420292732040001cc1870f506f0221d61d503b0312402280001611361210c902715c14901501316014e0000f6,
0x104238427300023f1cc1870f507305d38406a04d00124206b0342293830311d30221d202d2df20f1691632e837a17d17a1770660183850f90f300a0f71370ef01401015613b06019401a19313626100023f1b318616c15109908f073047041011,
0x100338115d2df01517c17915806501837a2610001b316c15108f08307b06f04701137e2df17c17901837a16904d2610001cb1c91b316c15108f04701105c37f2751370002251b318816c15108f0470410110141560f706000a13a0ef0101390f3,
0x105d03c38a16314d38c15f06902924220338938700023f1b318716c1510f508f07305d0470112290340313831d30221d202d2df20f2e817d17a17701838b26100016c16113308f04701100303406d3832df00117c1790650001ad16113308c047,
0x11872f62610812cd10c03623923603328c23e0462492460c20c81b01b307c11500013c1391170b209904e0410200421501390130100f20ef00018707105d0383850f90f30001b31ad18715108c04704103a06015613a0140100f70f100023f073,
0x101324104d2741512eb16804201627516a05c1fe0281fc16604925703923b10e03300c23610a1870362f624c0811b01b300022922718916c1430eb0b206d04e04704138c06b16300137a06601838f00a39038e14e06a38d388270135041386380,
0x106a06c02903414d14a24220301324104d2741512eb16804201627516a05c1fe0281fc16610e04900c25710d0002292271b31891520eb08f06d04704100b1050fb05d0111f614202715b01515913e01806500116006a06c02903414d14a242203,
0x100117c17906501839416006a0002291cd10b0f60e70c708f07f04103323b23603903610e10b00015114312f04600b1050fb05d0111f614202715b01515913e0002290e708e07d04100b1050fb05d0111f614202715b01515913e018065001160,
0x102203b2c923f03406d00117d06601839716301624316804d2030680293960002291cd10b0f30e70c708f07f04103423f22903b0311d71d40221d202d17c17900016113510b0c708c01616816304d03b24223f0342290311d71d40221d202d06c,
0x120416804d27204215114e01314a39a0002291cd18910b0c708f07f06d04105c27516b0420162741690002271ce18907f04227215104d01320414d3980002291cd18910b0e70c708f07f06d0410281fe1fc05c04916a1640002271b30eb0801d7,
0x115c14a0271f614005d0111050fc00b10103718115a13f2c60002291cd18909006d04139c21004811010700c3953931b039b3991b30002292271af1891430eb0b208f06d0470410221d72c903b23f03406d00117d066018397068163029016243,
0x12291721430b209b05f04e04103803925725504903b1661630001b315d1550841d102239c39e0002291cd1890cb0c707f06d04126203d39d39239e39b3991b30002292271891691430eb0b206d04e04704104d20427202904215e15114e015013,
0x116006a0340292422030002291ca1370f30e708f04101806539400116006a02914d14a01315106c04203427224220324104d03b1681620163a11d63a010f10939f39e39b3991f72713320411381350100f20ef1b317001717411519101a18f000,
0x10480411d13980220002291cd0f30e70cb0c708f07f04101314c1500293a42050001ce1810f307f07105f15801801539415d02714901315f14d0002290f40e708f07104113501004113727104239b2740001ce18918107f05f01806539400106c,
0x104704102920514c04d0132731500421370101350412772713a916719101a18f0001b31720f309b08007105f3321f727039905c16a0002271b317209b0803a324104d03b1681620163a11d63a73a63a510910f0002291b31810e708f07f07105f,
0x103402026203d04824c11003600c23639503325723b0493a116601616203b1d82103a73981b33ab1b00002291cd1691430f30e70c70b208f07f04704103d26224c04803611010a00c2103953982541d60002291cd16915e14312f0f30e708f07f,
0x118103710100b1f510505d0fa0f400a3a22ae0591530f601415713c06028b19419104601a24a24718d03539117016d01718f17411503e00d2631160470ea0e70c20c810022603014328011a04f2830441461b01b32c62c12c72c50001730b2068,
0x100024f1180ef0310472630ea03e0092200e80e32800441462c700017111a06801717111503d00d08007a00016d08504b00e2ca3980002291cd1ab10b0f30e708f07f0470413a324104d2eb16801616604925739510e00c1073ac3a83a63aa3a5,
0x113f13d0b20742380330363b337100023f13f13d12f0b307403710317f2d801805d2d73b232a2c600022d2110f50e708f06d28b0603621550c200023f12e0b307401314b2d902732a0f81f400022a2110f50e708f06d0632000ee0280091f80e7,
0x12b60000950933b43b832a3423222050002111ce1b315107706d0470391d437e03122703406c00120306802915f01517e15a0671692052440001ce1b315109007904713838e04200a14f0f200023f18b07306e0390c70063b50c20c61b000023f,
0x10001d31d104b2bf0001c11bf0442c70001971930402be00017f17d03a2bd00015b1590372c60001491450302c500011f11b02c2bc00010710502b2bb0001010ff02a2ba0000fb0f90262b90000e30e10252b80000dd0db0212b70000c50c3019,
0x124f21217317111708501717411503e00d2631160001a617308504b3780ee0120630e32003b10281ff05c26f0412221f80741453c122400024f2252121851180642c40002572550562c30002032010522c20001eb1e904f2c10001d91d704e2c0,
0x10b209c0850830780491fc34a3b11f83750090ec26f06304107937900237707506e0590061540c41901930c61b31b600021113a0b209c0850830780330f63b90140002111ce1b315107707306d0470123b037802f37521e03e0741453c1224000,
0x112f08807707306d23e31931303323937d3cf11416e1711691781872031d403122703406c00106802915f01515a32a06724417e3b43223420f60142050002111ce1b312f08807707306d0473770123ad06e0e40063d01540c41900c600021113a,
0x12d81033c23822d917f15813d0180002110f608f08d0372290312d217d0660001cc1210f108e02d2101d00480221121093d21d403122703406c00106802915f31401518717e17b17815a06732a3b43421141712052443220f60140002111ce1b3,
0x124f1a717311708506b00706b38c00116306a37a06638d0181873852f62610812cd11507c00d11a1163c80472832801003c53c11461431fb0ea0120280093781f90e80f00f30f91fa25710c00024f23f1b218714413911a07306b03a0310072e6,
0x111d02300e1df1251241dd05f0530382ac2a32aa25305805513112e00f12d3c427926d00020f1ed19014b0573be20819806101b29725d19d04c03c0df0dc0001c31650a103035e36c0002051de11011a3cd3c80472832803c5146012378375000,
0x100c25823a10e2f507b29b3c811a0002231cb1b11871410b108b08304c04703701b19d19803c3be25f2080002461650a13cb1bf2a701f0541bd1a91a305a01c0d50cc0070d10452861a804c0e10de0083d90002171c319b1650a102b0293ba18a,
0x101e0631b007803300223e0c506e23604634903628a24924606003519618d3322001f707615400023d2161831721431390ec10039e3c12ae2240002121cd18909006d07d30201d2611ad0001ae1a51721431390ad0331af23801e0361b410a049,
0x11150ef0350161643a10492580392390331b41b100015d15512f0b40811d63a13e110f00c39534a2570491b31b00002231b51ad14310d0ed0b204303d26224c04803611010a0001ad16914304402d20f1d10480221121090001ad10d0c70481b7,
0x101028a1340460412491961930353e616f33032d11010c3e72f607e01d1781ac0481121870001ad1a318317112d09005f0483c828311a3c500d27e1160001a604d01a18e18c03e03517516f00017113909b08a02f3b03b13450e900024f1a6171,
0x133018d16f0352493491940c51af32d10c1073e72f607e01d1ac04811221002d1d017b17818700023c0c80b009007704806013b28a01004613424904103519619318d3323e832d18711004811210c1780001ad1a318312d11509005f04813b060,
0x115a0c51af1b21b52270311d431707b08117b18717817e0001430f00b009008107706d0390103172cd08107b2f61153e70470eb0090ed0632020281fe16b05c2710412211f70e633226417817b1871b50002231831721390c90b009b09018f01a,
0x109008107706d05b03901000802914d2050133400f432200a1520f500014310b0f10cb0b008b08107707406d0390060700c30020140740f534200a32a0f401501315f14d02906800106c03424420531625403910f3130782580630492021fc067,
0x10023ee0783b102f1f70283ec2270311d41d13123171fe16b06717817b17e18717f3c21810c507b0810002261831431190b009007706d05b03903101034424420534032207407117f3c21811af07e3121d131707b08117b1871780001831430b0,
0x116c0002402332282232111cd16b1431150b009008103422706c0310011d406831702907b15f2f60153e717e17b17815a06732c3b432a24420500023322d2111ce17116b14313b0e70b008106d03406c2440013400683223ed1520140c3006070,
0x117a0183f201314e3b43f13f032234215714f2750f033222118c01a19104127113501013713c19600024023322821118816b1430b00812d805d1030f83c22d917f15800022d21108f08c0703e72f633107b17f3173c231618117e17b178161016,
0x10c51af15719628c14f2722750f013501013713c0002402332251881430b017301703e3e62f92453e70362f624c17108100023317116c14309b02f3b03cc0120780720020700061450c33c101422415207400022521218517111507701f2d033c,
0x114b1100630790ed36e0093450e900024d2111a603537d3133e821002d1d00221d81d403b03123f22703407b06c2f60013e706833102917f15f3c201518117e17b17815a0673b432a24420504d1681623f33f53223423f433222104127116c05c,
0x10622b225b23519b3c322c2893ca26700022021717812c3ba18a11d02300e1df1dd12105f0383c92aa2532ac22e05505803212e2a223012200f3da1293bf29e20b27912d3c426d0001e019014b12b1293da3bf29e20b0503d8218215000205190,
0x11a70de1bc04c05a2840d60cd0452f01ef3bd1f306135b25d0da20703c3be19f1992893ca2670002171781650a23cb1c02a601f0541a91a30e201c0081a70de1bc04c05a2840d60cd0452f01ef3bd1f306135b25d0da20703c3be19f19901b1a0,
0x106019518c0c90060c500023f1430b009a02301f1a31bc36a34f35c35a1e73c736928e04a21429002e05b21c25c06203c1a019d01b3fb23519b3c322c2893ca2673fa03f0b90bf00017916512c10f01b01a3cb1c02a601f0541a91a30e201c008,
0x101015013813a15500023f23c22d21118a08e0393b732a27420500023f1ce0e707a07303903524518d0363f524c00023317116c14313b1003943c12ae2240002120e708e07d1d03e102d00c1d11080001ad10d0ca04303624537603524a04628a,
0x102000928c0600463490c900600023d19f07702301f2d732315e14c00022d2110f208e0392390392d52ce2d106617d0001cd1b11551430f10cb08e0810e53630090020ec0770e706302f2021f900024f2111150f000b32a2d714e3230133b7139,
0x110c1d238c02d18720f2f62e808107c0001cd16c16114113313112310b0f10ab04e0030020770700630061b60c60002510b201f00904d3d42422270001cd1340f108e03e2642f90473e70001a916f08704d0591530760140020c206e000211077,
0x116f0eb0b30b201f0091b240433b01e23b2381b140c4092d140517d17a17706607c00022d2111cd1411390b108e08104e03920f02d2cf1d21092d523a0332360362cd40b1150001cd16114113913313112310b0f10ab04e00323a0332d5236036,
0x113104814a3a80133df1513a40421380100f20ef00a40f2ae1003c12240002121b318718107f05f0480393c21811013a800b1f510505d0fa0f40002291b318107f05f04804103c02f2200e603e0091f82640ea0280472020ee36540a1b60001a9,
0x104700934536e0e50730002111a906c0313c21811013a500b1f510505d3a60fa0f400a1000f63c10142ae2241520002121ce18107f07705f03720f02d2cf17a38c01800016114013310d08f08b04701100303323a23603903610f10c000151141,
0x107c4081710810001a916f16c1611330470030090ea0ee0470633652010281fc1b40491b51b20e61f70001b31a91160b001f0092010280631fc0ee0490091b20e401e07701240e00236e0c70700e61f721e0002111b31a911606b02401f0090ea,
0x10780720020700061b50c501e1fb1b30741453c12240002272121b40b309b0212e63820f90f313d1580000f608c04103a06015713b0143900f500023b1870750710383141871780001ac16b09004b11b3c840811a1140001a916f04c18738c2f6,
0x10161fc3a104941c23b1b125725403339523603624d10b03d00c2601100741453c12240002272121ac16b12f09b08104702102f3b13b00e30120780720001711150ef06b00a3322703e505c0471fd1f70ea2800280093c52020ee1460e3063012,
0x133b2dd17a1770181870850002341cd1430f10b008b08133b2dd17a17701808241903d2cf24b03641f0001cd16b1430f10b008b08104b04717e0183152dd31a0001cd1431420f10b008b08104701e1b60c506300607907000241d2001f73993a9,
0x106028c19504601a24818b00023b1a113a09b31631717e17b1780182dd1094203f542114c01341b0f338700a1370ef01041813b26506003e19418e01a3fd0f71570141520c30060c51003c12240002121cd1cc17115d1430b009b08107105f023,
0x109b08704d0632020ed0280091f70e633203e0eb2f94083e72f608118e42401a18c16e03542319304113a1342471fe27000024d2332261a114405c0632020ed0280091f70e637533221f3e61752cd17003d24d1fe27000024d22616b14413909b,
0x118c31942328c19606034942713b0f00104251870c51b513927423d0332381af27600022618c1440b009005d2af10605939e3df0f80f200a1540f70001cd1890900780390632020ed0280091f70e63320eb03e4081fe2702f93e700024d22616f,
0x104d02938741b1001573c10142241520f00f60002121cd1ad1870f108c08104703a40c2d140917d17a1770660001cd1411391310f108e08104e01840d17f2243c23c11061031000001cd1411390b108f08104e0420392f642608118e16e42401a,
0x105c02920414e04d01327214f0001cd1880f106f1d60222e01d50292e73d542b2df17906501842a26142442323d23703323810c16b2740ef13714c0130f31511930411340100f01392701af1b500023b22618c1440b008f04e03a38b2d1242069,
0x105d3942af0180594271540002292111cd1890e708b07d07803905d1062af3940590184271540650140011600f80f506d02900a2d214d14a0f304d42d2720421390f101015613b00023e2111cd1890f105b00319342304113a1340001a118313a,
0x104a04336927d01f0571bc26a34f03f0b60b90bc0cb1a30002472051b71790a401a0382531dd0550232a81df0002361fb14b0d11320583da2a405300020b1ef1ed19014b07906300220006e1b602836201e1fc1b41af0001b61a112e0ed009106,
0x101f25c1bd03c05a0da0d70d53db0071a91a61a30cb2b119e01b1a00d02883ca26800024821717a0a40a100f13212e0580552ad2aa05f43318a3ba12611d00e1213c922e03223012243229c0503f923506221c21921612d02e3c42143f827926d,
0x10452860d104c0071a70cc01c1ab4361e905b25c03c0da3db4374352883ca2680d02b13dc19e01b1a000024821717a0a13bd1f21f00610452962840002451c419b3c62941e40540240e00d70001f70d502c2943c60541e42a70243cb1e91bf05b,
0x121f38639118c03517316d3af00d11a3c829b07a2fc00308107f03d01d2601ac24d2ca39d10f2113a102d1d61d039c10605d17a1770f80f201800a4272702761b316916c01616b2af0f70141530c200023f22621415113d0eb0b208b07f039020,
0x11490f243b00008e06e06b03902015d4304073630272241403c10111000fd39c14a01313e17a01843b0001cd1890c708f08b07f07106d06b0390200f740736300a2ae0f800022a06b03902023d04639524a24700019f15113e04635422103e041,
0x100020c1ef1df10f2243b43233c110610039c14e17a43c01843b0001cd1890c708f08b07f06d06b0390202243b43233c114e10610043c39c43d43b3a41380f017a0180001810c708f08b07f06b05f05e0204073633ff15d0271f505d0fa0f700a,
0x144021902e21d0622332300324423f93f80430bc0b600024920519112b01a43305f18a4413ba12611d00e1224324401213c923122e2790001df19014b12a10f00f13212e0580552ad2aa27912d3c426d00023a20b19002e21a2160530502a229c,
0x11f60b70a73cb2a61c005401f1a91a301c1a70e204c00835b2073be1990cd0db03c44419f0001c30b70a202b02a3cb1c02a601f0541a91a30e201c0081a70de04c2840451ef3bd1f306135b25d0da19f2073be1990cd0d30001640b70a202a432,
0x10b80a20190582a329c05305021a21700020f1ed1dd1143bb1cf1cb05004a2152120001dd1bb1103bb1cf1cb05004a21521202e21c21a06236605323323003222f3c91231201a222b3c319c0001bb0b80a205201901f1c01a33cb01c2a61aa000,
0x144b36600020f1ed10f0b80a20190552a912e05f00f2ad1330002352101fd05703223323206205321c2191a222b3c319c0001ed1120a203223323206205321c21902e4494482ad05f36612512200e11e3ba1e01891a222b3c319c4470001bb0d0,
0x12b205b1e80241e63c729228f21444f22b3c31a219c3071ed3bc1b900014d0d70b80a201944844d36644e44c30a0bd0052530b80381df1dc02344a4473071ed3bc1b90001bb14d0b80a201905f2ac12705800e2a212200023520f1ee05102e449,
0x10d50a102d25b3d905b0081e84360241e63c729228f0001f71c31bc0d70a102d30a0bd44c0052530b80381dc0231e005f2ad00023521014d0d10190bd30a00544c2530b844e0381df1dc0231893ba11e00e1203c912222f44b03202e23321b062,
0x11220001f71ee1c314d0d70d10a102d01902e21d21306204a2b129005b4541e94534520002491f71c310f0d70a102d0080da3d903c19e01b1a00622b325c0002492221c30a102d0622b31a005b01b25b19e3d90081e84360240002491f71c30d7,
0x10a60a13ba18911e02300e1df12512345105344921a02e21c45544836645645245030724f05129f1ed34f05a3bc1e41bc1b93c64462940e10541a91a60cb0cd0d00d60001f70a402a45144e1df0231893ba11e00e1203c922f032234455230218,
0x11213c923122e03222c3c319b01b23321b1a00002482391f90a10513bf12920b00f44013100020c1ef10f05903824e0b80510052a00c005a45900021b1e514d0b70193bc1ec1ba05101f29f1bb0002181e50b71a035d01b2b21a100024a1c30d7,
0x11f905101900f1311300580552ac2a929e1293bf20b0002381f91e045b1300580552ac2a905f12500e2a412405321902e21d45d23500024c2391f910f0513c922e12103200e2301220001ee12b0512a405305812245b1300552ac2a905f12500e,
0x105800e2ab12505f45f29e0502182151ce02e3bb2141cc04a29028e05b3c71ea1e74612b221c06245c00024b2391f919d0a60a105135c4582b200024a24719d0d70a60a10532a312405800e2ab12505f45f29e05036c21545e45d23500024c239,
0x13680620cd0d00611f33bd1ef0452840d329600024b2471df1c402a20e45a3c01dd1da00021b0d00b70194624600002391f919d0a60a10510193bd1f31ef0610452072962843be4451990d31a40e00541aa01c4570cd0001f70a202a0532a3124,
0x114b0a60a105505101b01905036c2150001df1100190502151ce02e3bb2141cc04a29005b1ea4612b221c00024a2471df1b919d0a60a13c322c19b03244201b23321b1a00002481df19014b0a10502151ce02e3bb2141cc04a29005b2b221c34d,
0x10d34634651a401c4570cd0d60002391f702a01925003845a0b746a27812e46412605f1df1dc0d30d61a401c4570cd4630002391f70ce02a01944043221902e46945d23521d06246836b46720b3bf12900f12d3c426d0430be0051a400019d18d,
0x12471f71ba02a46945b3f912d22f3c43c944126d12312004346a27812e0be0550052520b746d1dc0232aa1e146c4650d30d61a401c4570cd4630001f702a01925003845a00021b14d14b0b70190b746a03827825112e46411d3ba1de18a02346b,
0x124f1740eb06c3022610833e205e00c2da30143a24703518b01a18f1740002311a519f17215113b09b0472214030410282701fe05c16c01616804d27527204213913600024f2111cd1890eb07f06000b36836a0cd4570bf0ba03f0b946e0d0000,
0x12111cd1891700eb07f05d00b02f2231f804102819240301a21e18e03e47247124904628c19606013a1340104702571fa0732243c114527e3c514800024f23d2311cd1b219f18907f06c05d0470281f840302f0e64142652200732243c1145000,
0x13c114527e3c514815601415437706e0c20002311cd1890c707f06c05d04702004227727205c04d16b1680161660491b301e1b70632001fd00024f1cd1b11890ec0af07f19201a04119622306002f13a1341f801002847018e40321e00024f23d,
0x106036f18f13a03e0104724700732243c114527e3c514800024f23d1cd18916f0eb08e07f06c05d0480163a12eb1b31d801e02223b1b110e10803300c25423910d47124923d04628c19606013a03e0104744724704754730c50c8078002073224,
0x118f21f00023d2271a519f1831720c708e08203504d27216804201627716c0002281cd18907f4774744761862243c11451560141543770c247807800207306e0c50001cd1890c708e07f06c05d0204751fa00024f1cd1890ec0af07f01a19618b,
0x11820eb00b01e1b31b104903325723947124923d04628c06019401a3701930c50c81860e527e3c514815601415437706e0c218f21f0001b518617208e06c0200221d810803b00c25410d47124904628c06019401a37019304126f05c16b162186,
0x147e22304147d1354794724782240783c100214507343f06e0c501847a0001cd1890c708f08b07f06d03902016601647c47b0c80e527e3c514815601415437706e0c20002271861831720c708e07f06c0201fe02805c40326f22100024f227211,
0x10332390391b010e1ac01e18b00c2ca1b401a37047c18f0e703e00921e0e64802231930c517a1861070e52243c114527e3c514847207800207306e0001861550eb0c808e06c0201f802802f40300024f2111191150eb00b1f802802f40321e03e,
0x117400c2ca13a03e47701047419213504148125603b24003440947d47247015640547801427e2240782b01543c53c100237714814507306e0c20c50c817a47a1071d62290311d317d0001cd1890c808e07f06c0390203020810832fc05e2da238,
0x108f08906d04704102003d24d17103601724516d00016914113a08904227513905c01027013500022718918405b1460123c53782800eb00024f1aa06b00700d07b1132fc0172da16f31903524918b23904601a11803928c19604710e1ac060264,
0x124918c0c20c800022718918517413c03902013941004226f27205c04d16b1680163a147a10f0002121cd1b318915d07f0480390331b123d01e23904639d43a24a24703548510b26000c2ca0c50c810721102d1d000022922718913b10b0eb0c8,
0x102a01b4683f94430b60430bc0002472051b919d19112b0a60a101a00a0ef38e48413500023f2271891840730390281fe1f905c02f26f2210002271821170eb13738748413500023f2271cc1891840f507300a0ef38e48413504128c221046354,
0x10b60002481901790a101b01a3fc19e3f901b4671a048d3f804327d05726a03f0bc0b90b646e4630d00002051f702a01b0d90084610db0623fc23548c46f0d34630e00541aa01c4570cd3f804327d05726a03f0b90d00bc0b646e0002472051f7,
0x11dc00024814c0cf0a13ba18a11d43345c05f2aa05545f2780432523f946d22c3c319b01b1a000024821b1e019114b0b70a101903c44419f0001650b70a202a0241ea0d705b00825b0db0e21e33c629500021d1f81663fc3f919e46701b1a021b,
0x10bf3f80430bc4950d00b60002051650a102a01b01a03f26a0b905700527d0be00020519217901b43318a05f3ba12611d45c2aa05527804346725249246d4934654431a122c3c319b01b1a000024821b2051910b70a111d45c3ba1e118a023251,
0x101921c02e06221423504a48c36a01c4340dd2900084900db4963f80430bf0bc0b60cd0d30e24944950d01bf3cb2a748e0d60002050a102a01b01a36a43404a29005b25c46603c21d21419d02e01b2b221c1a13f94433fc4941bf3cb2a748e0d6,
0x106221c02e4992aa0550002471fb1f914b11301900e12411d0533ba2a318a0584332ab12505f45f29e4692182aa0550001fb1f914b1100192aa05f05545f2ab2780582a304329e0533f846921802e21c0622352320002472051fb19114b12c113,
0x112505f45f29e46921802e21c06246011d3ba1e118a0232511dc49b21446500024721b2051bc1910b701943223029c03221905044202e3f93f804327849a49825246d2141ce3bb1cc00024721b2051bc19114b0b701943318a05f3ba12611d45e,
0x104327849a25246d49e21902e23521d06249d49029021204a49c36b4654974940d61bf3cb2a748e4950d00002050a102a01b11d45e3ba1e118a0232511dc00024c14c10f0cf03c25c19d05b01b2b21a100024a21d1650a10532a312405800e2ab,
0x12471f810f0ba02a0532a312405800e2ab12505f45f29e4692180002391f91100510190433f80bc0b602e49c21404a28e3c721c1e70620242b12901e84904911a249f4951bf1e33cb3c62a729548e0d00d600020502a01b2304320324404423f9,
0x10cf02601900e12511e05f3ba1e01890002390d00514914904932b14a24a146011d3ba1e118a0232511dc01f46d4651bf3cb2a746e1bb0b905a03f0c00ba0b74a00d60d000020502a49d49149029004a21402e21c3690620d01bf3cb2a700024b,
0x100021d2171790b70a202901b0552a925305f0381df1dc0233070b70052a10c100023921c1f90cf0190080e20de05404c1a91a601c4460001c70b70a70a502b0552a925305f0381df1dc0233072a105a0c00b70050bb03f0d40ce0002391f9177,
0x110f0510290190bb4a80050c005a4a919f2073be19900021d21b0b70a20290194a635b0da03c4900541a901c4461a50cc01f0071bb0d400024321d2181670b70290540e044635b1a804c2960611f33bd4902851ef3fb2f003f2f119f2073be199,
0x10cf0290193c728e1e704a0242901e800021e1bb0d549049d00024a21d1f80a10552a925305f0381df1dc02330724f0510002391f91e51e10cf44e44b45102e1df21402344f30724f05129f1ed05a3bc1bc1b94aa45c2b14a74a40002482391f9,
0x112000024a10f05235a2891ea3ca05b2672904a504a00736b1bc0d50c005a4af21402e2b221c0624ab4a74a44600002391f910f0510290194ad4aa4ae3590e20541a901c4461a501f1b93bc1ed4ac0cc00729f1bb0d44a700024a2392181f91bb,
0x13cb05a1bf1bc4b24383dc19e01b1a000024924821d2170d00a102901905b4541e90de43604c3db1ab1a843701c0d20cc0070ce03f1a30ba01f0051bd0c14653dc00024921d2171791650d00b70a102901905323021a03202e23421c12322f3c9,
0x13d92a74373cb0d21bf1a40074590d44b33dc19e01b19c3c322b0321a023006205321d21a20e3c01da00024921d1ef12b1140d002901901c1a91a805404c0e10de0001f71c30a502e05b25c1e903c4360da3db4370d20070ce03f0ba0052a70c1,
0x100024921d0b80a10290194374b63dc25b00022019b0b80a103222b2303c344b19c00012b1120a20050ba0c103f05a2680d40ce3ca0072880d200021919c0290190084b43d91a425b4361e92a73cb1bf0002201c30b80a11e905b4364540084b4,
0x10a10290190452860d104c0071a70cc01c1ab4363db4373dc25b1e94b705b1a30c02b301f0050621bd0c14b34654594ba4b802e4b520e3c01da00024921d1ef12b10f0d00290194544b44373dc19e01b1a00622b305b4b94b72a73cb1bf1bc1a4,
0x100801f0050db1bd0c14bc4654bd0002450d50d00a102f0290190084b44362a74373cb4b71bf1bc1a40002450d50b802f0290190452860d104c0071a70cc01c1ab4363db4374b71a30c001f0051bd0c146545920e3c01da0002451650d50d00b7,
0x10194bf0d90241e63c728f04a21302e21d1a20622b12901e84bb0002491ef12b10f0d00290191bd01f4651a31bf01c3cb1a72a71ab04c4360dd0080db3dc2984be0000d50d00a102f0290190452860d104c0071a70cc01c1ab4b74360dd1a30c0,
0x122f00020f18f14d12c10f0d105330b44945d02e4b121c4c04c21e12ad2522790552aa4c10001f912b10f0d002901944930b02e45d21912300020f1f018f14d12b10f0d14c04b10231df22f18a05f3c93ba12612312011d4b00002391f910f029,
0x146d4374bd4c54b70c00050b803800014d14b0d50a102f0290190452860d104c0071a70cc0001c319b0a60291bd01f46d1a31bf01c3cb1a72a71ab04c4360dd0080db3dc29800024614d14b0d50a102f01902e21944905330b12200e1203c9232,
0x10050b803800014d14b12b11202901904a29028f05b3c71e91e64c80002492211b914d14b0a10290194373db3dc45925b4ba05b1e84360240e20d94c72504b70c00050b803800024922114d14b0d50a10290190084b44361ab01c4c61a301f1bd,
0x13dc19e01b19c2b11a03c306222b4b103245d23005321d21a02e4ca4b70c00050b80381dc0234c34c24c42792520552ad2aa1e11274c10001f910f0290193db0da43703c3dc19e45901b4ba1a029006204a2b329225c4c94b821c2132504b70c0,
0x102901b3bc1ed1b905136729f00024721f2181f71e30d705b4541e90d84c73d94373dc19e01b19c2b11a03c306222b4b103245d2300534b74c20c00bd4510051de0b80382512a84cb21a21d00014d12b11410f02901905b4541e90d84c73d9437,
0x14420430c10be0bb00524f0b74cc21d2172142512784cb00012b11410f0290194cd05a2951e41bc3c636b1e304a4ae2900c100500024721f21e1e31bb01b0192893ca35a26700703f0d52f105a4cd1ea4ad05b2b200024a24721d21b1e31790a1,
0x14aa1ea4ce05b4cf2142b24980622514cb2354d14a324f2520bb0be0c10050b700024720514e10f0192304320324404423f90430be0050b74ca21902e4d02512784cb00012b10f0290192a74cd3cb05a1bf1bc4aa1ea4ce05b4cf2b2062233032,
0x144905330b44e0bd4510051de0b80384d31203c923222f4d12a82514cb4a300020510f01905129f1ed05a3bc1bc1b94aa4672b14d220b3bf12900f12d3c426d0430c10be00524f0b712e2512784cb4a300020514e10f0192a74cd3cb05a1bf1bc,
0x119b0301a24c90622b235f0d94d64d51e60002472211d21b91b719b14d14b02901905b25a2b203c0620db1a219f0084c700024722114d14b0d502f02b0290191bd46d01f1bf1a33cb01c2a71ab4c64360dd00019b14d14b0d502c02901902e219,
0x10db03c1ba25a3bc05b1ec2b205106220e1a219f3c04bf1da0234d94d825124e1dc4d721221b2921cb3bb1cf4691e63c728f44836c00019b14d11002901911d4a13ba1e118a0001f91100d20194373d93dc1a20622b225b35f0d90002471d21b7,
0x11bf1a400024722119b0d50b802f1ed0513bc29f1b92f149c03f0c10be0bb00524f0b74da2f04db44836c21b4d44a300020501949c0c14950052681bc0c03ca4b72884a321b44836c4d400020519c01901f1bf1a33cb01c2a71ab4c64360dd008,
0x13f83d821b2124a30b60b90bc4dc0002051102b205b06225a1a203c3dc25f4374b40db0084361ab01c00024722119b0d50a50a302f05a1bd0d501f0071a30cb4a30bf4dc0002050b70a42b205b06225a1a203c3dc25f4374b40db0084362a73cb,
0x114b05144944e44c0002351fd1dd1140570512b206205b1a225a3dc03c0db25f0084370dd4c64df00024722119b0d50a302f0292b206205b1a225a3dc03c0db25f0084370dd4c64df4de4dd4d82883ca26803f26a1e60573c727d29228f043448,
0x121302e21d4e02b300024c20519b0304373dc3db00021719b1650a102b02904a29028f05b3c71e91e60002211b90d630644e4e244c4e302e4b121c0b64e030a27a0430bc4dc00024a20518f1de0230384a425212705500e2a81df1250002361fd,
0x13c922f03222b3c319c4382334e830a27a04327c05726b03f2f04a30b60b90bc0bf4dc4e000020519b4de4dd4e14e74e521302e2b321d0624e04e427c05726b03f2f04a30b94dc00024720519b4e625b05b1e84360240e20d94a30bf4dc1a24e5,
0x10bf4e00cb0070d24a31f01f33bd1ef0ba03f2683ca2884e90b94dc4ea0002050a204c2961a806101c25e1a43fb4a848f2b10bf2850cb0070d24a31f33bd1ef0434950ba03f0b92683ca2884e90bc4dc00024820502e4e244b30644e44c4e3120,
0x100020506221c23502e48c21401c4ae1a81e304c36a05b3c62961ea1e406135a25e25b0bf4e02850cb0070d24a31f01f33bd1ef4950ba03f0b94dc2683ca2884e94ea4eb00020516629004a36a05b2142961ea02e06135a21c25e25b0623fb1a2,
0x13c811a29b3af2fc00308107f03d01d2601ac1770001ac16d08e0854052243c11061000000f208e0420391824ed00008c28e3c704a1e721429035a02e49d2b221c4433fc4ec4eb4ea4950ba03f2681f03ca3bd0072881ef0d24e94e00b94dc4a3,
0x100023f1860990730390630ec0780090020e507343d47f4f14f017201717320203e02819021f1f80e701a48a19116e18c24647a06e17a0184ee0001cd18918213c0eb08f07f03902024b03d03626110c0482ca21102d1d00001ab16d14110b0c8,
0x13c13df2244f543b4f41012023c20284271811f80e74f248a06e0414f318c48b28c0460c82490c247a0001cd18913c0eb07f03902040736300021107706b0200630ec0780090020e507300025106c03300700a0ef38e01013b06019401a193136,
0x12640001a51721390c808e0494f14f017201716e24617a00013c0c808e0854073df4274f70001cd18909003902000910000b3c11011052243c205d4071810fa0f701800a43d0f243b07300206e4ee00006e03902000905d1050fa00b00a1000f2,
0x118217316113c1350af08e07f0010e94fa0090e802f21f03e17316d1134f943f0184f84f70730020ed0784784f62210414884f348b18c47a06e0c20c528c0460c82494ee0001cd18913c07f03902029b3c82fc11a07b00d1ac1182ca04736f17a,
0x10184fc35416322101604124316813606804d01048442d27213704215101318c47a0c50f00f30f94fb4ee0001cd18913c07f06d0200090ed0e84780e902f48a4fa21f03e17316d1134f90221d72c903b23f03406d00117d06647a2210001cd189,
0x117316f13c09006b0340202cf0364114193d62570810492f611a1b43e73c801e0472833ad2643c50093b01460e30123793784832011fb0281f90e80c53771540140f60c206e18700023f18718417314113111a0eb09003a02010639e05d0f82ec,
0x106e17b17e1870002271cd18718417313c09003a0203160221651d004902d2572542104111090482cf26203603d4192cd0811b42f611501e1704084183ad3d73794830120ed0e416e24606e0c523e0460c824917b17e18722226403e0001cd184,
0x10001cd17316f13c1390900360201653160490221b41d001e02d2572541b02104111090330482cf23626203603d4192cd0812f611517016d4084183750eb0094ff21e0e602f4fe1fd05c27022216e2460c523e28c0460c82493771540140f60c2,
0x12493771540140f60c206e13417b17e1870002271cd18717313c09005c03a0201653160490221b41d001e02d2572541b02104111090330482cf23626203603d4192cd0812f61151704084183750eb16e2460c523e0460c824917b17e18721f03e,
0x10c824913a0002271cd18713c09005c03a0203160221651d004902d2572542104111090482cf26203603d4192cd0811b42f611501e1704084183ad3d74830120ed0e40095010e633226421f03e18e01a19304142e50016e18c2460c523e0460c8,
0x104901e2571b04110332cf2360362cd2e80001b31ab1411391310af0ab0890111653160490221b41d001e02d2572541b02104111090330482cf23626203603d4192cd0812f640841817317042301726519017550218717e17b16e2460c523e046,
0x10390221d210e10802d00c20f1100001ac15f15110b04710e00c03941150511050425616540c42a07c40817342301726519017516e24624906617717a17d40900023b1cd17413c1310f10af08e01e1b41b00490332572390001b31521310af1b4,
0x12465050002271b318117313c13110b0af0ab08206b0470073b02640123d73782010281f902f37522204119301a21e18e1730001811731700eb09906b00702f1f90e60280092010ed4830eb21f40803e00017316f0eb08706b04d00703b2561d6,
0x116f08706b04d00716d01742a11516e2460001cd13c1310f108e08104e16d01742a1155085091fa04916601650a16e18c24617717a0002271cd1b318117313c1310f10af08e07f06b04700716d01750411507c5085095071fd05c16b16216e18c,
0x101850313a13401013904214f14c4fd3771540140f60f04fb23e0460c80c50c206e16e18c24624947a4ee0001cd18913c07f02027004105c1931fd01a50918e00022718117317009906b00704127022305c02f1fd1f721f50803e000227181173,
0x12332282231b11ad18715303700f2f84ee0002332231b11a518718116f14413912d1150370184ee00008f08d2db1520f50000f208f07407150741150550417717a1621650001411391310af08e08908201141150a50516550c50d50e50617a177,
0x113b0e70b00830770393264ee00022d2111cd1a517115d1431390e70b008908131e4ee0002111cd15d14313a0b00810770393044ee0002332231a518718116f1391150b00900372fd4ee0002332231b11a518718116f16c1431150372fb4ee000,
0x12231cb1b11871410b108304c0470373414ee0002262111a51711430b008907705f3404ee00022d2111cd14310b0cb0b008103933d4ee0002342111891430b008107705f3344ee0002232111a51150b009805c3274ee0002111cd1c91a5171143,
0x10c708f07f06b05f05e0204394ee00023f22621415113d0eb0b207f0390204304ee0002292111cd1890e707d0780394214ee0002341cd1430f10b008141f4ee0001cd1431420f10b00810474124ee00016114013310d08f0470110033dd4ee000,
0x102001e1b61b40630492001fa0002511b30ec0af3842d91370ef0002111cc0f508f07905c0c741c0060c30141520002272121b409b07701f47f4ee0001cd1890c708f07f06d03902043f4ee0001cd1890c708f07f06d06b03902043e4ee000181,
0x113906028b19404601a24a18d00023f19f13e09903e47147234520036e0630e50730784f54070c800025123121116f15113b09b07704702001e3e41b31650001b415d15512f0af03e47e4720784f540700022721118618316f0eb0c708e07f077,
0x10002271cd16b1430f10ed0b008e2d02d606617a17d0001cd16b1430f10b008e08132a2d734214f0422742051383220f00002111ce08e07705e27104105c1342760103330002232111ce18308e07705f05d08305e3022da0002311a517216b143,
0x108e06c02019352c04121e47d4031ff0282000631b701e1fb1b30492590392393112460784070734f50002312111b11831531420af0770470202f903e11452e00d3e711316d17324d03d17000023116b08604d0281fd1fc05c04916b1655311b2,
0x12380365342cf20f02d1d21090223162ce1d32293033d42d216804d16716416106617a1861354095304053220f04f507840700021116b0af08e08007705e02047c03e04121e47d4031ff0284722001fb0630491b71b407300024f2111b11830b4,
0x11830eb0af08e07f06c01f24936203503324723800014413912f0b301f00207706f0630061b70c700024f0b401f00b21e48052a22304147d48247847a5360730784f54070f013513853000021116b0af08e07705e0200392595050491b301e535,
0x104227304d00023b1cd1c91a318b09005d0210162c83a125725423b39510e03300c2361ac3e20362fc26124c0813012da52e5391b31b001e53818b01a37018f1740e703e00921e0e648022319304134547d36e4720e507317a18600024f227211,
0x105d0270f814b2ec0130f90f313f1013c218114c15c01515e15a0000f209003a0222c91d02283470340152ef15f20402906715a5121611641672052440001ce0f10c908d08004300a0f30f542d0143480c40060c804628b1560600f113c010137,
0x105b00b1500422ec1370ef00018b0f209005c0f853f00a1540f134801015c01515e15a53d00023e0f209005d05b0271401f601105d0fc10500b53e13f1013c21810002292150e70900592af22405d3c11061000002292150420fc00b011106140,
0x100023f2111ce1b31ad1a519f13b1310af09008707707306d04321032d02d0351d010724602241110910c3cf50524a23e17b1781870002111ce1b31a40c90af09007707306d04147d4841ff0282001fb0630491b71b400024f2111b11891850b4,
0x121011154517b3d31b02490465431b300023f2111ce1a519f0c90b20af09007707306d04332e40018f52d16f03532d23854417818700023f2111ce1b31ad1a519f13b0af09008707707306d04318f32e52d16f03524c32d41110c3cf505178187,
0x11d01070222491090463cf5431fb34a25754201e5473450e50784f54070c517b16900023f2232111ce19f1891850c909007707306d06705b02000b1090223cf10710d5461b300023f2111ce1a519f0c90b20af09007707306d0221d010902d00c,
0x10b40af0900382213a433232e13813516f01003519613c32d54521002d1d01070221d43d303124c23724622741110910c0343cf2440ef0f50f21542243c122650517e17b1781870002161ce1b31a519f1351310af09007f0383d354523d21002d,
0x124704603528c18b4f301a18f17403e21e02f22319304147d48450f47a27316804d54906c0012030680ef0760f65051b10c81640491b44720784075293450e51430e74f44f52243c122606e0060c70c30141540f51b706717b1780002161b30f2,
0x100103406822702903115f1d401554815a17e0673b44013233b72442052740c82b02241433c11450f601415437706e0c200023f2231ce18918506c05b02000b04227613705c01027113600022318b18605d1d63e43e110f00c3e23de30123d43a,
0x10100f20ef00a0fa05d10500b1003c122443b4f51483c527e3de3e230124703524918b0f604601a01428c19615713c0c80c217418f1781013c21810002401cd1720900440203032272ce37e0391641670160001cd1b31551510c908308104706c,
0x104d2ce03b1671642d10160c50c83a10660001cd1b315d15513d0f108e08102001515f32a02914e0133231503b747a27716720305c04d16b1682b00f601415400023f2232161cd08207d0730491b434a01e2011b60002502231b30af0831383df,
0x103e19218f00024f2111811730eb09a00b01a18b19203504124913404601028c19613c55213847a27100023d22d2282111cd19f13d08e07f03940206000023f23d22d21118a08e03924503603531124910904602223e2381d35052393d40391d7,
0x106c0221d21084fa11302d00c4f020f10d2c80395550162591660491fb0282020631b51b253a5381fd16a27104126f07317a36f00024f2242111a518317216d14113908e06c01f10a03600c53910e23a0001541411390b304701f48022321e041,
0x103603d4192cd17008107e0172f611507c40841848337715401413b15606023e28c04624924618b18e19119417e17b1870c50c806e0c200024f13c09809008702025948147c47e5561fd16a27104126f00024f2242111a518317216d14113908e,
0x11113e316639b0162761fe16b05c3991f727133204118b19117b1780f60140c21b30002231831721430b209b09809007705f04302004127054b05c16a0161692741ff3160280222001d006302d1b725421001e4111090481fb1b31652cf262504,
0x118414312f08d05f0432572eb39510e1d800c0223e155b1623fe0001ad14313312f12510d08204303424122803b0311d61d300015f1331250c800b1001053c105d22443b4f50f60140c200022d07706b03d02014f3df4104f51483c527e00c3de,
0x13e110f00c39523903316b1b105c01e27155904155d0c513c19623d19117b5123e230117424703518b24904628c0c80002402231ad17209808d07702004d53c16701655c2ef27354104216c27713705c01027013506717e3fe17b5120002231ad,
0x112f09008d0810090e60ed02f0631f92020281fb0491b51b256016601616a1fd0002241ad14312f11710d08104303552b23b04903325725423939500c55f1660001ad14312f10d0af0840433a152b1d63e110f0001ad12f10d0af0840481d63e4,
0x10f00001cd19f18909005e02300904127048a05c1ff0280002231851170ed0eb53807301e0121b30e40ed3990090160e61f72715603320413eb55e55d3fe1463c52805610eb3e230117421f17b13c15719101a19618f0002401ad1aa172143139,
0x10362611ad2373e13e41d010f10c2fa2f225820404916102934a01620516918d42d35401a0f334819500a0600f53490140c90c30061b40c717b17816b1fe13c0f11372750421392761912210411362700002260b409007706001f4064274f813b,
0x121f15241d36300219018d00024f23f1150ef09c07706b01f00b00703e21f17356301736017216e07d03d03501d24b2452611ad0363e110c17b17800023e22318517314113d0ed0c709004803e17321f01756317216e36003d03507d24b24501d,
0x12c925725406617d0002332231ad18b1531520cc08e06f03700f26104834611210c0002311ab1a513909c0485123584f020f04826103d30111210953955525523a1720170001541411390b308708506003701f24934903506016d1563d7014264,
0x117d0f300a0f10002331ad1731530cc0b008e08506004703700f1612c90162441690001ce1230cc08106d03400124306804d42d2720001cd18813306f00305c2765140420002332231b11ad18b18715303700f05c27651404242d06800124406d,
0x156a56055c3951b001e56e0f300a1390f110e00c2270311d517d0002331ad17314310d0cc0b308e08506004704303700f0090e60ed02f0631f92020281fb3750492221660412f426f1fd27356b04256c56d2eb1b51b21391360661d82270311d5,
0x100021207706f03724204d55c16817e17b0001cd1ad14312f09008204351255847c53801e1fc1b50280354261fb1b318b05c3a901a27119316a1f718f03e2f93e70ed0730120e40090eb0e61463c528040821e00018613d11608708004d16a016,
0x12652cd24924616e03e3e603518e18b19628c2382470002401cd1711511441330f10980c740601e4071b607800025023d21119f0af0774f500607307000021107702100c3ff51215d53f0271f514905d0130fa0f400a2260f63c10142ae224152,
0x10001cd1b11551430f109a08f08133b2dd17717a0001cd1430f10b008e0810110421511380130100f20ef57257613c1570002402121870f108e1600293ff14d14a0002120f108e07040c25617d17a17706603951223a1870332f623c081046408,
0x10890810474805731b60c60002111191150eb0b207708540051f2cf03620f31102d1091d22d530325816506617a17d18c18f4095120001cd1b414312d0f109a08f08540051f2cf03631120f23902d0391091d240406617a18c18f2ce303409512,
0x105e3f52cf08550751016257c4110362571b216f18d23704903503357a24823c1b11b417a51218c18f0001cd1a01430f10b409a08f33008507f51f1d23e72d542a30306617d40951223a11100c10a0362370330001cd17114313913112d0f108f,
0x108f01f43a03500c50f41124510a16425703653524c5744f55370c54060c71b113513813b53000021119f1430b408e07705e47d55447a4721642005350630735744f50c540657d0c71b713513813b5304053225120f00002111430b409a08f077,
0x128a23c0c857f57e1b11b413513b4094053220f05305120002111430b408f07705e0730125380e40ed1460093c50e60eb2803324173f52cf08520f51f02d1091d22d506617a17d40951223a0362370331b10001cd18316f16114312d0f10b409b,
0x13c503e0eb2802f94083e740c58218e01a19618c16e23a23706003503328a24823c0c81b11b406617717a17d40900023d1cd1a018313d0f10b408e0492571650393032560001cd1b516215313304925716503930325658018e01a19623a060033,
0x12000631b700024f23d2111cd19f1831440f10b408e06c03902001a19318b55404103547d50f47a4721642005350630735744f50c540658324758140532253013b1381350f00c71b75120002110b408f07705e0730125380e40ed0090e6146332,
0x113a55206019319601a5861925852b01560f63770730780144f54070c206e2470002111cd19f1440f10b408e07702004628c24906003519418b00023d19f13d09857501a47c4f319355404147d5531642575351b44092470c20732b037706e472,
0x11cd1841731441160f108e08106b00703d1704173750eb10c24d00017316f1611441331170360030ed5380090730e50000b406c03101f13704242f2732ed30316c27725816505c0491fd1fa00023e2252111cd1b51330f10ec00316447a54248b,
0x11451b01b338e58b01e0c206e0c80c513527023824719658c19000024f1cd1841441160f109c08e0810205872241540c83c137758914558b0770631b70e600024f1cd1841731441160f10b408e08103550c3795081f723824717403e21e00024f,
0x10b308e08106c01f0070491642594703745521390f61b301001438e01e13a3b31af06031928b2491352700732243c114500024f23f22d1cd1a31a21841440eb0b308e07706c04925916437455327748b5521560f60142242b01543c1033377073,
0x103336228b30300023e2111cd1b31331310f10eb0b308101f00313704242f2772733992ed0161660491fb0282020631b51b201e23a1b006003334936258e0ca00606f2b01540023770663034092380732243c114500024f23f1cd1841440f10eb,
0x106307758f2243c114506613530340923800024f23f1cd1841440f10eb0b308e08106c01f32258e0f60ca0144063492243c114528a15506000024f23f23d1cd1841440eb0b308e07706c01f13704242f2772733992ed0161660491b201e23a1b0,
0x124f1cd1841441390f10eb0b308e08106c01f07158b01259258c58d1901961f70ed0e40001cd1841441160f109c08e0810340f852200a14a0f356c1600420292732042ed1660492ce1b201e0c60060c459113938e01015513a0605901fb028202,
0x10c206e0c859458c0120e40ed1460093c50eb2802f94083e750c16e03518b1f721e0e62382470001cd1841441160f109808e0810422772733992ed0161660491fb0282020631371b51b201001e13c1b059255553913530340910c246035247000,
0x10b208e06b01f0141521563630c406040e00628a0c80c604601e23e1b150c24903518d1961f721e0001cd1a91391160f10af09c08e08106b04e00958a59319001a59521e0e60662221923034090001cd1841441160f108e081014154156377586,
0x119319021e2210001cd1a91160f10b009c08e0810c43490065980c60e50eb0001cd1a11160f10b30b208e03601f5771374f501015713c0002400f108e06b05d02006057715642d0145761520c436300640e1f721e0c600023b1cd1a91160f10b3,
0x11650284162010780631b51af0c51f721e22106617a4090ee0eb0001cd1160f10b008e03640816e42a0350001cd1a916f14113d1391310f108e0811094172dd5320663034090002271cd1a916f1430f10ed0b008e08107c57840859617404103e,
0x107f06b05d04700715101304243d1380f000018708e06f06b05e02014a01339414e16002920404d16739c53e0f80f200a1540f75641380f00ca34901004642342e24859d2ca26013603d23d04131141703359624d24710c23859c59b3031ff258,
0x11cd1b31861160f108e06b05d04702059d51023e11507c04640824924616e03552d3791920e50eb0c50c806e00024f23f1cd18416f0f108e03602050b50603523e52d42304619528b06013a01019313600023f2271cd1b319f1861810f10af08e,
0x12011b652d5a11922220415a20c50c85990e51f721e2210001cd1b31160f108e05d04703602051007c17559d40850b24616e0350e50eb0c506e21e2210002271cd1b313d1391311160f108e07f0470360203995a02710c50c806e5991f7221000,
0x113a13606004119519206640900023f1cd1b31810f109a08e07f06b0480201600295224f514d14a41059f13843b0f00001cd1b31871810f108e07f06b05f05e04802021f37503e00017316f08503619001a37518b16d5a316a1ff1b156302801e,
0x10f108e07f04803602041150523e04624628b03558618b0c50c80001b313d0980480205221604f502957614d14a56c5a613604143b1381350f00664090001cd1b31810f108e07f06b05e0480205221604f502957614d14a56c5a643b1380f0010,
0x114a13843b0f00001cd0f108e07006b05e02016804d4041671645aa10f10910c0001cd1b31160f108e0480360201b151001e24659711507c1b60354085a116d1740415a503e19319001a5a952d5a75995a80e50eb0c50c821e2210001cd1b3116,
0x110702200c2cb43a10f23952b03323d04624a2581b101e1b30001b419f15d13e0cb0af24659d0350001cd1a916f13d1391310f108e0815a45ab5ad0e50001cd1b31160f108e03602059f42d5ac0001cd0f108e06b05e0205221604f502957614d,
0x10f60142242b01543c137714506e0c200023f1b315113c08e07f06c04702050411507c0001b31ab1411391310af0ab04e1370103870f04f313604148928c04624918c0355b01ff0281fb1f72210c80c22730001cc1b415d1391160f50cb0af020,
0x119218f00018511709a0680c40140061560c806052d5b513504119419101a18d00018513e09907303b02100a0f60ef01401015713c00024007305d03b48542a1652370490331b41b11150001cd1b116912d0f10b408e04e3b73b927450f552156,
0x122d2111cd1c91b115d15514310b0cb0391d002202d31617b17e0001cd15d10b0cb09008154b56316a01627416331603b25402241110900015f1411311251170ed0eb0c708105d04804119113501a5b519600024018509907303b22102f0413b0,
0x11b10f10900830462cd3130812f616d40841801726517517818700017416f15312d09008704706c00103406822702903115f1d40155474012442050f601406717e15a00023f2111ce1a519f0e70b20af09007707306d4044055125ba16804d000,
0x116f13a0b105c03101f5ba2102540484111121090001cd1ab1411310900810480631b50ed01e0095890e50002510b106c03101f58937901e0771b50630ed0095a519001a18b16d19200025118416f13a0b103101f2ef2ee06717e10810e0001cb,
0x102301f00a0f10f50100145644271500f30001cd19f09007507005b02300925403931623b3175c316525817e17b1781871af0001cd1b416b1430b009004b5c12373130331781871652584190001cd1b416b14313112d09004b5bf42e0002511a1,
0x105b04602342740653d54042d0421390105645c506f0c30060001cd19f18909005b02301f02f2221f904102826f1fd05c16c5be13620301004d2761382730001cd1b118a1150ed09005b0460f101000a13b0f54060140c300600019f07705b039,
0x10ed0b009005c16c05c2f21fd10c02823a0361f903334302f23e18d22204642342e0ef13a1af1b22732761502452480001a118a13a1150ed0b009005c5bf2020410281362210e621e1f70105c71385c81b31fb0c51b22480001cd1b413a0b0090,
0x13e72f632107b2545c40393f510f10910c1871652583e60001cd1b41711390b009b09004831c2541120395202581650491fc0281fd05c27104119201a03619623b23806003328b23d5ca24518b13413a1af1b22762ec1500ef0001cd18a13a115,
0x116c1691661633112f21af1b217b18727327615000018a1531431391150ed0b009b0900470375bd03e18e01a19304122221f02f1f90281fd05c16c2f218c16e23a0350332472380ef1341af1b227327615000018a1441391150ed0b009005c047,
0x15720603f736151618e0e835401a02f19222204127105c1fd0285552591fc1b40492585ce0ef13413713a0c51b21b51872761505cd00018a1391150ed0b009b09005c0472f63e707b3285c43e63f521f02f1f910802800c1fd10a05c0492eb036,
0x124622203504106018d19319019613413a17e2762ef2ec1500ef2730670001b118a1391150ed09c09005c04816c05c5be1fd00c02810a1f903602f24622203504118d1935cf5cd1341b22732762ec1500ef00018a1391150ed0b009005c047157,
0x102f5d25d15d01341b227600018a1391150ed0b009005c0f75b50605721523573f751618e01a1fd1920280410e81f92230ef13413713a1af1b51871381505d15d01b200018a13911a1150ed0b009005c2552fa55b1d016c56605c1fd0281f902f,
0x11501660491fb1b219204122302f1f85d413400018a13a1150b009005c0491651fc01602816a1fd54b04119201a19606016927428b5cb5ca18b5d313413a1b213800018a1150ed0b009005c1690165cc1650491fc02816a1fd05c27104122221f,
0x15d500018a1150b009c09005c00308208407d03d34601d2611ad30116e03518d0001ae1a51431390ad09c5552f20c51b227315000018a1411390b30b009008304703723a2f203310c23e03604634328b06018d19601a24824518b0ef13a1af273,
0x116255b0163e116a3de5160ef13413717e17b17818710c0001a517216f1391331150b009008305c04825555b2ee3e13fe5d710a03610c5d624635703506018d19613a1af1b517e17b1782ef2ec1500ef2730671b41660491fb1b20e802f1f85d4,
0x10343e23de30153923a00c2f25d95da17403e18e01a5d85d51920415be0e82232201661b402f0491f81fb5d41340c51b21782ef2ec1500ef27306700018a1150b009005c0f75b50605721523573f70ef13a1af1b51381500001a618a0b005c035,
0x12640780474180630eb0ee0095dc0c51af1b51781871f721e0e60001cb1a51391160b009006f0470373e23de30153923a00c2f25be1660491741fb03e0282652021b70470630ea0ed0c51b21b51782ec0001cb1a516f1390eb0b009006f047037,
0x12010780630814180ee2f61185da3e70c51b51872761f721e5db0001a618a1430b009005c2584163130782cd0630814180ee2f61181155da3e75dd0ef0c51af1b517818727315021e5db00018a1390b009005c0473132cd1715bd17525803e416,
0x110c5de1b21b517e17b1782762ef2ec1500ef2730671f721e0e65db00018a1390b009005c01616916a5cc05c1901ff16503e0284162642010780470630eb0ee0c51b51f721e0002251a51391160b009004803616a01605c1691ff5c4165028416,
0x136305c41441827126504103e19218f01a5721960c406000628b0c904623e03324c2370360ef13413a0c51af27615021e0e65db18b2452485e100018a1430b009005c2552fa55b1d01663e10493de1fb03e0282652020470630ea0ed0095e05df,
0x12cd2f61154080eb16e0090350ed5c20630c51b521e0e62471b023d0332381af0002512331441160b005c1fb0280492021665c22f223d23a1b003310c2385e25e10e621e1f75db1502730ef0c51af1b200018a0b009005c1690165c416541616a,
0x11431390ad04414a53f5722261573c10602ae1433573f73450ef13a1af1b50001a60b009005c0355be20300c04d10d1680390162591660491fb0282025e416a23a05c0334282381af1b21872742770425e31371f70001441160b009005c047081,
0x11680161663990491fb0ea0e40280092020ee0791b713a1af1b217e17b1782742770425e31371f721e0e60002521431160b009005c06028b19604601a24818b5e723e03323703610a18f00023b1a517214312d0ad0443e23013de1740001a5172,
0x105c2f64080811715c44164180eb0090ed0780635e90c51b51872740425e313721e0e60001431160b009005c3720603b523719616f03601a01724518b16d3de3e100c5e82243c114501214618f1743c503e2802650475e655b5be24220304d162,
0x11680390162591660491fb0281f902f5ec16a1fd23a05c03342810c2381af1b22742770425e31375eb0001440b009005c5bd03e18e01a18c16e19303504142e22221f13410c24723a23d03323800014412d11809005c5e510c5ea0001160b0090,
0x12f63e707b3303133e63f519304122221f02f5ee11110800c24510a0363111af1b20002332271cd1811531431251150b00ad0472422ee04d1680161660491fb02816a1fd05c2700411f92230002271cd1b118115312511a0c95be20300c04d10d,
0x101a3ce18e17303e5e81921355e60410790e822322006302f2011f80281fd16705c04d16b1685f003610a1fc1b400c04910e2585ef13413a1af1b21b517e1781872742770425e31375eb5ed0000b009005c04731531a0001cd1421250b0081047,
0x11fc05c04d04916216b16816513413a1b21b517e17b1782742770425e31375eb5ed5f124c1b123e0332371af0001420b009008205c37137218d19647401a3ce18e17303e00024f1cd1891731711421170eb0b309907f05d00b37137218d196474,
0x11b21392742770425e31375eb10910f5f10001420b009005c0491661fb01602816a1fd05c2700411f92230002271b118111a08106028b19604601a24818b3025f21921355e604107d0790e822322001d06302f1ad2011f83e102855b1fd167242,
0x11371b20000b009005c1184183e726331732131616101616b05c1fd0281fc1660495cc3e63f519304122221f1f81b217e17b1781871090002271cd1811431391180b00900482ce03930325423f5ba2103e822221f02f5f45f323e0332371341af,
0x11b40491650001b114114013d08e08508204701f1720174f017156934624503610c1860001a514109c08e08504818e03e01a3de5d73e155b24204d1921621685e60415f40e822322002f5f62450365f55f15ed5eb2772740425e317817b17e134,
0x10b308e08304701f0605773573f713713a1af1b55125f70001a60f10b005c0352c823a4f003324d2380365f95f834328b06018d19601a18e17334503e3b017a2200e800023b1b117112d11a09908e08201f0221d84f92eb10803555500c24510a,
0x101f28b06034319616f03601a01724518b16d5fc1745fd00023b1cb1b11a517214312d0b309908e08301f28b06034319616f03601a01724518b16d36f10c17400023b1a517212d09908e0482f455508124c2da52e1860001cb1b11a5172143139,
0x117214411a0b005c04d2742030425fb5da5ff5fa16813713a0c51af1b25125f70e819204122313400011a0b008205c4fa02216d1132cb4f01d82542c82eb03923a03324d2385fe5fd17a1681b416625904916500023b1b11a517212d09908e082,
0x12232735da0422771370e816a01616c5f41b213460000017211a0b005c4f02ca11302200d2cb51e23a2371b003324d2380ef17a16116a56d04d16701616c27317d5fd1920412235125f71af13a1180472645da0422775f46001b21341370e8000,
0x127301604216c2775f46001920410e822322013413713a1af1b217a17d5125f700011a0b005c0224f910803500c24510a00014013d0cb08e08504756b0811112da52e00c24510a03623a2370331b15fe6015fd0ef13a0c51af1865125f7192041,
0x113413a1b21b560424723a23d0332381af00015e1440b008508105c0630ed2020090280e61f737502f22204119319000024d1811190ed09c0850222cb2ca23a4f003324d2380366035f834328b06018d19601a18e17303e60256d04d1671615da,
0x116e40c03542313413a1b506617717a17d5125f760424724d23723d0332381af0001cd1a51611441330f10b009b08508105c0630ed2020090280e61fd02f05c5a521f42618e3e617511501a01718c16e0354236051fb04916c259016039161254,
0x160706800122706d0312c956d1d81d50222cb6062ca2c84f01341b21b506617a17d5125f760424d23a0332381af0001a51440b008505c0472243c155714505c0122710e40ed1460410093c55960e628002f42659d5a521f18e3e601a0172f918c,
0x12381af1650002272261b41441390b009b05c04e51439916a0161660491fb02829b2023c806311a0ed00d0090eb1180e61f704702f5ff26421f0ef13713a0c51af1b21b55125f76040001ad1a51721530b009905c04900f02f5961f8041605193,
0x10780630ee0090e61f70ef1370c51b50665125f723719007c2f916e0ea04726503e60926108103d17024d18c03516d24711323a0332381af1736080001a51441160b005c0475270f72db00a42a42c2741510422760ef13713a0c55125f7237033,
0x104d00115e24206b42a38c0491691631fc01602816a1fd0ef1370c51b20665125f72370331af07c00022722416c1391310ed0b009b08105c04e0470f700a5270f352838406a04d00115e24206b42a38c16916301616a05c60a1ff165028416201,
0x15f760424724d23a0332381af0001a51440b005c0470060c30700140020f741d00a1451fc42c3c104904222415207460a27651a05c0ef13713a0c51b25f701a18c0352470002272231a51711441391150b009b05c04e0f700a5270f352838406a,
0x10332381af0e92631153e760e0001441180b005c0470281fd1fc05c04916b1650002271b10ed0820491fc16502860c1fd60d1f82e402f60b1d202d20f2e82f607c2f919003e60926108118c16e03d03517317016d1136081341371b217717a512,
0x10282701fe05c1b223d0332381af1f702f6040002272231441170b005c04e0060700c30020140740f75112db00a42a42c27415104227605c60c60f0780632cd2711900ee42e04103e00922221f1f80e70ef13413713a0c51b21b55125f723723d,
0x11a60eb0b005c15252848927306a04104d00119319620315e06860c42a2cd5c22020281fb04916916601616a6111340c51b20665125f71b023723d0332381af0e92631153e760e1f702f6106040002271440b008105c04760a0491931fc42e563,
0x11a71a516f12d08e08201f14c3931005fb5da3c10ee2ae22406336320150741660f2c81621656126131f702f6101481183c53e727e60e23a0332380c51af1b21b517a5125f76040001440b005c0470630ee2015da0280421ff2771371b5000228,
0x12db1511930420412762700ef1341370c55f714c0002272261b40f20b005c04d20339b5fb5da6150ea1680090160ee16a0e621e16606305c02f0492011fe1f81fb13a0c51af1b21b55125f76040002270ee0b005c5ff18f03e26504700023b1b1,
0x10f20b005c05c16a2760160421692740002271ce1870810c30060140700f700200a1520740f352838404d16901616a05c61706a00120315e0680ef1370c50665125f760f6160491fc1b20780632021b50002270f20f00b005c00a0f70f3527013,
0x12d15782dd61a61960f6161341371b21b50665125f76140002270b005c04742207019300204141d14522221f3c115113923f02f2240740420341f752827324306d06a02804d00161820315e0681340665125f760461960f6161b2137000227143,
0x15125f760461c0002280b005c0472650ea03e0095fe0ee1b40630492011fb0286130e621e1f702f1922222730410421ff16c27127761b61413413713a0c51af1b21b55125f76040000b005c0470630ed20200902859e0e61f75ef2ce07f1d5521,
0x110f0660002271b10ed08e05c0480460c823d52752b0002272121b41a315d1550af09b0776192dd60f61a61661d10910c61c5125f71b21370000b005c0ea0090470ee26506303e2015fd0286130e621e1f702f1922220411ff27113413a1af1b5,
0x10f10ed08e05c04801e1b10c603300623c0c80001a012f0af02300207941d5291f73991fc3a948704961f28c1960601560141450f73c100a23f2241520740f303452838427324306d06a06704d00120315e06840461960f0ef13713a61e10c109,
0x119528b6210601540c415713413a61e1f90281fa23a03925710f0001b20ed07805c0480090ec3750ed60519022237942342e16d03524641123e52d04662119528b1450c40603c15725775762240740ef13413713a61e23a03910f000212151119,
0x10eb0af08e0770485bf21e0ec02f60522242342e16d3b60c203501424623628b15641103306024a23e28c13413a2021f90281fa23a03925710f6230001b21a40ed05c0483790ed3770090ec07737560519022242342e16d03524641123e52d046,
0x16236246200002271cc0ed08e05c04813547753a21e36357b40a1b601e0c700600025123d2272111cd1891190eb0af08e07f07704802101f36f03e47234521e36359a57b40a1b601e36e0c70706212480c80460002512111cd1a31a112f1190f1,
0x10c813413761e0c913c19606028b13a0001b31a20f00eb08e07f07705c0480203700410e71353454f44790e54f506e62636e57328b0c962562206800106d0341d623f3a101661927324316813413761e0661642021f90281fa25823a03925710f,
0x10ef13413713a61e2021f90001b31a20f00eb08e07f07705c04836f18b03e01a21e55402f27e2240e73c53c14f447214814507706300025124f1811190eb09b08e06c04800b36f18b03e01a21e5543454034720e536e5744f55734100f60140c2,
0x123c0c804662a62462323a2581f92020390281642571fa62013a61e10f0002270ed08e05c04804d39b2031506225720ef2571641f90281fa6236206270002272120ed08e05c0480f341057236362940a1b601e0c707000662819613c06028b0c9,
0x13c514825823a00024f1541190ed0eb08d07f06c05c0485412742ef57116855b0163e15603de5e824823c13a61e10c06717e17b17823a2550001a51a017215409007f05c0485fd34503e1924720e521e53a36357b36e62b40a1b601e0c7070621,
0x10ed07f07706c05c04816601604960f1fa62e25862c00024f2271541190ed07f06c05c0485412742ef57155c1685625e73de18b01a19606028b04662d62441403e0490e621e5541fc48047202813413a10c06717e17b1785120732243c114527e,
0x12243c114527e3c51480002502271190ed07706c05c0485ba61921060f33025725423910d1781870002271a51871711521430ed0cb09008906015628c0140460c20c853823d01e52b1b33a101660f25725403962f13a61e10f07300024f227119,
0x162c07327e3c51480002271190ed07706c05c04811441932e3e63f51781870001ad1ac1a517114313909b09004662462104923a2580396313e619342e0410c922221f00602f1b40c70e601e0094071b60ed07813413761e10c10910f51262c0e5,
0x10c415763413413713a61e10c10910f51262c27e3c51480002271190ed06c05c0485380c801e5b01b35703a93321746332f607e01d32d1ac1931070480410222102703165ba61905c60f16a16416163063213413761e10c10911217e178187512,
0x10ed09006b05c0480fa5b855a0c206000628b0c904662113a61e1920411340001a318512f07706b05c03d02305c1fd2700280411f922300022718111a0ed3e619342e04163122221f03902f2580e60495891b401e0c600606e28b377060623154,
0x102f22204113710910f11251262c6356361340002271850ed05c0481714194084182f607e01d1ac1781870001ac1a916f09053f22614a3c15722ae2243630020770631b601e0c707063762462304923a2580ef61e1013c21810002511b5185154,
0x10ef61e10f0001b21160ed09006b05c0480090c904600662141506e07463b0e60001b31a312f1160af06b0090080120e41460093c50eb2800001aa06b0310120e41460093c50eb2806390482105ba61960f2572540396381fc2020280e621e1f7,
0x125763e21004863963b1fc0280e621e1f70ef13710910f11251262c63563613413663a0002271160ed05c0480392542585ba61904960f0002271b51b118715510b0ed0cb09014a53f5722ae5730c904662107607000263c23a258039624623257,
0x121f0001cd1b11af1541431180cb0af09b0900810c90460066210c701e57b4f564023a2580396246231642571fa61e10f0001b21191150ed06b05f05c0480f34105720ef1341370002121b307f07705f05c0480f341057225836303963d623164,
0x10432f63e707b63341932d0482105ba25410d03964261960f6413f521f02f63f19313663a63518717851262c11210f10910c13761e6361340002270ed05c04832d6330e91070483b10222101b63165ba01e23f1fc1b43030492ce25817e178187,
0x13e64236450c701e1b30492590392395ec24713a61e21f1871013c21810001b11a515314411809b09006b05c00a0fa0f655a0141570c206000628b0c90ef13a0001a206b05c03d02363332d3e72f607e01d1ac1781870001ad1ac17114309b090,
0x131124613a61e0001b115314209b06b05c04703d0c764501e42e1b32cd0490812592f61150393e72396465ec61e2221871013c21810001b115314411809b09006b05c2cf0363f50002331ab17114314109b04703e2f91732f601708116e2cd035,
0x125916641e0490c61b01b30ef6191371d202d20f17a5120002271b11ac16b1430b209b08f08105c0471ad01d6441ac10a6470366496481013c218718117821f0001b115311809b09006b05c04724a0350464236450c701e1b304925903923c239,
0x104728c0600461560c80145270f700a1520f352838406a04d00120315e06823d04957c0331b41b101e64b23648503617210b03d00c2601100ef13a61e6191370665120002271b11ac17116b14309b08f08105c04752814e04d2db15e167404016,
0x101e1b304925903923c2393112462ca64764c3f513a61e61913721f17a51264a0002332271b115314311809b08106b05c04703552d42319528b06000023f23b19f13b09b0222cb2c923f03424306d04d00120306806617d0001cd1530f20c708e,
0x10af09b06d06b04e0470410210c700601e0c91b30464f504957728c15725964e03923c2393112460362cf64c38c2d140913a61e61913721f06651264a08564f0002271b11531431180f109b08106b05c04728b4060464f557728c15764e64d0c7,
0x152838464c00c27306a2ca10704d00164d20315e14c06865011a3c829b08564f0ef13a61e61913721f06617a51264a0002271b115314311811509b08106b05c04700241d0791fc52904939241c01e0742ae0002272121b118917116c1431150b3,
0x102165202f1fa1f71932232710001861531430ec08106b05c04701e1b00c703300623c0c804624903516d4f024d2472380001ac1a31440af08e02104623d0c80330061b10c765128c0601560c301400d0f707a2364ef00a0030361520f308110b,
0x120317a06706a0010660681932710741522ae1001453c12240002121860f208e08105c04704623d0c80330061b10c701e39d6542360366531ae10e10b01d00c1ac11061e1772712ae1001453c12240002121ac1a318918608f08e08106d05c047,
0x104601e23d1b00001a31300af02100263c57b36301e5720c70c40700ef61e0001b31a312f1190eb06f06b05c02400241d0791fc5291f70493993a925816464d3ae2ca65528c0601560c30140f700a14a0f338427320404d6190ef13713a61e14c,
0x10b408f07505e52865615e06a0010680665120001cc1860f208f08105c0471373840100f30f00001cc0f505f03a2cd1716475bd63918723c24817519003e0001a91a017116f15314109004702f21f0e603e63b2650001aa16f11906b0060c80c7,
0x10f006301020261e1b502801e1fb1b31f70e61361930c828a0002271b41a01861160b308e0491fb1640280161ff16c0002281b50eb0810491641fb01656316c2754840422731682220001cc1b518b1851840eb05b15258401415706013b00023b,
0x11b51b41a01861160b309008161914f5c43ec2cd0812f61151870002271b41390f00b009008107704e04b03903323b1b003901e2571b204966051265a31121e23c0002271b51a91a01861711531160b304759e4055303225271570090600ed13b,
0x14143630002111a903100a14a53f5722260f23c13df2ae2240002121cd1890900775e051d6613e631917416e4083e766252728c1570094180600ed63b13b0f00635c00102025f71b502801e2581fb1b321e0e665f1f71361930c823c24828a000,
0x102400b5d757124510a3b518d1782380333b300023f1cd1a512f0b309c09008207415f01502932a14e3423900f200a0f638e01400023f2111870f107d07707305d5d756023824510a0333b53b317b17819618d0001a512f0b30af09c090084074,
0x12111cd1b41711430b009b09008107703932a01534215f14f0290422052740f01380002111ce0f107d07705e55c5e73de17e17b1780001a517214313913312f0900824725546571fd05c27122304119213400024f2252111b31a312f09a06f05c,
0x102801e1fb1b31960002402272111cd1b41830eb0b30900810770395bd03e18e01a18c16e31910c66c19628c2581af0002402111cd1b41710b009008107703910f0393112540365172453e601717303e2f93e72f607b1145c43f51872581af000,
0x105c48a26f2211340411361391b21fa0002271cd1b218312f09006001f01e57b5651b21fa0002262111b211911509007706001f54d50510c2380001cd1b31551440c90af0830816624084180eb00918b0e621e01a33218f17466d0ed0632021b5,
0x163926503e18e01a19342e04164322221f1f818713461e28b19506013a00023f22711809005c0230812cd2f664740824616e3e626503e0002331ab17116f13c13909b0474271380f00001cd09007805e5c86210c46703df14f1f90420282761f8,
0x116b14313911566415041357266500207067628c15713c0e91483c527e1013c21810ef1340002401a91a612f09007f05c00704662164561e0001a312f06b05c03d0231b15b201e2371b00001b31ab1391300af0ab04e64723724762103564e673,
0x117a5245120f000022922718918113b0eb08f08907f06b05f05e0470410200470ea26500903e0e621e02f2230410ee48406361e1b500024f2271a51891811711170b053f22614a3c15722ae2240002120900770371923530410002311a5185181,
0x10352cd2470001a916f16b14413924a67603523724600014213906b05c03d0232f64080811710002331a916f16c4f56640001cd18909007706b02013a01006067215700023d1cd09007805f3634f83df53d14c0001cd1890f209006b02048643d,
0x101627316504252916c2770286366831f902f22204119301a18e21e0002511cd1871811700af09906b0775090635292011fb19001a18e0002511811700ee0af09906b56b1fd1fa2770286361f90002331ad18718115311a0ed03700f40816e115,
0x15f817326318d17a00017015d1531410cb09c08e23756652b1d010f2fa2f225816101616500023e2231cb1b41b118517313d0ed0af09008306f03726441d3d700206e0061b60c601e0791b71731f902f21e0002521731701170af06b02316704d,
0x112d11a0b309908e01f10702200c2cb10f52b10b23768756d17d5121616860161502732581650425291fd1fa1692740286846830ef13761e19018d06019613a1f902f22204119301a18e13421e00025117009906b05c4f02ca24d0220362cb603,
0x104301f1d03e12fa2f217b5126892572540390ef13a02f22204119301a18e13421e23b0331b001e61e1692731500422741370001ce1ad17015314314112d0b309905c01f56d6875fa5fe17d26301a18e16900023b1ce1cb1b117015d153143141,
0x109008d05c06e3770066851540c40c601e1b70002521731701170af07855c2ef0162ec17b17e06716a51255d5f856855568a1502730421692740ef1371732630411931345391b001e61e16e03518d01a18e0001ce1ad17014113912d0b309905c,
0x104161e13a13713426321e19619301a18e25823a0001cd17015414109909008d05c56855d16e16a5d703523801624510a0336686663b53b30c201468c1b717326319018d23a1780ef61e22204113419315606013a1960002521cd17015414109c,
0x10b401f26f04134a2221f80001b218511808301616766853b13b06015523e0333b31960001cd1a518b12f0b309c09008307402127753b3991670166686660ca5380060c201406f15400237707706320102807352968468d1f902f156135222060,
0x11900491b41931390001cd1b317012f0b409c06f06001f00c10710b0226872551d710f1d503b3e403123f22756c17d0660001cd18817016112f0b409c08e08106f0ea3d70090730ec0775380632010281f937502f17321e1b70001731701170eb,
0x14f000c2ca10717a00015112f0c808e08504700a0f30f16930101691340416902226910495290c20f519019313b0601961551b41b71af0331b10001b317012f0b409c07451267169216316b04227605c26f04122216c6906915291af0331b11b7,
0x119001a1954060c20146970c71b41b718e0002111cd19f1891811701330f10b40af07705d0030491641fb4740282000634035745731560c321e0002512111cd1b519f1891700af07707605d0f800a5220f70002111cd1890e707d07803924d395,
0x10001cd1a916f14312d0b409031957d18c01a28c19606069923c0c869818e06640951200023b2111cd1891811700f10b40af08f07705d58869127022204119319001a1951b418e00023e2111cd1811701330f10b401f003588691270222041193,
0x10331b11781870001cd18718116f14313912d0b409003701f5080730771fa5380630492011fb1b41b711817403e2650001aa16f0ee0b401f0e658902f65921f03e2650001aa16f1190b401f2574110493135c367f4181b423723a0331b1178187,
0x110c18c0352472480002231cd1b11a51a018516f15314411509003742d0f354000a0600f113c01013713551304123c24828a1870002231cd1b11a51a018518116f1441150900376780840811f768202869d1f922369c3de03e3e726511869b23a,
0x127339e54053e0606721541570140f80f20f50ef6a01fd1fa1f70281f92233e769d69c1181b428a0c30060c80c723a03323c1b10670001cd1aa1a016f1440b409016c05c2f227627304242d0f300a0f113901054013b06019601a13419169f28a,
0x142d00a56b0f11390002332231cd1b11ad1530f106003700f16c2ed58205c2ef27627339e54053e0606721541570140f80f20f50ef06700023b2231cd1b51b115309007503868167f6a12481870001cd1a016f1440b409016c2ed58205c2ef276,
0x126f69d69c69e69b2760c858223a0331b123c2ef27304242d0f313953d00a0f10671b40001cd1a016f1431390b409006003769e1371342486a31fd1fa0281f969c69d69b6a223a03323c1b10c30060c80c728a1b40001cd1a016f0b409005c0f3,
0x118e1736a624b03623a2370331b117818713653d00a0f10c823c19506028a13c0001cd1a01431390b40900600376916901fa16c6a405c13627604242d0f300a0f11390002332231cd1ad1731701530f10b406003701f00f2ed1fa16c02805c1f9,
0x118e17317e17b1781871362ef27304242d0f313953d00a0f10670c823c28b19506028a13c6a80001cd1a017014313909006003703323b1b003901e2571b20001b215312d0b322204169126f1fd6a708103d17201716e0355d718d35401a21e263,
0x10900840375c020263b0280e61f70001aa1160ed0b101f42d2050420292732040001cc18b0f106f03d2613013e110c00016d13910d0c708704802f2225ee04116c26f2ee56b6a908103d1723fe01756824b10a16e0360353435d718d01a21e263,
0x116c1696af2ec1b224c0812610002332231cb16f16c1530b009006f0371d03e12fa2f217b0001cb1b11ad15309008306f03724934903506018d19667213b42601005c6a416c1690c51b21b561e1712612f608100023322316f16c1531390f10b0,
0x10832cb1612ee0166b12ef15e01515c53f1540140c30060ca04623d03310c2380362482451652580c51af1b206717e15a0f50f80002231cb1b414113a0b009003827605c5c816c1690c561e00022319f0b009008402303642856b24505c42d6ae,
0x121f03e2f93e72f60811716ad67f0c51b31fb0670002331cb1b416f16c0b009006f0352495b63490c306001434815453f15c01515e0c561e15a5b80002291851390f20b009909007303b10d0393fe2562ee2ed17e17b0001cb1b11ad153133090,
0x141d0702210060410c31ff27101452718f1920741521453c12240002121b409b09a07701f27605c39e16c1690f20f800022309008404103827604205c42d16c1696b32ef6b46b20f41510130f80f20f56b02581b224c26118f2231fd0281f902f,
0x100023321116b14312510d0b00ad08107d07705e04b00500106c06803422766b2440313161d416131701600023321116b14312510d0b00ad08308107d07705e04b00526503e41621e0c50001b31711160b00093fd0c41570001430b009a078002,
0x11521af1b21b561e19522003e18f6b800016f1430b009a0743f70ee67a06326f2011f805c60f2770423f616b6bb3f518715a17817b17e0671b21b519041826503e13801013c61e00024021117116f1430b009007751c1691d16ba3123173220f0,
0x109a08f0820770733f759e67a02f26f2011f805c60f47a16704d5301381b21b516816b0002111711190f10b008e08207705e3f759e67a02f26f2011f805c60f47a16704d16b16857925904957a3335115126bc0f400a1380f001013c0601550f5,
0x10002111741430b009a08f07323b57903320523d3b43233493b706013913c0c51af1b21954055123220f60146b80002111430b009a08f08107306004d2052723b43230423b755213913c0106be16861e18f1954055123220f60140002111190b0,
0x12f607b1143226bb0f06b806717e17b17815a40018718f18c0002111430b009a09008105e3e11d62105f051751c17e17b32231a0362450002111cd14313a0b00900810770393f553151b5301380106c06bf40551261e18f1902203220f60146b8,
0x10b009a0900811d134431231707e4182f61183e726332c2442051af19217b17840018718f18c36e0703fd3233b71393220f601415506013c0106c361e1956b80002111ce1430b009a09008132c32314c66b2442056c203516f01717303e2f93e7,
0x10c518f6b815a1b40491651b220316727204d1686c50002111cd16f1430b009a0901184183e726331751831616101616604966c16f18d0356c26c43233b73220f601415506013913c0106c31b261e1956b817e17b17840018718f18c000211143,
0x115566706013c0101386c72636c627220304d61e18f1956b815a1686c50002111cd1430b009a09067a26f2011f805c60f47a1b216b16704d1680001cd1a51891710b008236336567a4722011f826f1fd60f55047a0591381536670146bc6bd03e,
0x161e00024023322518b1430b000c3ea1070221d81d403b03123f22703406c10b00103606824502903515f16f0150174013d33233b73220f623d0143491550600c518c1956b806717e15a1651626c52742052446c800023f2111430b009a090085,
0x151200023d2111ce08f07705b10d3b800c1093441ad2101114010483236393b73222652620f603e03d01436e1731701550706c90603fd6ca2442052746c816b1656c54001871af61e18c18f1921956b80002111430b009a0901380420103f613c,
0x11380f001013c6cd6cc5126cb1af1b261e18f1956b80002111430b009a6c757923b26355240532203303e0f623d6c10143491550600c51af1b218f5126cc6cb6b819561e00023f2111430b009a3b43233b73220f601415506013c010530205274,
0x120304d15116804251201627566416605c39b0491381fe3996b70100282711931361f75b741d3b12020e30630120780720020700061450c33c10142241520746ce6b80c51b21b561e18f0001430b009a6c16bd03e2636c757925904957a405322,
0x104105c13616c0102ed2761386ac0426d056c2d157640964d61e1920f74062481950c50ca3190662ca2c84f016d03524718c24d23a0332381af1b217a10c6cf0002121cd0b009a08e00a0f20f001301015113900018c06f05b03b0f2013572576,
0x12380f71544062480352471950c50ca3196cf18c1af0002120b009a03910d25600c2ed5be2ef0670001cb1b11530f10900830472cb16102201656d1696d12c82ca4f017d17a1b210c24d23a0332381af16d0352476cf18c0002120b009a08e26f,
0x11b11530f50f10900830476d36b120326f04d0412731365c867d1b261e19210c23a0332384062480352471950c50ca3196cf18c1af0001cd0b009a09004113626f67d6b11696d36ac15e0156d015c14a53f15a5126d22ae1b261e19210c23a033,
0x11cd1cc0f107805b6ac6d00001cc0f106f05b03b2cb16102201656d1690001ce1531230c708104753f0f815c00a01553d15e6d62051696d515a1b210c23a0332380f71544062480352471950c50ca3196cf18c1af0000b009a0902040296d3000,
0x12722ed04d6da2d140964d6d82c82ca4f017d17a0665126d76d40f740624816d23a0ca03503331924d24710c2386cf19519218c0c51af1b261e0000b009a04126f13605c01027613800022718a18305b69614a0f36d91600292732040f7000211,
0x118910b0c70b008f08404703b0396ad5ef04748a3e73e026421f07f07c2454001d55780365322d55213190c516316c1651b31fb06617d3112580491661b21af00023d2161cd1a318313b0f10b008e08404716002969614d14a0f36d00426db16c,
0x118910b0c70b008f08404703b03903e33218e66001a2f93e75b819642906024834904624916e6dd0ca0060c358413b0145760101546d013953e04239c2721670c56dc1651b348461e16c3111af64d2580491661b25120f50f20f800a0001cd1ca,
0x11cd18910b0c70b008f08404703b03e33218e66001a2f93e75b819642906024834904624916e6dd0ca0c70060c353e0143946da42f16057614a0296d920404d6de0f80f500a0c56dc1651b348461e16c0663111af64d2580491661b25120001cd,
0x11661b200023d22d2111cd1a31831410f10b008e0840770396ad33240803e18e01a2f93e719640d06024834904624916e0c56dc1651b31fb00023d22d2111cd1b41a318314113c0b008e07703904242d6d00f36df61e64d2580491661b2512000,
0x16e26e313b0f00100fa0f70f40f16e064d3110c51af2580491661b248461e16c5120001cd18910b0c70b008f08404728a4060600ca28c00023d1a407701f3326ad18d0473e703526407c2454005780365325213196e10c51af16c1651b31fb049,
0x10b00900840770390381fd3eb66e66d19606028a24816c1650491661b200023d2111cd1a01830c90b30b009008407703917a6e45126e52580491661b21630001cd1890c70b008f08403b2541d703902210f1090001611530c70480f2013572576,
0x166c52d18d0356c23192490466e71af6dc16c1650491661b26e30c500023d2111cd1830c90b30b00900840770393e066e66c52d18d0356c23192490466e70c70060c353f0140f80f51af6dc16c1650491661b26e30c500023d2111cd1830e70c9,
0x16640f20f542700a48461e16c0001cd1890c90b009008403b03941a69e6a227519118e3eb01a66d19606028a0c35c95c80060c76e913b0f06640100f70f40f10c51af6dc1650491661b248461e16c0001cd1890c90b009008404603c1f766e332,
0x11891440b009008403c01a19618e0606a228a5c80c70366e910a13b0f000c6640106ea0f70f16ec0c56dc3112580491661b21af48461e16c0001cd1890c90b009008404704242d6d053d0f36eb61e0001cd1890c90b009008403b6e8156342014,
0x10846633325b866d1960460c70606e30061560c30143496640f542700a0c56dc1650491b20001cd1b51a11891830b009003b03966e6a21f718e33201a04666d1966e306013b0f03496640100f70f10c56dc1650491661b248461e16c0001cd1a1,
0x11fd20322205c04d6db1502762736f06e50c51af1b561e16316c1651b31fb2580491661b20001cd0c70b008404242d6d053d0f36ef6ee23d03323b03603910a25400c2cb1086ed6e648461e16c3116e51632580491661b21af0001cd1890c70b0,
0x14185bf17d6ad0e621e03102f2022295f402803426f1fd24222205c04d6db1502762730c561e16c1651b31fb0491661b21d31d724003b1d66f11630001cd18a0b00843136816b518717851259e4180095bf0ed6ad0e621e06302f2025f402826f,
0x119413b01a65b0101931360c561e6dc0002271cc1b41860f50f20b008e6396ad21e3e96e313b0480102100f70f111202d6ec6ed17b0c51af1b31fb0491661b21d01d703b1d66f11634846f261e16c0001cd0b00900843176816b518717817b512,
0x133c3190f60702490144063496e30c51af1b51651d202d17a1d022128a15506019601a1910416f406a00106b06604d24240903422903117d1d324003b1d66f11635126f30491661b24846f261e16c6dc00023d1cd0b0084077322405527157060,
0x10e96f70e802f21f03e68706f3760060c51b51d61d202d17a1d018d0001731531150c80b009c08e0234f02ca1725f801716d6f617a18d1740001a51721410c809c08e1134f94fa0350001a517213d1390c808e2025670631450783c1002224074,
0x121f6f603e24868704634328b6f50ca0c46f818d35401a2211910416f406a04d00140924206b0342291d203102d17d17a0665126f34846f224003b1d61d31d06f125804916c1661631af1b21b561e6dc0001cd0b00840790630020ed0740093f7,
0x118d21f1740001a61720c80b009c08e08316a5630161fb1654161f70c50001a91851171160b008300901616a1655634161f720166502f0631520e80ee0143571560603490c51af1b51961930e91183e70001a61a11170b009c0830770e802f357,
0x12640001cd1720c80b009c08e26f04105c48447a1675bb40216b3225171b261e17a19619300023c2111cd15d15514313a0cb0b009c08e0770393650ed1b40090490e825802f6f86fb06f0060c46fa24903516d0171181153e70e90c51b2190193,
0x13c52800472640001cd1a517213a0b009c08e0240121450723c100222407400021206700b0121450723c10022240746fd0f60143715fd23b2381460c70c407000c0333c537610b2372806f76f60476fc1d202d1d61d01071af6dc6f917a19618d,
0x10357006ff0c70c40700c51af1b261e6dc6f906619618d6fe1463c52800472640001cd1a51720b009c08e02447b48447a16704d1685314054023220f624c0140360603b531928b23d2490462482451af61e19618d6fe0eb0c40c70ca6ff070146,
0x12111cd1a51721410c70b008e0783b510a1b400c04910e23a25864d42f27304d1670165fd5ff0603490141af1b261e6dc6f906619618d6fe0c30c90067010c50002111cd1a51720b009c08e0772ed2732d142f4095ff06064d34955524924636f,
0x11d82ed6da40964d23a03323e04628a7037021af1b261e6f96fe0c90060c570437670118d0002111cd1a51720b009c08e16d36f5f80001a517214109c08e04803610a23800c03310e23a64d6da04d1670165fd5ff0c51af1b261e6dc6f900023b,
0x10141527057040c90c33760067010c51af18d6fe0001cd1a51720b009c08e2cb0222541d80392ed23a03323e04625928a0495ff16501616704d6d95764090c51af1b261e6dc6f90002121cd1a51a11720f10c70b008e04703b2542cb039022256,
0x11cd1390b009c08e0781b40495552580c51b20001541411390b00470790630020ed0740093f70e802f6fb06f0060c46fa24903516d0171181153e70e970717421f0c51b56f919318d0001cd1720b009c08e03610a23800c03310e23a64d7060f7,
0x164d2ca23a4f003324d23803624570a5f83760f70c41af1b261e6f906617a18d17326303e7081900002121cd0b009c08e0782ed6d92d15764092c864d7094f01720174f916e0351b261e6f906617a0f75f83760c418d17326303e708190000212,
0x15173190351612490163496c70605521560f60c51af6f919618d26303e70819070c00022d1cd1a30b009c08e07707620206341d0780020700060c301470b1453c12241520740c51b521e03e7081900002121cd0b009c08e2ed6d92d15764092c8,
0x109c08e07732270d0f601470e0ca70c0001cd0b009c08e0770242c84f02d11722ed4090176d964d4f916e0f370903500a2480f104601028b13b5f80603711550f51b261e6f906617a19618d17326303e7081900c70ca0001cd0b009c08e074024,
0x11af1b261e6f906617a19618d17326303e7081900001cd0b009c08e0772c82d14f02ed1726d940901764d4f916e7090351b26f906617a5f837618d17326303e7081900f300a0f101013b0603490c919661e0f50140c300670f0c50001cd1390b0,
0x14092d164d2c82ca23a4f003324d2381af1b261e6f906617a70c5f83760c471118d17326303e7081900001cd1440b009c08e2ed6d94092d164d2c82ca23a4f003324d2380362457100f300a0f101013b0600f53490145f80c90c337600670f0c5,
0x11af1b500023e17316f15d1390ca0b008e0850236d95766da0f70001cd1cc0f108e07805b2f46da08508164d4f933b3467090356035f92450367125f83760c471170c26317303e70818d1900c51b261e6f917717a1860001cd0b009c08e2ed6da,
0x108007802f6fb0e81183573e71af1b513601013b61e00023e1a61170b008300916f6f60170223577155a51af1b517403e00023e17316f15d1390cb0b008e0850236fb3542656dc0001851741170b00830097093762cb16f36f0173571745a503e,
0x11af1b261e6f918e19119401a7136dc0001cd0b008e07824c53370964d4fa1137172c906d00106871404d16716106617d18636f18b11804771826403e71622204119113601013b06015719461e06f0060c40c56f918e01a7136dc0001cd0b008e,
0x118e19401a7136dc13c1390f300a0f501415671a0f101013b61e00023e1cd1a51720b008e70964d24c4fa53311318636f18b01a7136dc1180472640001cd1a51720f20b008e0860165ff71971803e71622204113601006f13b0060600c41570c5,
0x104113615201001413b15661e6f918e19101a7136dc71a00023e1cd0b008e0e66657163542656dc0002111851741170b008364d6f656837116f0c701771771b2c906d0010686ac04d16716126501604736f5ff2641740c51af1b26f906617d18b,
0x159e4053f73221b571a0f033204711871f27104113501013c06071e19461e19101a6dc7136f92640002111cd1720b008e16a01605c5ff4263e70c51af1b21b518e19401a6dc1740002271720b009b08e08304d1186657183e70e971c03e71d222,
0x10061fc1450c30493c10145272241520740c51b26f971a27104113501013c06071e19461e19101a7136dc7210002121cd0b008e57727220304d1680163a95277200c56f971a27104113501013c06071e19461e19101a7136dc0001cd1720b008e,
0x171a19419118e18b01a7130661b261e6dc6f90001cd0b008e02f59e1f83f760f6c71b21b513822327104113519172140532271a0f001013c06071e19401a7136dc61e7220001cd0b008e08257720327504d05c1681fe0160283991f741d002070,
0x100a6ac0f11390f501001413b15600023e1cc0f107705b31768167f41826503e18e18b17b1781870001710c90b00980900814172cd6e559c1d31fe3d405c04d2ce16a1672d101672340940532272226503e3e67212710411350f001013c06071e,
0x12455d703610c6b36d323a6683711782ef1680671b404916518d00023f1cd1b11a50f109c0900830820745173190350f62490143491556e306072618d19601a7253166da16804d1671610c51af61e6dc17e5127240002111cd1710f10b00800f3,
0x13760c466772818d01a18e03e71d13613c0101386c73f70ee0632722011f855b2ef5be04d60f1621680167271b21b561e6dc6f906717e17b17815a5127240002272111cd1710f10b023a6d303310c2381af1b26f95127240001cd1cb1440f10b0,
0x11b21b561e6dc6f915a1013c21815127240002271cd1710b051931924926334903e06019019601a7253166e316134801669627316815c04d01553d20315e72a0c51af61e6dc6f917e15a5127240002272111cd1710b03e15d700c24510a036729,
0x16dc15200023f2252121851710b00770603493572490470350c40ea5b600600906f0e30026ff0ee07948337906320113660f5b50100166db13816704204d42d6d06d915e0fa01505d15c14a10553f00b2261451003c12ae22415207472b0c51af,
0x15be27216724220304d1b261e6dc6f917e15a1875127242772711ff72c0001cd1cb1710b03e15d700c24510a03637618d01a26318e03e3546b906f0060c56dc17b1780001b31851711430c70b009004502301a19019403e06021e1563f40140c5,
0x16e326334803e34242719019653d01a7277253df31614f16716104201627316872f27772c0c51af61e6dc6f917e5127240001cd1710b00281f81f771d35403e6aa24804628b0601550f566772d0ca0c472e01055b6ca13816216b16547a016729,
0x11670166f95127240001cd18b1430b00810772703eb6ca1967315170f372642d61e18773016a31616117e66451272404227304d1670166f90001cd18b1430f10b008107703524952d34928a0600c56dc00023f23d1390b0077519319249349060,
0x104d1670166f90001cd0b008107772634800023e1cc09007705b1353eb01024819613c0460606e361e73016a3161610166f917e5127243490c500023d1cd1a10b00810772703eb6ca19673151734853d73261e18773016a31616117e66427304d,
0x17371b206f0060c40c513601067251272461e0001cd1a60b00786ac13953d0f301042767273627304d16701661e6f95127240001cd0b00811963eb7315170f04840102771397333192497346e37356640c51af61e73016a31616117e512724273,
0x104d16873773a0001cd13a0b037652d0362482457397380c41571b26dc6f951272473024272920304d1687370001cd0b00786b323a3de66a1781680001b11a51721431391330900830820e802f0096fb0ed1183653e70e96f921f7301b4049165,
0x115621f73a1483c527e73973b72920324204d1687377305127246f91b200023e1cd0b004126f1355506670596ff1463c52801530700470143763e737119319616f11503601a01724518b16d6dc15a5127241742647301b40491651b2272729203,
0x10f014f22305c27104119101a1966dc13527504213801013c61e27473d0002401a61390b009007766541666433213813501019613c73173c1183e70e973973b73a72924220304d1681657377305127246f90c51b261e0001cd0b0152363014718,
0x173f1183e72630e961e6dc16973d0001a61390b007700207041d0061f71fc0c33a93990490145271520746cc73e2710413a419113b13813501a01019613c0c51b261e6dc73d1483c527e0002401a61390b00776813ef67f2f61870e92631183e7,
0x117e0675127411720171b261e16920524473d7403431af28b16e03518d00023e1390b009c0850776d82c87094f04f95f817d17a1b273d17201716e03518d0001a51411390b009c08e08522135404103e22221f71866513615201001413b156731,
0x117817b17e06724473d7400f300a0f10f501415634318d1af28b03e17374201a19135422113601013b61e6dc00023e1821390b00900773de10c6af2f21b216973d1780001cb1a51721531390b009006f0376d67096ab55b2400342ef73534817b,
0x11390b008e06003721e03e35352e0002311a518517316b1431390997096d85fd5ff6f617d51274403e17374234318d35401a2211911af1b26dc73d74034928b0c513601013b61e00023e1821390b00775d73e110c70974355b2400342ef735348,
0x11390b007701716f1136f64fa6d85fd5ff74717d0c51af1b26dc73d17400023b1a51731721390b008e06003701a74218e1736dc00023e1701390b007703e17336f56870917124c7462381b403304923a2580c51af1b26dc1361860001a5173154,
0x10002121390b007711804742626417400024d2261a517216f09b00c3e15e73de23855b03325523a7432ef5be73534817817b17e06751274903e74871d2220417450f300a0f11360f515234901001428b13b1560c51af1b261e16973d74000023e,
0x127504104219118e13813501a01019613c73174a7401b561e6dc27473d0001390b007700207041d0061f71fc1450c33990493c10145272241520740c51b23a474b05c27104119113527504213801013c61e27473d18e01a6dc19673174a7401b5,
0x103123f22703406c00106802915f16201532c32a32310b3b73220360f63190142491550460606e30c51af27420524473d24524819626303e19001a18b74d6dc06717e15a00023d2111710b009007767f2cd18751d6cc74c2653e603e74b05c271,
0x128b17d17a6cc51274f1af1b261e73d16d24524818d26321e03e19001a18b74d6dc0002111710b00776d623a10c03303623e34304634828b74e1af1b261e16920573d24524818d01a18b74d6dc0002111710b009007700c3ea1070221d81d403b,
0x118d01a18b6dc24574d1af0000b008e0770230060c30700146ff15200021207706701f20206341d0780020700061450c33c101422415207475021e03e0c51b519001a18b74d6dc0001710b00776d82c86f84f023a24d0335f803623e0ca343046,
0x101717416d74d2647510c573d61e0000b00770476d653d51275323a03310c2380363765c60c51af1b261e16920573d24524818d01a18b74d6dc0000b00770236d86f75ff17d1b273d3e711501717475116d3490c90060c510c23a033238036376,
0x116d74d0c561e6dc27420524473d0000b007737d3111690363192491af2031d403122703406c00106802915f01532a3233223b70f60142743b523d0c724519618d01a18b6dc15a20506724417e6cc28b0460ca7542487521463c52800473e7115,
0x10671b220524473d0f71547561071d01d30000c80b00900223ea1097551d403122703406c00106802915f01532a3233b73220f615a17e0670146cc0603b528b23d0460ca0c77547521463c52800473e711501726417475118d19601a24824518b,
0x173d06f0060c40c506015775600023b1850b009808e04874671871622204106019128a24801a52d18d34324c1af6dc16973d15706f0c90060c47560c50002311851431420b00f800a53f53d15c02901506934700124206b03422817d03115a17e,
0x10000b009804806019413b01a01019313661e6dc1577560001860b075919401a75a2450367586dc10c1865127570001850c80b00486fc36f03e1734f903518d19016973d5127570001390c80b009c0485fd03e71871622204119118e1af6dc169,
0x175d6dc0c475610c00023b0b00485d73e117817b10c0001a51390c709c09004821f03e71826316973d06f0060c47560c500023e1a61730b03de3e103e17817b71871651222275906004119419118e18b16973d15706f0060c47560c510c75b75c,
0x123a41103323e04628a76037618d19001a75d75b1af1b56dc16973d06f0c90060c47560c575c0000b004803e68736f51275f10919024503610c0001a515d1531410c709c04803e1735fd74151275f75e0601af15775b75c19024503637618d01a,
0x115e15c6d653f15a1b216920573d1547567620002291530b00900790630020ed0740093f70e802f6fb21f11803e3e72630e91b516973d06f0060c47560c575c0001a61730b00790630020ed0740093f70e802f6fb21f11803e3e72630e9761254,
0x103a5126f775737618d0c47567631900001720c80b009c6f751276576476319076637618d0c47560002291720b009c03623824503370923a1af7620001541410b010802200c1d81102eb2c86d817d17a5127641b273d7620002291530c70b0015,
0x12456d87416f817d17a1b273d76276376637618d0c475617321e03e76a1900000b009c08e10802200c1d81102eb2c86d817d17a51276976800a0f87671b273d0f776276637618d0c47560001720b009c53d6d61b216920573d7620001530b0090,
0x11b21af0c50000b05e723800c03310e23a6d65401781af1b261e20576218b13571806019415703e71622204119175c06f0060c47560c516973d18e01a76c6dc0000b009000a0f876976451276b76637618d0c40f77560000b009c24d4f00362c8,
0x125876e00023e1b11a31711540f109b08e66540e0e61f701e76e0002111a916f1160b301f7666d824c4fa53311371716156d0165ff18617d51276d11804726403e71871622206004119419118e18b01a76c76275c06f0060c415775616973d6dc,
0x13b713c3cf52f2740f60140002232111ce1b318315108e07707305d04700207506e0590061540c400021107802100b2ce2d160f52f1fd2221f827113657b02f35476f15226522001403e0c418e6210c801a04619528b13b15606623a01e1b4049,
0x167827127713860f16b47801616704d7737716ff0795291fd0e30283b11f802f1861661fc0c61b601e1b404925876e00023d1cb1b11a516b15414313911911508f08e67813454b5306cc27418600023d2232111ce1a516b14313911508f08e077,
0x105b6db39b39927104119252d13a6210600c415725823a1f722176e00023d1ce15413e1160786db39b39927104119213a52d0601575ae4f50c876f1f721e22100023d2111b31a913e1160f10b308e06b0360591533730141550600f113c010134,
0x123a1fc0c61b601e1b404925877024a52e34618620414d76e0001b11a517416b15414313e1390f40f10c708f08e1925b60417770f40130f20ef5727762581f722115200023d2121ce15413e11606f02113839b3990102711360001ce1b31860eb,
0x108f08e06705b03537801206e0730067710c40141530593730c61b600022521118b1540b208e07306703b0356db27139c5b71920f201a5726ff1946570c40705980061675ae04d7781003c12ae2247753b10094720e61f77740ea04726522017a,
0x134618676e0001b11a516b15414313e1390f40f10c708f08e0120733786ff07400024f2120670353cc3ce77a1550600f113c01013847a27705c16b16757904d2591b601e1b404925817303e76e00023d2231cd1cb1b11851731711541430f109a,
0x108e77b26f13416867857921e74603e3b00e822322025904925852e18600023d1cd1b11a516b15414313911a0f108f08e37801206e0730067710c46cc77c77b26f1346783b00e822377401a21e18e03e7792040c61b601e1b404925877024a52e,
0x177f77e14e20502977d7700660c61b601e1b404925834652e18624a76e0001b11a516b15414313e1390f10c708f08e2d12ce0001cd1b11540f108100316857977401a21e18e25904925834618677e00023d1cd1b11a517016b1541431390f108f,
0x106627301616816676e00023d1cc1b61b31190f209b08e4053220002110f208e07703906019413c01a0101921351370410422712773992211f700023d1b318911609b0805720f20c40130065765ae7750094720e61f77741687800ea04726503e,
0x106806600023d2111cc0f208e07776f26535403e54b1515111520140c418e6210c801a04619528b13b15676e00023e2231a317112f0f20b309b08f06015513c01465b0f67837716ff0795290e30283b11f802f7821fc0c61b601e1b406a001068,
0x11b601e1b404925824a76e0002111ce1cb1b11a516b15414313e13908f08e07837801206e0730067710c478677c3b00e878478516a01616825823a1660c61b601e1b476e0001cc1b61a31711540f209b08f08e06015513c01465b0f678306a001,
0x104776f77426522003e18e01a6692760421376cc23a1b634652e1862745730060c601e1b404925876e00023d2111ce1cb1b11a51a316b15414313908f08e07706f01f0e80097740ea7760470ec28b48306304606e0730796210067710c423a0c6,
0x123d2121ce15413e11609b02176f02f2655fa1f803e01602818e16a1fd01a36278519528b7890f31550c27833cf78823a10d1b41661fc14c04d78724a52e34618604925820378103524624c03610a10700c10e0002111b11a515414313908f08e,
0x104925876e0001b11a515414313908f08e04777478b0c634678c52e1861b601e1b404925876e00023d2121ce1cb1b11a516b15414313e13908f08e77c3b00e800024f21217111a1925b60410f17773a41377820421507782211f7258274152000,
0x115113c12e11808e0470204311f841d3ce21e2646810474831453c12241fc1b601e1b424903524776e0002121b61a517316b14413912e0850076210c404601428b15678d15278a04d78720378124a52e34603524c24603618623a10a10700c10e,
0x115114413912e08e04d0470203b73cf2740f604d0141677715b30730c228c0462490c80002111cb1b315113c08e06c04702102077204d5371677715b30793635291fd4310282221f81fc0c601e1b40c228c0462490c876e0002111cb1b61b316b,
0x10631f80791730ea43100267f0473634837910c61b601e1b406e24908537a16676e0002111cb1b61b31a517316c15113c12e08e0470200090e30ea0123d779137837579078f5331860c61b601e1b406e2f916e03524776e0001cb1b61b31a516b,
0x14831453c12241fc1b601e1b476e0002332121b61a51a117316c12e0074311f841d3ce21e17326467f0474831453c122479308537a7921661fc1b601e1b406e2492f916e03524776e0001cb1b61b31a515114413912e08e04d0470200090ec375,
0x177107379679508537a1660c601e1b476e0001cc1b61b31a51a117316c15112e0f208e0730470070090ec3750631f80791730ea43100267f0473634831b601e1b479576e0002331b61a51a117316c12e06b0074311f841d3ce21e17326467f047,
0x107507937705977115479878f5337972d22412ce1687942f95b224924616e0c206e03503353924723878e06617718623a10d11000c10e0c61b601e1b404925876e0001b11a515413908f08e0471560147860002111cc0f208e077073156014786,
0x10160661660492580001cd1b11a317115409b08f08e08176f21e0002111a91160b301f2412ce2d21680001cc1b11540f10030093750ea3b10470ec4830630730791fc1b601e1b476e0001b61a517308500c0070093750ea1f80ec047431063483,
0x106b77713a04164e19216e01a01718b16d79e23603362124a23e0ca28c17519025823a1691f721e22176e0001ce1a417415411618751267f37a2cd07c41103640824616e03517526550576e0001b317416f13f13d13913108304d7871672d12ce,
0x102476f4f521e0002111a91160b307706b66540778b77600603528b0c924904662119026523a0e679f76e0001ce1741541391160234064f56215726571571500603a413a0ef39977727113604119519225823a76e0001ce1a31811541190eb09a,
0x10094720e57a001a7a479f2210e61f71902200001ce1741541161350410107777a313c0601560141527a24721b601e0c70c47a119418b2202652582741f722179f76e0001ce17415411609815004265713725823a0001a318b1541190eb06b05c,
0x157415764e28b2497a66211b10c701e1b619023a22215039b3990ef13a10a00c6437776900491fc1692581ff0281f802f7a522010e76e0002501ce1741540eb01a18e19579e06024a28c04642e19013a0001b31a119f18317413f13108305c0ed,
0x125823a1691f802f7a52200001ce1741540eb23e7a604628b7a862123a22215039b3990ef13a10a00c6437776900491fc1692581ff0281f802f7a522010e4727a776e0001ce1741540eb0234f540657215706000023d23b19f06f06b037023572,
0x122026525825576e0001ce1741545bc3423b70f601415528a6cc06019513c35401054b7ab22202f22027476e0002232111ce1a51741150b207705d13854b04204113713400022318b18305c6570ca7a94727a715077739b6903990491ff1fc028,
0x115411809b09008004821041902d3f51d011210c02237d1d81d403b03123f22703406c00106866b18715a17b17e0672726cc04213b1387ac7ab7716ff1170e30470c60093e501e2020ee0791b754f5291fd7aa22221f0e702f7a5244169274190,
0x113c00023d22521118b1871540f10b207706706005d0350c20067980ca40979d5127ae30316804d03b16716125521f0002111cd1b115411809b08007702164211266f37d31617e1662590492581d822730316804d16703b16125576e0001cd1b1,
0x157b1b60c62202650002111740eb0b20770107ab7b019535427220327127704d13860f16b1684780167af7716ff0e30c654f00901e1662221f80e70ee0791b704902f5291fd1fa1f71902202587ad76e0001741540ec15a51266777a1550600f1,
0x126576e0001cd17413f13d1310f109867f1872cd51203650624664e18e28c42301a0463491950c94060067b32360336211b10c701e7b217519026523a7ad7b176e0002111741540f10770784724074f50002111740eb0770205384f57a2472573,
0x122013800023f1b219f18a17409a02f22169004116c1366db01013a64e19218c01a7b523604903324a1b41b104601e0c90c619022025813820304d2737ad1576210c423a76e00018a17415407802267f1872cd51203650624603519418e18b175,
0x118a17415423e7b504610a28b00c5865a952d01a19025810e7ad00023f19f1741540f10990207b552d01a7b72360490331b41b119025820304d2737ad1576210c423a76e00018a1741540b407802f22169004116c1366db01013a64e19218c190,
0x102f2213cc0411360101b613a01e0607b81572201382767ba19219576e00018a17415409a07822104102f1363b10101fc13a04964e7b719218c7b90ec0631b601e7b80790067717b66210c41577b419022025823a13820304d2737ad76e000211,
0x11741540787b90066217b60c41577bd19401a7bc7ba20304d15013827319023a7ad76e00018a17415413c0600101560ef01457215200023b21207706f05d02f1f82210280411ff1366db0100ef5727bb1922207b11381507ba00018a17415409a,
0x10426d01902202582557ad7be00023d22918517415411806f05b04103b1775122e839e1102cd14c00c0367b507c41123640850503318e23e52d01a42304624616e19528b64e06017519026525810e7ad7be1576210c423a53e15476e00023b229,
0x10f71540002121741540781d639803b17a16351269042739904914d14a0f31ff1fc7c00281f802f2210412202582557ad7b17be0f753e15413a19219501a1947bf19000022918517415407816303b69023f04956c78406651204d39e42d27214f,
0x116b16801616303b00c1d610739c0f200a0f03990102711367c153e25825510e7ad7b17be0f715417a51200022917415408f07805b48700c1d610739c0f200a17a0f051239901067d2711367c119501a13a1947bf53e2ae19025810e7ad7b17be,
0x123a1530750597c215476e00023d17415407816369003b04902f23f78404d22156c42d2720410421366d00100f30f000a0f87c30665122202582557ad7be0f713a19201a19406015719000023d17415408f07814a3a86d015104226f27205c04d,
0x176e00017415408f03a1775b251211053d00c00a4114087b50f824616e2367bf03550503319418e18b23e52d01a04619528b7c56210f70c415719026525823a10e7ad76e00017415407842d04253d1395c542767d7c413a0607ad7be1576210c4,
0x178424316806d04d0012030681902202582557ad0665121560141527c87c60001741540f208f7837b47c65127c700021117415408f22104135419513648465f78665b5281681b414e04d01e2db20315e7b27b40f51520140f67ad7b17be7c6512,
0x12cd24667f64e18e28c01a0464231952360c913a4060330065c66211b10c701e53d7b37b27b46641877ca7c67be7b17ad23a17519026576e0001741540131510f204257242d5767c97c85127ad7be7c600017415408f16301603b16423f049034,
0x10b40776431f831302f36276f7cc2cd67f41827718e18b0c254101a01473519528b1561751902202657cb1781873df14c42727304d20353d00023e1cd1740f209024664e03628c23604669b6a519026513a0001cd1a117416f1430b409005c036,
0x120353d76e0001cd1740f20905c141931317111401717369b7cf23762123c7ce1b10c71752657cb17818776e00023d2111cd1740b40900810770171731716a22cd2480001cd1a01440b40900892000637b35744060c71b776e00023d21119f174,
0x123810d03923b0331b07cb76e00021117416b12d0f20b20900775bb1092103133301173f523910d04766f0393f725916621f3160ee04902f1615292001fa1f74787b21b61b301e7d07cd3224273df27316804d1751902202657cb17e17818714c,
0x109017301767f17117526500023317416c0f853f00a1540f753d15c01515e15a0000f209007822653f3c12ae2240002120e709010934400c1ad2101113303f722221f0ee02f36e5292001f75737b217522017818714c2052445412747d11b30c6,
0x17d115c06c01500115e0681757cb06717e17b17815a4197d82657d518776e0001740f20902630474181170001a904c37e41150576e0001c91b31411311210c90830392592390497d21fa7b21b37cb7d51877d315c01515e15a7d40001740f20b2,
0x17cb76e0002111740b409007704813c0100607ab28a2227ce02f3601f722054b00022321118b17416b1431400ec0b407705d00d02d1d021002204810931326203d24b0362372cd62124823c7ce0c701e7d63487d47d31d4031227034541244274,
0x10355860c824a0066581560c376e00013913009b07602301056564305c65f7b37da66b15a7d907d01d1ad1781fb2745821b42270311d402210917e03623703323910c16a0161655051b103910f1636e51d002d2100481124197d82657d518717b,
0x12657d518717b10917e76e0001740b40900482220415b919136001a54b19513b1d702210903610c00023e22318b16b1411311250ed0c709b08104800d1520147db7dc24503623710c0331b123903910f7cb0c71900001740b409007704818c01a,
0x10491b301e7df25703910f7cb76e0002231ce1741710ec09004803518c5b001a28a1940607de1577dd24516a0360162742371fb1655820335051b41b119010c23925403910f07d01d1ad1781636e57cb2270311d40221d002d2100481124197d8,
0x11b623e5051b301e7df03910f7cb19276e0001ce17409a09004822102f0411f87770287e07ab2201fc0491b301e7df25703910f7cb18f19227476e0002231ce17409a09004866b7ac7716ff0e33e53b10ee07902f5291f722015a7d90c61b61fc,
0x102826f1fd2201b61fc0491b301e7df25703910f19216704d7e22430342270311d402210917e2416e51d002d2100481124197d82657d518717b7cb76e00023d22417409a09004865767677704147226f1fd7e114d0292052201013c21817d91b0,
0x127705c7e316b2721675ba04d7e219222015a7d92542430342270311d402210917e2416e51d002d2100481124197d82657d518717b0c61b61fc0491b301e7df25703910f7cb76e00023d17409a0900486db6406647a267d02f2711361f8041472,
0x10481124197d82657d518717b7cb1b301e7df19113c15706019401a7e419076e00023d1cd1740900487b27bd1f715013835447a27119401a1900002281cd1740b209907f0777710796675291550280603cc1f813c02f0102211380417ab47a271,
0x104804127113505c7bd1fe7b202800023b2231811740ef0eb0b207706f1387bd3a47b216a1fd00023b2241ce1811740b207706f05f0f60144101527b21fd05c7e516b2721675ba04d25403910f2430342270311d402210917e2416e51d002d210,
0x119528b13b1567e923e5051b01b301e7df03910f2202657cb76e0001740900486430102711360001860ed05d04821f02f7e01f77e87e714d0292057e615713c06019419101a7e41902207d91fc0491b301e7df25703910f7cb76e00023d174090,
0x114a7d30002121891811530f109006d05f0471fa0497b21b301e7ce76e00023d2111b519f17407724a03504624623c0363132cd18b01a19528b1751907cb1782cf7eb4197d82657d518700023e1740903547ea1f802f79c1520140c46210c8046,
0x16d326f2211697ee3df1380102207cb7eb6ac15101314a7d37d900021217409006d05f05b1387ee0100f20ef6797ed25903923c23915713c3130602cd19419118b1757cb7d82651787d51877d97eb7ec0001740980906d61641693a43df14e013,
0x104703b0383132382395050391b325901e7ed7ce7f17cb7d82651787d51877eb7ec76e00019f1740900776d36906b602f26f2210411367f06ac15101310014a0f20ef3c17d36792242207cb7d97eb19201a7ef1900002121740900771f834a02f,
0x119f1740906906d37f402f2210411366d06d90100f30f02207cb7d97eb19201a7ef1900f713a0601577ec00017409007803a0426db42d16c16900018b1830f108406f05b6db39e16c1696d36d914a53e53f0f80f20002151b11831530f109005b,
0x11642577cb06617d1d202d20f17a5127f70001b21ac17414312d0f10472cd31324823c7f67eb7d51871781757cb7d826500017409002f22169004127139b1694277b71647f300a7f513a0601540f71577f22207cb7d97eb7ec19201a7ef190000,
0x11431210cb0730106691501387e547a0701b31b601e0c776e0002282252111cd1a317412f07f07705f02404d7842031902205127f700023d1cd1b61b31740f22d51691637cb06617d5127f700017414312d0f10cb0841690162d5162256507039,
0x116927400023b1ce1b50ed0eb09b08105d2d12d57cb06617d5127f70001cd17414312d0f10cb0811fd05c7fb7b257727216716b04d4043d47fa0491b323b6a901e0330c76580061560c301428c15713c7cb5127f70c823c76e0002401cd1a0174,
0x12657cb5127f70c823c28a76e0001ce1a01740b37bd1501387ff13c02f0603b11560e30146ff15219022000024f23b2121ce1b31740ef07700b3a478222100023d1ce1b318911609b05f19506001a13c19101004113722261956365f54b16a016,
0x11431210f20cb13c0100607ab19522235402f1f77fe1fb54b04916a16465d0167dc5106211b41b10c78011692741751902205127f724828a76e0001ce1a01741410110e97ac3b11fd02f7b279c5308000c40701fc6210491b61b01b36a901e220,
0x124b0362cd17524831123c7cb76e0001a017416b0810473877fc15252827548405c7f72732700002271cd1cc1a01841741431210f50cb07905d01065c1360001cc1860f208f08105d0471527867fc1570605127f728a04d20300023d1cd1a0174,
0x157713c5127f71b00c40002402251cd1a31871740f10b207f0240c40146211521b076f01e1b465f8050411f719118e35401a80406a19513b15604d00180320315e0687fd1902650660c81d30221d202d20f2cf17a5127f710800c10a80208203d,
0x12202657cb7f719576e00023e2111cd17413912d0cb0b301f1fd7b205c1527e50141951560608070c46211b001e27216720323e1b104d51016b16880680208203d24b0362cd1755127f724828a31123c7cb76e0001a017416b04705c1fd7fb7b2,
0x106842a5101b41b18090660c824880231123c7cb00d1130171711757d82651d202d20f2e80857d580817717a5127f713b19101a19519076e00023e2111a01740477857fd1fd60f02823e27121f1f81fc53903335402f0491b01b379c6a901e190,
0x135438780427306a04d00120306842a5101b41b101e1b06210c415701415280a19101a19513b1561900665127f72488020857d531123c7cb00d1130171718081757d826576e00023e1a017404765f4841f704135452880427306a04d00120315e,
0x180317080231123c7cb00d1130171711757d82651d30221d202d17a2df20f2e80857d51775127f726180828c06080b28a76e0001a01741430476530c37fc0141d202d20f17a5127f715728c76e0002401cd1ac1a017412107365f4841f7137041,
0x100024023d1cd17414404704d78620342a51023880d15280c15706080b1d30221d22df02d20f00d2e88021130850177d526117180831128a24823c1757cb7d826517717a5127f776e0001a01740476211b080701e27216716b5b404d7fd7f83d4,
0x117a5127f713c15724923d04628c80e80f76e00024023d1cd1740cb04742d5775767ed2590392542cb64d0227cb5127f780e15700024023d1cd1740cb0c704742d5775767ed25964d0392ca2396533197cb17a5127f71572490c904628c80e76e,
0x12597ce7ed1902207cb06680e20f02d17a5127f776e00023d21117416114313310d0770477ab01027722213805c02f4781fd1f77b257727216716b04d7fd3d41b67fa01e0491b15b003303525723948539510b26000c2ca1d61d3107810175220,
0x11510130f257242d57664d1d32270311d81d57cb17d5127f780e19200023f2121cd1740cc09a07705b04742d57757681264d1d32270311d81d21d581180f1577cb17d5127f700024023d1cd17404708564751f21f03602f3111f72397b203901e,
0x15127f71922ae1003c122400023f2121cd19f17416113713309a07705b2ed7f47b727315139c0132560f20395721612545762cb64d0221d32277cb17a5127f780e1922ae1003c122481400023f2121cd17412209a07705b0472ed7b77f46ac042,
0x181319076e00023d2121cd1740770470497fa2575b043a03548510b26000c2ca10764d40923f1757cb17a5127f780e18c01a19406081319076e00023d1cd1741340cb0472ed7f47b715139c0130f25725761d616720303b04d2402430347cb17a,
0x18172411d82207cb5127f713a19201a1940608131900f781876e00023d2121cd17416204702f2213cc0412716db0421510130f25721b657601e2722031b416b04d5823032438160348172290318158142207cb17d5127f780e13a19201a194060,
0x100120306881a0665127f700023f2121cd19f17416113309a07805b2ed7b77f40426d042d5767147cb5127f71920f700023f2121cd19f1741611330f109a07805b02f2213cc0412716db0426d01b657627201e7fa04d1b416b165243582303034,
0x12111cd19f1741611330f109a07805b2ed7b77f40426d07cb19200023f1cb19f1871741611330f109a06f05b03b81b81981880e13a01a19406081319081c00023d2121cd1740471d503181722717d5127f700023d1cd17413404703424306d04d,
0x11740b207f0775792382eb5052571b303901e2597ce7ed81f7cb13a01a1940601908200665127f776e00023f23d2111cd19f17416113303424306d04d0012030680001cd1330f200316002969615014d14a0f381e27204d7145127f70f700023f,
0x102f0411f81360280105295ad0730790067710c48220c616701e04d1fc1b41681655822d182182081d81c19201a13a1940608131902207cb0665127f780e76e00023d1cd1740475523224780f67b20145127f71550601b676e00023f23d2111cd,
0x100c5b02ca1d610756d6d81651757cb17a17d5127f780e76e0001ce1b417413b04722102f0416907770491690001ce1b51b31831190eb05b1fc0493b169002f2210410ec7770635290797711b60c61b316976e0002111ce1831190b207805b221,
0x119218f18c01a13a1941902207f782376e00023d23c17404741d0023770748241540001ce1831711191150ef0b207805b00b02f1f82210280411fc7778250001ce1b31831190eb05b8255291b71b476e0001ce1b31831190b405b48510b035260,
0x128c15713c06082a27482322080e76e00023d1740471358280100001ce1b31190eb05f05b6cc7ab80022220207954f02f5291fd1f72207f727416915706076e00023d23b1ce1b31740ec6ff6cc0e38293b120207902f5291f78281b601e827826,
0x10f208f05d5632221f70413541fb54b7d72cb16a1671d61d30166d81692747cb17d13b19151007c40816e26518e18b17524664e28c19401a1951905127f723e04628b82d80e76e0001ce17404701e7b27ce5721500421370ef82c82b826249046,
0x116c56348427513782f2221f70413542cb8042731d61d304d64d20359d82e51007c40824616e64e19419118e18b24a23e28c01a04619528b13b82d80e1751902657cb5127f776e00017404751115138704206a00106806651227300023f1cc187,
0x15127f710923925703910f8307cb04d20376e0002231cd1741390f205d5b080303519518c8317ea1fb10c10925403910f8307cb2278200665127f776e0002231cd1b41741390f205d2225630411f719135401a1900002231851740ed0997d71fb,
0x18300667cb4098345127f776e00023d2231cd18317405d78404952b23719503601a24518b83304d2031902205127f710c25425703910f8307cb76e0002231cd1740f205d0141520c48096210c81b004601e28b15623e1b1784049505832190220,
0x140425701e1b45822d517d10c10923903910f8300667cb4098345127f776e00023d2231cd17405d0797715298220283cc1f802f13c2210100417ab22054f7f91651fc16704d16827727105c16b4042570c601e1b45822d517d10c10923903910f,
0x16215051b01b376e0001a11520b20230c46217e504619528b8361b001e16723e1b405c04d50558216b1681652d540440983406617d5127f710c10923925703910f8307cb76e0002231cd17405d0601571947e501a19283519005c16b16704d168,
0x17fd1fb1655051b41b18090c215201483918b01a19528b1561907f710c10923903910f8307cb1fd26f83776e00023e1cd17405d04d82f2037fd1655051b101e8380c41577f710c10923903910f8307cb27583776e0001cd1a117407805d04623e,
0x11cd17405d04119213601a0101940ef0605725765777b21905127f700023d1871811740f10eb0b207705d27348464304d04116c2037ea0167fd1fb16510c10923903910f8307cb16a26f8370001cd1b417405d65e15104d0416435112037ea65f,
0x17717b247248747816704d1681b60c640401e7fa1b10495055127f710c10925425703910f8307cb0f013813b83d76e0001cd1b317404113619201001a13a19406015783c01e7fa1b104950583b83a27526f1fd83719025703910f8307cb76e000,
0x176e0001b417403518c5b001a28a19419010924503623752b25403910f7cb10c83076e00023c1b417418c01a0355865b08032452270368202377fd52b16583e13b83d1900665127f710c10923925403910f8307cb76e0001cd17440a0795ad363,
0x116a6407ab7b282815713c82b64e19022027401e24928b0468011b183f23e50584103910f8307cb76e00023b18317413c0100607ab1951928317ea65d8407dc2450360c716a23701e01652b1fb1b31651907f710c25403910f8307cb27416983f,
0x115713c84282b64e19401a84328b24904680101e23e1b150584183f03910f8307cb22019076e0001746ff6cc0e38293b107902f5291f782813a84219218f2207f71fc0492571b601e28b0468011b183f23e50584103910f8307cb76e00017409a,
0x105c56266a3de0472641785120002401a517214313913312f08d23c58603324723800023d14412f0982613e252e30118b17403e18e8440002311a514309804401716f1136f64fa18b17403e18e8440001a50c809808e7bd1351507ff02f7b2222,
0x17bd15004227415713701013c00024f24023b1ce14312f09805d0212572f439510e00c08184652e36f1868492da18b03e18e1692730422741378440002401ce1a514312f09805c2ef5410678485122730421370002401a518b17214313912f08d,
0x123f2773aa82014c0420661000f457615014d0f35123c15b57bd6792ae22415284c1183643e70e91571960c61b60ef13701013c76e00024023b1cd1b31a61721691430b205d0026655730002111a90770310210076650021183643e70e984a573,
0x151405c5612c81d21ac2570222fc39510e10826108100c84652e84536f18617a21f2da18b0eb04726403e18e8440002251a518714312f09808e0375715613de5e717817b18b21f0eb04726403e18e8440002241cd1a514312f09809039f487478,
0x128004726403e18e76e84400024f1a51830eb09808e07f06c5715623de5e71785120472640002401cd1a517214313912f08d05c27784e84951284f84d84b1370ef01027013513c1b00c61b630117403e18e18b84400024023b1b31841430b2098,
0x10413328503018471b60c61b013c15719606018b19117403e18e84400023d23b1b30b209884a82c85185263b04713c18b2641f70e63322233a927104119119603e18e84400024f2401b31a518314312f09853a47e8452710411916ff0731463c5,
0x108f08e07f07705f02048639840f15014d14a00a5724132ae0f60140c21003c12240002272121b318113b10b0eb08f08907f07706d05f03702039f14c40f57615051200a5726793a21000f63c10142ae22415284c1183643e78533a92710e61f7,
0x106882801000167706785622304113c1571183e71483c527e06e0660002401b31a618318113b12f0eb08e07f0204871d667b5246db8280100ef8551153e72ae1003c12244f517a43d0f60140c21483c527e2232710410001b31a618318113b0eb,
0x124940604662113c15719628c0601183e71483c527e76e00023d23b1b31a618117212f0eb07f02341347a8551506770ef7bd01013585743d17a13c1151183e706e4f51483c527e0f60140c215700024023b1b31a618113b12f0eb08e07f0205ad,
0x128c06003e50576e84400023d23b1b31a618116f1391310eb07f02304d78620342a16901651007c11576e00023d21114113913108e07f07704e31367f1871787d80001a916f15314312d0900477ff3df3321381350100f26776795128584f506e,
0x101e85426417403e19118e18b01a28c19606084476e00023d23b1b309913884b3a413c19100024f24023b1ce14312f09807f0210281f969d69c0001aa16f0eb0b401f68167f85a18751223c85b1520140464117dc23d23a2378591183e7157196,
0x107f5085b306e17403e84400023f1b316f15113c0eb08e07f04d04702000c39584618636f18b03e18e8440001a515114312f09808e18652e85124c85e0362360ed0334f42470c923d50858604606e0c885d11804785c1645290491b71b41b10c7,
0x118e76e84400023b1b31a512f09909808e07f79403353923886011804726436f18b03e18e1b48440001cb1b61b31a515112f09808e85d53986128c04623c0350332472388602571fa11804726436f18b03e18e8440001b31b21a51a112f09808e,
0x102201452e2da11110e1080c423800c83850510d15628b19106617d18636f18b84516101e1b477c54f16604916416a0eb1463c528004726403e18e76e84400023e1b31a515209808e0800460c823e5ff50523986316801616604986228b85f03e,
0x13770145080c206e85d5291b717403e11884476e0001b31aa16f0b407555803579953924703986086554f2591661b404916a16486485f17436f18b03e18e76e84400023b1b31a512f09909808e1f739951551413742f64d2732442f42c90f5081,
0x10990985405412742ef66a57116813b0675e73de18b17803e18e84400023e1a514312f09809008254054153c53b2773a916713b51200023e23b1b31a31720c909b08d08004302124a0350465580c818b17403e18e84400024f1a1098090020154,
0x10c615628b0e91183e700023e1a60b209809053d53c00a53b0f113955d04119386916756101686a0f50145603fe0ca0c43de5e700653986817817b5128661b60c61b001e8670eb04715613b28b85f18b19121f26403e18e76e84400023b1b31a5,
0x123604603362113b28b0665120c75051b15291b71640491b476e00023e1b31a918116f13912f0b408f08901103524a2460465b26211b10c701e86c67507e2f663918728b18b18e1183e776e00023e1b31a609809015284c0140c40068683641b6,
0x148404180427306a04d00120315e06842a16965f01651041123786e1645290495051b71b41b115613b07c11511806651276e00023e1b318116f1390b408f04e48404113780482f27338924259d41716916365f01668151003641124603524a28c,
0x186d14811807c3c53e727e86b19118e18b15628b85f76e00023b1b309909827350f04d16424204941716916616337a6810362465a903524a04636223c23603350518b18e0661b001e76e0001b31a91a11310b309808e01101415715282f528137,
0x123e0ca04687204707c26440803e15628b06617717a1b00c601e16e24676e84400023e1b31a916f13c1390b308e1520143630c43656210c81b01b601e1483c527e76e0001a61a00b30751520143630c43656210c804623e8701b61b001e86f512,
0x17990490001b31b11a515113908f08e0470ec00906337568c17384476e00024f17011707803305c26f27650e50f16c16906e84400017013c09908407f06b02027304d50f24216441704916925625937a0396812550365072365b2411033006838,
0x124616e03515613b85f19619318d01a8711771b001e84476e00023b1b31a91390b309908f08e8746901648768753771540140c206e00683815628b85f1930c61b65f817326324603518d01a87100023b1b31701390b209908f08e033023039259,
0x10667d884476e00023b1b31a90b309908f08e41d4311fc21e03e8440001b61a117112e0ed06b05c27051404113713401016a56f0160855605f92e82610811d26a92cf60310a5555393b53b30f50c20140c48774f00ea1720475f8017263173873,
0x11180b408e08507805d64d69525510f03b3a123f82071404d2720426db16c16916369004987913901042e2221f837787506e03e0330068381540ea26423e0ca0140470463b63cd24824516d8781b60c61b001e15613b28b85f19619318d01a871,
0x10b40750282011f987502f87b0146941935051b10491b45291b70ea17321e03e26484476e0001b31a812f0b409c08e07505d64d69525510f03b3e423f82071404d27204213916b0106db05c26f13416c1691630416902220660001b218515112f,
0x10106db13416c16904169022287d23a23787c03e26415613b1930491b45291b784476e00023e1b31a80b409c08e2c968706d23f00182006806617d0001cd1701531410f209c08e2018750280141f90c202f6910ea21e03e2648440001a81170eb,
0x10f10b309908e07748306e0730067710c40c677c1b60eb1463c52800001aa0b207865f51048a24686f03521f16d11507c03e3cd3e726304787f5291b71b41b187a7d885f18d01a87176e84400023b1b31a909908f08e71472687e04d272042139,
0x155500c7046f713b19317d0eb21f0c20f510a2da08152e2380333b32453b50148811561b001e19618d1863e711876e00023e23b1aa1721410b309c09908e1377260422735fe16c2770c20141562380331b001e76e00023e23b2281b11a517212d,
0x13713b30f50c20148811b001e15619619318d06617d1863e711876e00023e1aa0b309c08f08e08537188301488101e86703e15685f19618d01a87176e84400023b1b31aa16f09908e04127013405c0108826a464d5616d81d25ff0226a9111108,
0x116c16904169022223a2376916940c21521930660491b45291b784476e00023e1b31700b409c08e07405c27051404113713472608516a8202ee51f6d80162270812eb5600316a94f91111083461d81d21d555503500c23860324510a5f80333b5,
0x115613b85f19301a87176e00023b1b309908f08e2014830283771f906e02f69121e8440002151aa1701170eb0b47f457613942f0106db87e13423a16c16904187b69022213b19306617300023e1b21701511411180b409c08e07842f6db87e134,
0x101a87117e18706b00106706620f02d17b88917a84476e00023b1b31aa09908e23788787b8881540145290495058861b71b41b115613b19317376e00023e1b31aa1700b409c08e23788787b8881540148865290495051b71b41b1885173884880,
0x10010670661d303117e17d1b00c601e84476e00023e1b31a90b309c09008e07405c27051404116a1371340160106a955c56f2610815552382cf60324510a5f80336663b53713b30f50c20148811b001e88a1733e788411815613b85f19619318d,
0x18750ea26404726300024f1b31a91a118517012e0f108e07806b05d05c27051404116a1371340160106a955c56f0815556035d734675f6661738728730460352380ca24510a0330063b53713b30f50c215613b28b19619318d18617b17818706b,
0x184400023b1b309908e87303516d3d726421f03e88d03337723e06e0460066211540c401488c1b60c61b001e15613b28b19318d06800106706684476e00023e1b31a90b309c09008e27204d0426db71413916c1690106901340490418792221f8,
0x122287d1645290491b71b415613b76e00023e1b31a818513c0b40902465b203507e16d2f66393cd3e72631877d876e8440001b31a91a613d13109024603550416d11507c3cd3e704787f1b188e7d888b20f02d17b88917a17785f18d01a87176e,
0x117113d13a1310b209007505d0338746901640498791f837787515401406e3b33620331b61b001e89115628b85f19619301a87151288f0ea03e26476e84400023b1b31a813c1310990f34277f456513950f5400106db05c26f13416c169041690,
0x10462480358920ea26404789015613b28b85f19619318d01a87115a51288f76e00023b1b31a91310994270f36db7f416c16913969001004942e8792221f83778757d415406e0140060333b61b60c61b003e2450ca04624884400023f1b31a1185,
0x10b309008708508307705b01f2ef6b356873554001013404169022213b0670f501415600023e1ad1851411391180b309008708508307701f6960143df14a0f30c214f7f45c80421396db54001016c16942e69022287d5290491b71b401e8930ca,
0x123e1b11ad1a517013912d11a0b309c09908d07704301f5ee27768e68f68b13417e0c66661b001e3fe17b51276e0001b11ad1a517014113912d11a0b309c09908d07405c04301f2ef6b356873501013b0670f501415600023e1b11ad1411390f1,
0x117379c03e6660f515210a26401416e0365d70470c403534387262124823c0c81b004601e23e2381b189415613b28b85f19318d01a87117851288f84476e00023b1b31a909989654089713b34328b16e03518d6660141565121b001e17376e000,
0x10c61b001e15619619318d17b1785123e711876e00023e1aa1390b309c08d04d53c73554013b51216700023e0c908d08007705b0435405412ef27455c57116813b06717e17b00023e1ad14312f09008204368b0105715680166a916489802f895,
0x10106db26f13416c16904169022289d1645290498671b71b489c03515613b19318d51276e00023e1b31aa13909c08d0141540c28886918440001aa1701170eb0b407553c54168f13955d04113489b16a01689a3fe5d710a5396663b50c2014881,
0x169186701e3b60c201489f1fa04916c16916684476e00023f1b31aa19f13f13d09008407505d0230f37f44271396db01067422288886701e8817d415416916c1fa04916676e00023f1b31aa09008407807505d0234270f35657f413950f05c540,
0x11a118512e08307806b01e8a188176e0001b31aa1850830780750143b688101e8a18a00ca04624824589e89951288f18d19319601a87128b13b15685f76e00023b1b309969089d5290498671b71b476e0001b31aa1850b40830755c86db674222,
0x11b48a57d88a319318d15676e84400023e1b313109c08307887303551216d8903cd2630478a437706e0060331b60c61b001e18d28b0c41547d88a315619384476e00023e1b31310b309c0830780498796901f887503e0ea26484400024f1b31a8,
0x113a16916c1fa0491668a623e04628b28a01415615501a1948a200023e1b31a80b409986f87348a03521f51216d03e8903cd3e72637d884400023e2271b31a91a613d1310eb24603551051216d11507c8903cd3e704787d0166901645290491b7,
0x10350428746db37722206e8750061b60c61b001e8a817303e0ea26419619318d0c415413901013b13a50516316916c1640491668a623e04628b28a01415615501a1948a276e84400023e1b31a80990f34277f46db54022251287d87f13901013b,
0x105d05b88a86751201e89f8818aa8a91fa04916c1668a623e0c404601428b13b15628a15519618d01a1948a276e00023e1b30990478a700023e2271b31a91a713d1310eb6950221d710f2c903b3a106d23f00182006817d06671451204d893272,
0x102d1d61d039c53e0f80f200a0f08ac6db22289d1731540f786701413a15501a1948a216316916c1fa25716404916617a5120001b31aa0b409908f08407504d71427287e04223a23713987b0101932571730001cd1b21891701180b409c08e078,
0x16876952551d248703b02d1d61d05266db17322265902f1f90280e620163b77c0f237705900a1540f713a01a1948a216316916c1fa2571640491660eb1463c528017a51206e0002131b31aa09908f08407803902023768769525510f1d203b3a1,
0x10491661463c52801b75128ae1530f68ad0001b31aa1700b409908f0840202376876952551d248703b02d1d61d052643d4f56db4f42220e713a01a1948a216316916c25716404916617a51206e1730002511b317011809908f084077039020237,
0x10eb0b408e05b4022b06ff48437707304150848a17421f03e8b006e0060f60c38ad51213a19619301a1948a216c1fa0491661181463c52808440001b31aa0b409908f0840235524846ff0412b007648a8888af13a19619301a1948a28ab16c1fa,
0x11aa1871701170eb0b409909005d0f689f67e4f85644f407806e0635c80ec6db0092220e728a13a19601a1948a216916c0eb1b78b10001b31aa1180b40990840235524846ff0410f62b007648a89d8881463c528000023f23d2271aa185170117,
0x106e17485d03e2038b404d27527305c48427013504148a8b315a8b113a15519619301a1948a216916c1fa0491661181463c52808440001b31aa0b409908402366754a00a6ff0f607615489d8881463c528015a38e15519601a1948a276e0001b3,
0x10998b50c701e8b619619301a1948a216916c1fa04916676e0001b31aa09908466715a20351204d27540227305c4842701353220410f647d57301477c8811b60c613a1550eb1463c528000023f23c2271cd1aa1850eb0b26671546ff377073508,
0x10330205102465af03551216d11507c8903cd3e72630478b820304d27527305c48a48427022213a18d01a1948a216916c1fa0491667d88b71b176e8440001b31840b40990844f406e68469103e0ea2641b776e8440001cd1a81871811170eb0b4,
0x12570c71b76db13a0e717303e21f48a0418b919301a1948a21fa04916616c8440001b318c0b409908e0841605220290f857614d14a00a6d00f74068ba0f001013900025123d1cd19f18c1890f108e05b0330234f45ad06e0002511cd0f108e05e,
0x125123c1cd1cc18909006d0330234f467e06e67d5c85128bc13928a8ab1690c71b76db13a0e748a0418b919301a1948a21fa04916616c0001b318c0b40990842376956870222551d710f2c903b3a106d23f0018200688bb17d06628a8ab163169,
0x125510f2c903b3a106d23f0015268200680f07148ac16325716417303e21f06617d5128be04d27214f0428bd0e748a04119301a1941fa0491666db8b916c13a1b70c71698a28440001b30b40990840780206da67c67e4f406e3df5c828a13a000,
0x18b91b70c728a13a19301a1948a28ab16316916c1fa2571640491668440001b30b40990840f68af0148bf15503e21f8be04d27214f0428bd0e748a04119301a1941fa0491666db8b916c13a1b70c71698a28440001b30b4099084020237687695,
0x169523f39c82014c06617a5122ae1003c12240002121cd1b318915112f0f208f08507f03923768769525510f2c939c03b3a106d0f823f00100a4ef8200680f07148ac0f74068c017d17a0665128be04d27214f0428bd17303e21f0e748a6db041,
0x100613a15519619318d01a1948a28ab16c1fa0491667d88b71b00c61b601e8c151284476e0001b309908f08401f0130f21515727f45768c24036db0282221f816916c1fa25716404916651200024f1b312f11811508f08508407705b03900b487,
0x122204d6db27328a13a7d806617717a17d00024f23f23c2271cd1a918a16113d08e0394023228753ce03e0ea2640473cd7d884400024f23f23c1a918a11708e0850395524843220413ce48a8c321e03e2640473cd16d0352490f63490140c4070,
0x105943d1544f48af20203e02852321f1f80e705c16d48a26f03504150f4848c613a19619318d01a1948a216316916c1fa2571640491668b71b01b601e8c151206e8c484476e0001b309908f08403923e04640c24924603500d16d1138c5242203,
0x106651228a13a15519618d01a1948a216316916c1fa0491661b01b601e8c184476e0001b309908f0840226951d710f1d503b3a103123f22716d56c03504250f16316925716404916606617d0001b318b18913d12f08e08406f0204876951d6525,
0x102137903537750006e0061540c47f442d6d038e01453d0f30f00f616916c84400024f23f13d09008407305b03a02123e04640c50d24924616e50903526f24220337905c04d6db2762738c83771546d038e0140f30f00f68c706e8c417d17a177,
0x150937937707466715519618d01a1941b622213584400023c2151a91871841810f10eb0b209907d07704147d5733df4276db04100024f2271cd1851830eb09006d05b03902147d57304166413813567d01000024f23d2271cd1850eb09005f05b,
0x150937937706e0060c48cd2b010632332a01515f02914e20301327504d15005c48a65e4842702228cc3b71398cb8ca15a8c91b60c601e8c18b71fa04916c16916613a15519619318d01a1948a28ab84476e0001b309908439134940824916e035,
0x118413a2493490358cf3792261453c122407466720304d16801627516a15519618d01a19415a13500024f23c2241cd1840990900830770e30120093784ff50103550937937706e1fd26f84400024f2242151cd18413d09909002040839116e035,
0x11641610165508d124519601a19417e17815a1871530141558d08ce8a276e00024f1cd1b318413a09909007710d00c54d2590491640160001cd1b30c90830810470452100485ba1121090001cd1ab15d09008104837737907405900024f215213,
0x15508d541150523e06e0463492492460358d48d015301428a15519618d01a1948a28ce17e15a22284476e00024f1cd1b318409909007725954d0493161641610160001cd1b315112508308104732d2101105ba8d21098d310b03666f259049316,
0x18d78d628a18d01a1948a222284400024f1cd1b318409909077c0591461533c58a30eb28019301a1948a28ce15400024f1b31aa0990780478900001b31a91a713d13109087503e0ea26484400024f1a81170781733ce03e264047890483377059,
0x118d01a1948a217818766f25904916431616101617e8ce76e0001cd1b31310990900810e600902f0eb1f98d88b80281b127526f1fd01e54f2011b60ed8da22218d01a1948a28ce76e0001cd1b318409909024903504616d23e3cd8d80477d88d9,
0x128015519601a1948a200024f1b31aa1870f109907d05d32d2101105ba8d21098d310b03624503524904623e8dc66f25904931616416101628a18d01a1948a28ce17e17818776e0001cd1b309909008132d0352101102465ba8d24111098d5505,
0x10903ce3cc17303e84400024f2252121851713ce3cc8df2640473cd16d03524904601e23e1b119318d7d884476e00024f2251a919f1871320f109c08307d07305d6673d119616d00021118713a0f10b209c08307d07305d77c1466673c58d90eb,
0x119619301a1948a28ce2748e276e0002111b31a51180ef0990900c677101e0791b45290490286901f88d76678e12648d88e08de13847a1ff27216720305c04d16b1688dd54f26f0418db28a15519619318d01a1948a28ce15a76e0001cd1b3099,
0x124f23f2111ce19f0b20900770735bc01e3231b73223b70630f60ec0140098d73758e326317303e0ea26428a15519601a1948a22748e276e84400024f2111b31a80ef0990903235bc3223b70f60147710c601e0791b45290490286901f828a155,
0x10f60c38e501428a13a15519619301a1948a215a1013c21812742058e276e00024f2232111b309909007724903504616d23e3cd8d80477d828a18d01a1948a28440001b31a91a709909084c1183643e70e95bc3233223b70f60142740c676e000,
0x105927526f01e1530f68e78e50148e828a15519619301a1948a215a8e276e00024f2111b30990908285292221f92028d78e48e68d913a8a28e276e00024f2111b309909007854a02900a15f38e01513840154c55a3235380593223b757301e153,
0x100903e0e621e02f2221f904102826f1fd54f2010ed8ea19301a1948a28ce84476e0001b309909041d00220207952982827021e78c8e103e2648e64831453c12240748e913a19301a1948a28e276e84400024f1b309909054a00a66738e135041,
0x128a18d01a1948a28ce17717a5128eb7d876e8440001b31a916f09924651003511507c16d4083750eb17400903e0e621e02f2221f90410160281b126f16a1fd01e54f2011b60ed19318d01a1948a28ce5128eb76e8440002501b30998e60eb264,
0x105915338e5121603b43223423b70f60148d722213901013513a1961558eb8e12640472638ed2708ec19301a1948a276e8440001b31a91840990802590390492551645070165b241151050523e04624924603516d3cd11507c04740826417403e,
0x10148e18d72640472631738ed13a15519619301a1948a28ab5128eb8ec2222700001b31a91840992450350362492383113495056e51d33745510392d13d425955004d04916a16716416118d0666cc8ab5730c37831b70630ec0090ea375173373,
0x12d154204904d55016416127227547a0424841603734023b43426cc0597833223b757377c1530f60c31460143c58d90eb2808ef13938e01027013513a15519619318d01a1948a28ab8ce0665128eb8ec76e0001b318409947a8ee4848c50f66cc,
0x10350362492383116e53495052391d32d15510393d479b16825904d04916716416118d01a1940667830f60141555126cc77c1463c52800eb8ab8d98ec8eb13a8a276e0001b31aa09908024503503624966f3113496e51d73745511d303b2593d4,
0x18f019301a1948a276e0002251b30990785533220f601400023d2282111cd19f13d08e07f07707347d5534788f14026cc32257377c0f60c31460143c58d90eb28028a13a15519618d8ab5128eb8ec0418f019301a1948a276e0001b31aa099245,
0x104d1678f50001cd1b30f10990778f36cc8f48e105c16b01628a13a15518d8ab8ce5128eb8ec26f0418f019301a1948a22640472638ed8f20001b309907f0c677101e0791b45290490286901f88d78ce8e12640472638ed8f28ec1ff05c26f041,
0x15128eb8f70491642640472631738ed8f28ec04d1678f50001cd1b30990770e36ff3b179a3ce0741fc84400024f2121b61a51710850362453113190356e52392491d30393496e32d13d479b55118d01a1948a28ab0665128eb161259049164168,
0x103950503923879b5797830665128fa25904916876e0002111cd1cc1b31b108f0770398f86cc8f98f70491648f52640472631738ed8f28ec8eb8ab13a8a20001b309906e79a0067710c40c601e1b484476e0002111b61a50850787988f61558a2,
0x147d5548fd84400024f2162111cd09a08207f07d07305b00b01013c1385504781fd76e00024f2161cd0ec08207f07d07305b03610b2cf8d38d241940066f31618717e8fb16804d16716118c18f8fa16625904976e0002111cd1b31b108007704b,
0x184476e00024f2111cd18909a07f00b47d55447a4788ff51215a8fe0168fc0593221530f601415513a1958fa1661b65730c601e1b404984476e00023c2111cd1b31b107704b13c01055213800023d22d21118a08e05b03901013c13855047a26f,
0x118f1922591b01b65730c601e1b404913c19628c0609001958fa76e8440002111cd1b31b108f07704b05c2711fd0415541348ff90116b0168fc3221921958fa1661b65730c601e1b404984476e0002111cd1b31b108e07704b03947d55447a478,
0x11340c20100140f30f00f618c19221e03e18f1661b01b65730c601e1b404913c19628c0609001958fa17e17818790376e8440002111cd1b31b107704b03a23850557903951179d15116b54b1fd6690415540061340c20100140f30f00f6902512,
0x103e18f18c8fa76e8440002111cd1b31b107705c05c2711fd04155413401013816b9010168fc90413c0609001921958fa1661b65730c601e1b404984476e0002111cd1b31b107704b3f53133192398d57ae01664302f1fe16b271223669041006,
0x11b404929b3c811a24503516f01711490517303e18f18c8fa90676e8440002111cd1b31b118107703910b0368d366f2cb7af16101664316b1f805c02f2712231931fd04155413419221e1662591b65730c601e1b404924503516f017114905173,
0x101616625904929b3c811a17224503516f01711490517303e18f18c8fa76e8440002111cd1b31b10810770391095ba31121003632d23817850523910d8fb03904d7af16716147816b6db05c02f2712231931fd04155419221e2591b65730c601e,
0x11cd1b31b10773b666713c15a01051213855347a27216720305c04d16b16890826f90732219501e1b404924524803516f01711490517303e18f18c8fa90684476e0002111cd1b31b10770398d28d326010b03d03640066f31617e8fb04d167161,
0x102303623731962123c4060c701e57b22304113401013c0606e31550c20140f00f618c19219521e03e18f76e84400021113f0eb09a07703a13c3b50100140f00f690990624503516f0171149051b001e1b404918c17303e18f8fa76e844000211,
0x105b57390106f57456490c5840c718c19513876e0002111cd1a313f0b409a07f07705e0734f555440657490c0c701e57b28c22306004113a13418c19219521e03e18f84476e00021113f0eb09a07705c03623731962123c76e0001a31a013f13b,
0x191018c84476e00023f2111cd0eb09a07f0778fe15a01651216c55247d9015540595731530c301457415528a06090f90d32290b19584476e0002111cd13f0eb09a07f0779015731b60c601e90e13801028c13c76e0002402111cd13f09a07f077,
0x11cd16b15114312d09a07f07705e04b31341118717823a2375841b162101e4060c64f557307307076e00023d21116b15114312d07705e04b00c8fe15a01651216c55247d9015540593225731530f60c901404657415513a28a06019524a035245,
0x100c2cf64301e1f857b02f27122304113401091313c91117111401716f24703524523610a9101642571fa90a18c19219517321e03e18f8fa76e8440002111cd1b307741131323a2371871786215841b10c701e5741b690191213819576e000211,
0x126303e18f27420524417815a1876cc19576e8440002252111ce15114009a07706705b03517a5125074192cf6431711141f801702f3e627122319324504190d13419217321e03e18f84400021115f1510eb09a07705c04d78620357d51243a419,
0x117815a90b1091124001876cc19518c23703610c9163b018f0e88281929151621fa16b0161641692579148fa0002111b31b208807704801e7b01b101003366b23a14f14c03934410f10900c1ad2101113303f516f18d24703524523610a18c192,
0x117303e18f8fa1692449148440002111b31b20773424010f215500a0600f113c01501015f66b02920515a6cc00023d2111ce0f107705b0393d30f215500a0600f113c01066b06800106c0342270311d40221d002d21004831411424406717e17b,
0x102d1d010702211210910c18c26303e18f17b1781878440000c909a09004802d2101d00480222601d403d03117222701740003491711210910c06c3b900114c06891890b9163b00e818717b17e0678286cc91516216b0161642571fa18c192195,
0x10f601091866b91b15a6cc1958fa9140002111b307705b17203d33024b40011103623800c31150523910d37d3b891a1d403122703406c00120315e06818c26303e18f8fa16924406717e17818776e8440001ce1b30f209018d63303504832d210,
0x10f201357200021207707106f64365c1681f804d27402f2030422712235761505120415726791371340ef19221e03e18f84400021209a07705c1fd5547ab13491c5731b60c601e1b40499192749141928fa84476e0002111b307715506001413c,
0x10741453c12248440002522121714861726e34f06583ae3a78c239339918c19517303e18f2ae0c30f60141521003c122417a14a14d14c2c923f82017d06d00106857691f1510665126646db27719291e8fa91d76e8440001cd1b318c0eb077047,
0x110f17326303e18f8fa0f601415227504292223f82006651266427304d20391d76e8440001cd1b30f207704848792039923f82057691f0665126646db2771511920f601415291e52992191d18f8fa76e0001cd1b318c07741d00220207921e03e,
0x147a39c92492317a27551204266427304d20314c18c19517303e2ae0c30f60141521003c122452992191d18f8fa92276e8440001cd1b30f207754f8f716c04939916417326303e52992118f8fa76e8440002232121b30808f704954f1643a1487,
0x192191e91d18f1928fa76e0001b307704126f2719277f46db15027613892692592219291e91d8fa0001cd1b307754f8e154b18f8fa76e0002252232121b318b08305d57642d5120426640002121cd18b1890f10776e34866581728c24f03932ca,
0x10002121b351267d8bb13904292b0c428a8280e76db1ff0281f802f92a21e03e52992118f19213a0601579291958fa76e8440002121b30f15125763df42d14f0002121cd1891880f120102878c1f900021217111a0eb20102878c1f9828928529,
0x10001cd1b30f260303624d43a2374f000c6952ca10f3a12c910706d23f39c00182001617d17a06616851204d7d420314c06892c2573996db0491ff1fc0281f802f82892a52953e9212ae19217321e03e18f15428a13a0601579291958fa76e844,
0x10420f727204d6da92e13a0601571958fa92992d0001cd1b318960343a03624d00c2374f01076952ca02210f1d73a12c903b06d23f16300182001617d17a06616851204d7d420306828a0601571952571640498f992d92926317303e18f8fa844,
0x10ee1b39310000b216593100008292f39b6db9301640498f992d13a06015792926317303e19519218f8fa8440001b38d72010470286908a31ff16c2711530591541fa0498f992d92926317303e18f8fa8440002281b316002969614d14a0f36d0,
0x113b08e0852373e403610f10c93293600015d13f0481550604f313b0f018f01003e13621e56302f1f902884493400023f2231170eb05b1b79360002521b49360001b61b19360001320c793600002401e76e9330000b32589310001541fb931000,
0x11ce15d09a08e08528a5b006003519518c01a5d76b32ef24520493c10910c0296d67d417806715716116401618e26376e9319359320001700f509008307803624d10b4f000c2ca1076d893c2450355b056d17d17a93293576e9310001ce19f15d,
0x115717318e93576e9310001cd1cc17015d08e07805b69564d23910f03352b93593893176e0001cd15d12f0f208e08562193d23724668701a93f56d17d51293e20515716101617318e93776e9359320001ce17008307828a06093d19518c00023f,
0x11cd1a517215d0f209c08e0850f36d94277d40f70001cd1cc18909007805b0f36d94277d451294204d9400f716116701693200018917008307805b4f02ca24d64d03693c2450355b028a06019518c01a87e2379412c906d00106871417d17a066,
0x115d11508e2ca6d89329350001ce1ab12310b0476d84fa36f16d11317d9329350001ce1a517208e08694671451294404d0001cd1c91a518917215d09c07805b64d4fa36f16d1139459350001cd1a517215d0f209c08e64d6f75f8237941935000,
0x105b3de6b32452ef93c10c2046d60297d417806751294a2059470e90090ed0e819306302f3322001f793b21f03e94316a16716416101615793593a84493200018918308307805b24593c3559494f017201794817d17a17418f0001ce1a5185172,
0x101a48a22119121f18f03e94204d20323f82094d06651294c16994b93a84400022718918318207805b16002969657614d14a0f36d004227204d7140f716994b51294c0001891830f107805b7f41390f30104277d467216994b000189183090078,
0x10297d417806751294a2051610169359320001ce1b11a518517211508307894e04116c94f18f03e94223f04d82020394d06651294c16994b15784400018918307805b06019413b01a01019313600023f18609905b0090ed0e90630e894720002f,
0x109906e3776ad63b0e69349330002151aa11664d36f71484518b51201a94494704d9510e90090ed0e806302f03e1612722001fa1f794301604265f16c27794f48419222295015793593a84493293900018907805b3de6b32452ef93c10c2046d6,
0x118751295503b3037d893193893200023f1cd1a916f15d1391330f109904e0359542cf50c41720f02d1d26e50221d303117d17a0663031d722903424093293893500023f1cd1a916f1601391330f109908e04e90c52d24a93700023f13f13e13b,
0x121e02f63626f05c16c01630316724220304d15715427327621f17418f2649329389358449340001cd18a17207803524652d03623c2cf5c368167f6391877d893193800023f1cd1a916f13909909004703524652d03623c2cf5c36818d267f639,
0x12739520f793493284400007805b9401690001ce1700780090ed0e90e806395102f2001f793b16a16401616995821f15713601013895293a93200017207805b2cf95450738c5af50c95517a0665129576e51d625495616d07c3cd4080477d8953,
0x115721f17426403e95c93593893276e8449340001cd07804d16727301604216c27763660507737701a68495a18e17315413413719506013a95b15793293493a76e00017007863602f26f22205c7f416c01616720304d95a21e03e9596d0150276,
0x10090ed0e80e906302f9512001f716465f27101661916995d21f03e95c13795b93a93993284400007823c31164e42a59750c5121489573c516d27e3cd4080477d895302f14c6366430132771510429581541341370f300a0ef0f719506013a95b,
0x193c24596016116401615a2731509359320002151a518a1720900833de6b310c2ef6d315e01515c53f0f895f16401606717815a2739359320002151a518a17213909008310c3de2f26af1640161782731509359320001a518a172139090083037,
0x196251294a1f71610e90090ed0e807806320056322316a01621f16927495e93293693a9340001ce17211a04824593c95f2f20f50140c300606e00207696115027316116401693595e9379320001a518a17209008300915c53f0150f815e2f26d3,
0x196313704296215a51294a0e90090ed0780632001f75630e822321f27420516116416a01616976e95e93593a9349320001ce17211a1353e901013c0606e33494077d315c01515e89b53c3fe3de23d24523610a3e493c10f10c17b17815a137042,
0x195e76e9320002272121a30f509b0900831783de51224755e47c5706ad63b1180471742640e694f13761965f18b01a1935631f702f96416a01616921f18f95e9399349339320001ce1a517213533201019613c06028a5747d315c01534815e6d6,
0x108f1d403102222710903485a06c23c0014060684f59189661d002d21004826203d68167f63918717b17e06716920524413761993593795e93200023d2271ce1a91a316f16913909b09006b03915e6d601510f15c61f7d316116401615a935931,
0x106b96721e9681700171481181153c53e727e96528c18b94f13b0f001a13754b19361956365f1f702f96416a01616927421f17418f9329349390001ce1725865b00c856d52717d6cc51216101616913761976e93193295e00023d2271ce09b098,
0x114896a0e619418b02f01a22319321f17418f96993795e93993393a0001861720905c654e0f000c01064e10f68010b24603903623c2392365c368167f7d86599691871013c218113622318b18e19401a19318f95e937935931938000186172090,
0x10c201415606096c19419118e96904726495e9329349379360001a517209809085184f84728b23d0466a51370ef01028c13c96918b18e13527004119196b9360002401a517209809085184764e7dc1565580140ed27e47c0c20c80093c55c00e5,
0x113496e1fd1fa0281f902f06f6ad0060c201415621f96904726493493393795e00023e1a51720902ed16c30305c2ef56573534801006713b0c201415693593295e93600023e2231cd1b109005b73504d13716704201696216c27706f63600669c,
0x193284493a76e93400023d2271720eb09005b20304d66765e1351392750418cb56348a65f2000c306301457415513a28a06096f19601a96d27e2243c53c114814521f18f96915a96b95e93993493293a76e00017209006c96204216c277636137,
0x176e95e93a93293900023d22817209028a06057419666433227627006305c2001fd1f797196976e95e93a00023d22717209005b5c124695703552d16d28a3cd0606390477d813c6590106841352750411f956348a02821f18f26496996b970938,
0x169b68116d01767f11563b3e72630e996f28b9749701871749699360001720904064f56a56796880ef97297318f96997093795e93693a00023d17209019606001a28a96d5740e96640092730ed0e804d06302f1672001f701665f16c21f18f969,
0x115201415693995e00023e1851720f10ec0e83f702f2001f756327594f82f52814e04d2db20315e5af16d01711563b3e70e921f17418f96951297513b1520f501415628c24a93493293895e00023e1a61a417216f06b03524a24604603623c236,
0x10c201415628c84493693a95e00023e1a417206b64d36d84542333201a94623f8209772230e385d6ad65963b04797618f26496906651297528b0c215501415693593693493395e00023e1a417216f06b13442f041276270588409969066512975,
0x128b93595e00023e1720ec64d36d84518e42333201a94623f8209770281f922302f0e60e936e58907321f18f96906651297528b1520c215501415693593493695e00023e17206c23f94682097794f01a69168826318e97821f18f969066512975,
0x193776e95e00023e17204113648465b52827314e04d2db78320315e9695129751520f501415648a65f97b21f95e93293900023e1720f201a84594664d23f5fd8203f79770e822302f2001f721f18f96906651297515215501415623c04697997a,
0x16599536ad21e02f1f948a65f02821f17a18697d4092d196906636f5129751463c528004726493793893293495e9399330001a51721411390f10eb40842a85d69197c97b23762124804697997a0c201428b15621f174969512975938932936844,
0x12ed0426d915113a38e91f7bd42d5995764f44078ba0c206e4092d19690665129751fa1fd0780ed06320093595e93a9320001720f10ec0205524791964f17dc1ac0330822fc23638c08103652e2da59613516a0f66ff0415630142b007647c0c2,
0x124697e9811463c52800472641865129750001a51721390f163698013713401013c06028a58440675297f02f1fa1f721f97d4092d196906651297593493695e9379320001720f10ec0672732ed04216c2779350002281b118716113305c16c276,
0x10603e797f0c206e19319611540601a01724818b16d98321f17418f26451297597d84493693993295e9370001720f15995ad52d4066212375af14842a1183c53e727e26398218f96951297597d93795e76e9329380001721390f124752e03524c,
0x10090280e81f902f5b116d0171153e70e994601a5865b00c80060c30141522c978606d06a23f04d00182020306898497d17d06651297596918f17421f93a93493176e93795e0001725522242b03c148b37714504150d8b20f613a04748a65f014,
0x17d315a51298b11010700c10f43a0392390334f523d4f404606e0c815e24a93593895e93a00013e0f203302094964d17d17a9350001ab0f20c708e04721e9860001162639860001a618e98600009817398600008603e84498500016f0630ed200,
0x108e1fd52f7fe04d13c18d78606003519519218c20365d28a0670010660681520140c30060c895e9399329349379360001a01390f209a08e0312271d403491a06c2443130015c318717817e06793593193800016b14312d09a09004b00115c015,
0x10f60ed0e701498c0c240603519518c01a99098f98893798798584495e0001390f208e6d85f887e4f924603518d17d9329359899879860001390f209c08e4f96d80355f887e18d01a98e23762117d98793293598998698893776e0001a01390f2,
0x140657498a93495e93a93776e00023d22d21119f03d55448a65f0730e720055a98c06340657423c98d11401740016f24703519518c0681871013c21813227d315c01515a15e53d51299184493993295e93a93776e9879850001390f209a7833ce,
0x115a15e0f60140c240624899595e93700023d0f209028a99306034899419601a9923227d310115c3c201553d18115a51299115e95e9880001390f202f63622227704154113451299119301a99298a9349880001390f205c40302807320055a063,
0x19880000f208e16101693d1699329870001ce19f13b08e1610169981699972489959320000f209c08e24668793d56d17d9869359879320001ce19f15d09c08e94123723f87e8200669879359860001cd0f209c08e9933227d310115c3c2015181,
0x123f22709005c3772b067e06e9935c87261013c218166427395e93799c0001cd1cc19f09005b63602f27722254113442e34828b99651299b99593498a95e0000f24f024d2ca03664d23793c94123f82099a18c01a99917a066245248995987935,
0x10001cd1cc19f18b0909a099e00023f2271cd19f0904f467e06e5c86db2220e702f99f98a93795e93a0002271cd19f09005b66457427606396e05c2001fa26f0286361f995e76e93a9340002271cd19f11a09005b02f63667413498a934937000,
0x12226916db1fd04205c27256513904d01072699e9a413b06028a0c89a399c95e93684498600023f1cd09004227313704d96e1671fd1fa01665f16c27793293900023e2281cd09004d9a216701616c2779a193200023f1cd19f09013704299d273,
0x128a0145b07dc0352453e493c10f1097ab6d320416a16416102901620516927415a18c19219501a9a695e99c76e9319379329369359880001ce0905d72456b393c10c2ef6d32041641610290162051699a519606717898993599c93200009c090,
0x104d0169a216c2779a89a99a79320000905c31140173f53e631924823c18718c01a9a628c9a59a79319389879859880001a00902b099337764591e06e0469a04061013c218119501a9a628c9a59a793795e98800022719f09001013c66b060152,
0x165d28a1520140c30060c899c95e9369aa76e9869370001cd1cc1a006013c28a01057458457672642d1370632ed9802001fa65f16c4092d176e95e9aa9369ab99c93a9359399329ac0002281cd17d9ab0001240669ab0000045129aa00008d167,
0x10109b015265d0140c300628a23c0c84099ae93199c9aa9889369ab98a9ac98693495e9370001cd1a005c26f27669904206013913c4099ae28a1520140c30060c827204d9af99c9ac93698695e9379ab0001cd1a006013c06001072613469a273,
0x195e9ab0002121cd8ff6973225849b20f60140c24069b19ab93993a95e98676e9aa93693700023d2111cd4f44f506e40691e19501a1930412220e702f6361349ae9b193a95e93798898a9340001cd05c57a24701a58319622206002f699636134,
0x11619b900015e0169329b700007f56d9ad9329b50000cc1699b50000842749b500018c26f69905c0c227601442f1569b39b49b29ae40999c9ac93698695e9ab0001cd68426f19205c6db27604214515142d3c191f5762249ae9b293a76e98699c,
0x19bc95e9c49c30000c89c10000206cc9aa9b595e9c29c00002117ab9b69bb9bf00005c99a9ab9b59be00019f1959bd00023e1929bd00018418c9bd00013c01a9889bc00009923762168799893776e9b89869ba9ab9359b500009c16a9b9000224,
0x16b79bd931
]

private theorem sym_edge_mem : (3, 31) ∈ E0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem proof_ok :
    (origClauses E0).length == 693 &&
    runWords 12 4095 64 stop proofWords (initDb (origClauses E0)) 693 false 0 0 = true := by
  decide +kernel

private theorem refute (f : ℕ → Fin 3)
    (hE : ∀ e ∈ E0, f e.1 ≠ f e.2)
    (ha : (f 3).val = 0) (hb : (f 31).val = 1) : False := by
  have hP := Bool.and_eq_true_iff.mp proof_ok
  have hLen : (origClauses E0).length = 693 := Nat.eq_of_beq_eq_true hP.1
  have hdb : ∀ i < 693, ClauseSat (asgn f) (dbGet (initDb (origClauses E0)) i) := by
    intro i hi
    have hicap : i < 2560 := by omega
    rw [initDb_get (origClauses E0) hicap]
    have hi' : i < (origClauses E0).length := hLen.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact orig_sat f E0 hE ha hb _ (List.getElem_mem hi')
  exact runWords_good (asgn f) 12 4095 64 (stop_good (asgn f)) proofWords
    (initDb (origClauses E0)) 693 false 0 0
    (initDb_ok (origClauses E0)) hdb (by simp) hP.2

end PEqualNP.Outside.L_lib_28063

theorem PEqualNP.Outside.L_lib_28063 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 23), (0, 40), (0, 51), (1, 5), (1, 17), (1, 88), (1, 98), (2, 12), (2, 28), (2, 60), (2, 93), (3, 24), (3, 31), (3, 32), (3, 36), (3, 37), (3, 41), (3, 42), (3, 43), (3, 57), (3, 63), (3, 74), (3, 77), (3, 78), (3, 81), (3, 85), (3, 99), (4, 55), (4, 62), (4, 66), (4, 89), (5, 19), (5, 29), (5, 69), (6, 27), (6, 62), (6, 68), (6, 89), (7, 35), (7, 59), (7, 75), (7, 83), (8, 17), (8, 46), (8, 70), (8, 98), (9, 15), (9, 18), (9, 19), (9, 92), (10, 16), (10, 47), (10, 54), (10, 92), (11, 33), (11, 53), (11, 56), (11, 71), (12, 22), (12, 70), (12, 78), (13, 24), (13, 81), (13, 82), (13, 94), (14, 42), (14, 63), (14, 84), (14, 87), (15, 64), (15, 65), (15, 95), (16, 23), (16, 38), (17, 47), (17, 67), (18, 38), (18, 40), (18, 65), (19, 88), (19, 95), (20, 23), (20, 38), (20, 40), (21, 58), (21, 72), (21, 76), (21, 91), (22, 52), (22, 60), (22, 61), (23, 28), (23, 44), (23, 48), (23, 54), (23, 86), (23, 93), (24, 34), (25, 52), (25, 61), (25, 64), (25, 95), (26, 41), (26, 57), (26, 59), (26, 97), (27, 30), (27, 75), (27, 83), (28, 71), (29, 50), (29, 72), (29, 98), (30, 36), (30, 89), (30, 99), (31, 47), (31, 54), (31, 67), (32, 73), (32, 79), (33, 44), (33, 48), (33, 58), (34, 43), (34, 55), (34, 94), (35, 74), (35, 77), (35, 90), (36, 80), (37, 68), (37, 96), (38, 92), (39, 46), (39, 72), (39, 91), (39, 98), (40, 76), (41, 96), (42, 79), (43, 80), (44, 71), (45, 73), (45, 79), (45, 82), (45, 97), (46, 61), (46, 64), (47, 88), (48, 51), (49, 57), (49, 81), (49, 82), (49, 97), (50, 53), (50, 56), (50, 69), (51, 58), (51, 76), (52, 53), (52, 69), (53, 60), (55, 80), (55, 84), (56, 58), (56, 72), (59, 90), (59, 96), (60, 71), (61, 70), (62, 85), (62, 86), (63, 66), (64, 91), (65, 76), (65, 91), (66, 84), (66, 86), (67, 70), (67, 78), (68, 75), (68, 85), (69, 95), (73, 77), (73, 90), (74, 83), (75, 96), (78, 93), (79, 87), (80, 89), (82, 87), (83, 99), (84, 94), (87, 94), (88, 92), (90, 97)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let f1 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28063.swap (col 3) c0 (col v)
  have hf1 : ∀ e ∈ PEqualNP.Outside.L_lib_28063.E0, f1 e.1 ≠ f1 e.2 := fun e he => PEqualNP.Outside.L_lib_28063.swap_ne (h e he)
  have hf1a : f1 3 = c0 := by simp [f1, PEqualNP.Outside.L_lib_28063.swap]
  have hf1ab : f1 31 ≠ c0 := by
    intro heq
    exact hf1 (3, 31) PEqualNP.Outside.L_lib_28063.sym_edge_mem (hf1a.trans heq.symm)
  let f2 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28063.swap (f1 31) c1 (f1 v)
  have hf2 : ∀ e ∈ PEqualNP.Outside.L_lib_28063.E0, f2 e.1 ≠ f2 e.2 := fun e he => PEqualNP.Outside.L_lib_28063.swap_ne (hf1 e he)
  have hf2a : (f2 3).val = 0 := by
    have h01 : c0 ≠ c1 := by decide
    have hne : c0 ≠ f1 31 := Ne.symm hf1ab
    have hval : f2 3 = c0 := by simp [f2, PEqualNP.Outside.L_lib_28063.swap, hf1a, hne, h01]
    rw [hval]
  have hf2b : (f2 31).val = 1 := by
    have hval : f2 31 = c1 := by simp [f2, PEqualNP.Outside.L_lib_28063.swap]
    rw [hval]
  exact PEqualNP.Outside.L_lib_28063.refute f2 hf2 hf2a hf2b
