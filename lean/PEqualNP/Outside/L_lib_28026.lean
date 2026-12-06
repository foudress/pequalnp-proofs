import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28026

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
  (List.range 95).map aloMask ++
  E.flatMap (fun e => (List.range 3).map (fun c => edgeMask e.1 e.2 c)) ++
  [unitMask 77 0, unitMask 91 1]

private theorem orig_sat (f : ℕ → Fin 3) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2)
    (ha : (f 77).val = 0) (hb : (f 91).val = 1) :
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

def E0 : List (ℕ × ℕ) := [(0, 16), (0, 57), (0, 65), (0, 87), (1, 14), (1, 28), (1, 66), (1, 94), (2, 24), (2, 26), (2, 91), (3, 18), (3, 20), (3, 33), (3, 72), (4, 9), (4, 35), (4, 78), (5, 9), (5, 21), (5, 39), (5, 60), (6, 43), (6, 62), (6, 64), (6, 76), (7, 36), (7, 41), (7, 72), (8, 17), (8, 35), (8, 51), (9, 15), (9, 89), (10, 17), (10, 30), (10, 84), (10, 89), (11, 30), (11, 54), (11, 74), (11, 82), (12, 30), (12, 74), (12, 80), (12, 84), (13, 34), (13, 37), (13, 69), (13, 73), (14, 44), (14, 56), (14, 86), (15, 35), (15, 39), (16, 26), (16, 91), (17, 21), (17, 58), (18, 44), (18, 49), (18, 69), (19, 39), (19, 60), (19, 74), (19, 80), (20, 50), (20, 69), (20, 73), (21, 51), (21, 89), (22, 35), (22, 39), (22, 80), (23, 53), (23, 54), (23, 93), (23, 94), (24, 66), (24, 77), (24, 94), (25, 33), (25, 41), (25, 55), (25, 72), (26, 66), (26, 87), (27, 36), (27, 41), (27, 83), (28, 38), (28, 52), (28, 86), (29, 32), (29, 61), (29, 91), (30, 78), (31, 61), (31, 62), (31, 64), (31, 68), (32, 42), (32, 63), (32, 85), (33, 75), (33, 88), (34, 36), (34, 71), (35, 45), (35, 47), (35, 54), (35, 58), (35, 82), (36, 50), (36, 70), (36, 73), (36, 81), (37, 46), (37, 71), (37, 88), (38, 79), (38, 91), (40, 61), (40, 68), (40, 91), (41, 67), (42, 61), (42, 64), (42, 65), (43, 91), (43, 92), (44, 59), (44, 66), (44, 87), (44, 90), (45, 80), (45, 84), (46, 49), (46, 55), (46, 69), (47, 51), (47, 77), (48, 59), (48, 70), (48, 81), (48, 90), (49, 59), (49, 67), (50, 72), (51, 60), (52, 79), (52, 93), (52, 94), (53, 68), (53, 91), (55, 67), (55, 88), (56, 75), (56, 91), (57, 91), (57, 92), (58, 84), (59, 83), (60, 77), (62, 79), (62, 93), (63, 65), (63, 75), (63, 87), (64, 92), (65, 92), (67, 83), (68, 93), (70, 71), (71, 90), (74, 77), (75, 85), (76, 79), (76, 91), (77, 91), (78, 82), (78, 89), (81, 83), (85, 91), (86, 91), (88, 90)]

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
  db.length = 23 ∧ ∀ k < 23, (db.getD k []).length = 64

private theorem dbSet_ok {db : List (List ℕ)} {i v : ℕ}
    (hok : dbOk db) (hi : i < 1472) : dbOk (dbSet db i v) := by
  have hb : i / 64 < db.length := by rw [hok.1]; omega
  refine ⟨by simp [dbSet, hok.1], fun k hk => ?_⟩
  unfold dbSet
  rw [listSet_getD db (i / 64) k _ [] hb]
  by_cases heq : i / 64 = k
  · rw [if_pos heq, List.length_set]
    exact hok.2 (i / 64) (by omega)
  · rw [if_neg heq]
    exact hok.2 k hk

private theorem dbGet_dbSet {db : List (List ℕ)} {i j v : ℕ}
    (hok : dbOk db) (hi : i < 1472) :
    dbGet (dbSet db i v) j = if j = i then v else dbGet db j := by
  have hb : i / 64 < db.length := by rw [hok.1]; omega
  have hblen : (db.getD (i / 64) []).length = 64 := hok.2 (i / 64) (by omega)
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

def evenMask : ℕ := 0x15555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem evenMask_bit : ∀ u < 570, evenMask.testBit u = decide (u % 2 = 0) := by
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
      have hpow' : P &&& (P - 1) = 0 := hpow
      have htb : (P &&& (P - 1)).testBit (l' + 1) = false := by rw [hpow']; simp
      rw [Nat.testBit_and, hl, Bool.true_and, hsub, Nat.testBit_succ, Nat.mul_div_right _ (by decide)] at htb
      have hdiv : P.testBit (l' + 1) = (P / 2).testBit l' := Nat.testBit_succ P l'
      rw [hdiv] at hl
      rw [hl] at htb
      exact absurd htb (by simp)
  | succ u' ih =>
    intro P l hpow hu hl
    by_cases hP0 : P % 2 = 1
    · have hsub : P - 1 = 2 * (P / 2) := by omega
      have hpow' : P &&& (P - 1) = 0 := hpow
      have htb : (P &&& (P - 1)).testBit (u' + 1) = false := by rw [hpow']; simp
      rw [Nat.testBit_and, hu, Bool.true_and, hsub, Nat.testBit_succ, Nat.mul_div_right _ (by decide)] at htb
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

private theorem lt_bound_of_testBit {P u : ℕ} (hB : P < Nat.shiftLeft 1 570) (hu : P.testBit u = true) :
    u < 570 := by
  by_contra hge
  have hle : 570 ≤ u := Nat.le_of_not_lt hge
  have hpow : Nat.shiftLeft 1 570 ≤ 2 ^ u := by
    change 1 <<< 570 ≤ 2 ^ u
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
    (hB : Nat.xor D (Nat.land D F) < Nat.shiftLeft 1 570) :
    AllFalse a (Nat.lor F (unitNegMask (Nat.xor D (Nat.land D F)))) := by
  set P := Nat.xor D (Nat.land D F)
  obtain ⟨u, huP, huv⟩ := witness_U hF hD
  have huB : u < 570 := lt_bound_of_testBit hB huP
  have huniq : ∀ l, P.testBit l = true → l = u := fun l hl => pow2_unique u P l hpow huP hl
  intro l hl
  change (F ||| unitNegMask P).testBit l = true at hl
  rw [Nat.testBit_or, Bool.or_eq_true] at hl
  rcases hl with hlF | hlN
  · exact hF l hlF
  · unfold unitNegMask at hlN
    by_cases hzero : Nat.beq (Nat.land P evenMask) 0 = true
    · rw [if_pos hzero] at hlN
      have hland0 : P &&& evenMask = 0 := Nat.eq_of_beq_eq_true hzero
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
      else if Nat.ble 1472 id then false
      else k (dbSet db id C) (Nat.add id 1) false 0 0
    else
      if Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 570) then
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
            by_cases hcap : Nat.ble 1472 id = true
            · rw [if_pos hcap] at h; simp at h
            · rw [if_neg hcap] at h
              have hidcap : id < 1472 := by
                by_contra hge
                exact hcap (Nat.ble_eq.mpr (Nat.le_of_not_lt hge))
              have hok' := dbSet_ok (v := C) hok hidcap
              have hdb' : ∀ i < Nat.add id 1, ClauseSat a (dbGet (dbSet db id C) i) := by
                intro i hi
                change i < id + 1 at hi
                rw [dbGet_dbSet hok hidcap]
                by_cases hieq : i = id
                · rw [if_pos hieq]; exact hCsat
                · rw [if_neg hieq]; exact hdb i (by omega)
              exact hk (dbSet db id C) (Nat.add id 1) false 0 0 hok' hdb' (by simp) h
        · rw [if_neg hP0] at h
          by_cases hunit : (Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 570)) = true
          · rw [if_pos hunit] at h
            simp only [Bool.and_eq_true] at hunit
            have hpow : Nat.land P (Nat.sub P 1) = 0 := Nat.eq_of_beq_eq_true hunit.1
            have hB : P < Nat.shiftLeft 1 570 := by
              have hle := Nat.ble_eq.mp hunit.2
              change P + 1 ≤ Nat.shiftLeft 1 570 at hle
              omega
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
  (List.range 23).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))

private theorem initDb_ok (cs : List ℕ) : dbOk (initDb cs) := by
  refine ⟨by simp [initDb], fun k hk => ?_⟩
  unfold initDb
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp

private theorem initDb_get (cs : List ℕ) {i : ℕ} (hi : i < 1472) :
    dbGet (initDb cs) i = cs.getD i 0 := by
  have hb : i / 64 < 23 := by omega
  have hm : i % 64 < 64 := by omega
  unfold dbGet initDb
  have h1 : ((List.range 23).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))).getD (i / 64) [] =
      (List.range 64).map (fun j => cs.getD ((i / 64) * 64 + j) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  simp [Nat.mul_comm, Nat.div_add_mod]

set_option maxRecDepth 16384 in
def proofWords : List ℕ := [
0x1512a3c0020850ca3c002024eea3c001cc47ca3c0015a476a3c0015445ea3c001423c8a3c001063aaa3c000f4398a3c000e82fca3c000b2212a3c000640fea3c000104daa38001be492a380016a40ea380011c29aa3800092,
0x123c0509104b34a3881700d3ea48c720e93f491548a92526000ff1e226619c2893d24805c0a1382340a04e80623e2841ea20068818820300206a09b100524a44001e12663582d81f03658cb08580867bcf600041e63c8509d,
0x123c2800016c1da1dc0f82426a4040b81027240c000ee1aa2242d8a007a0191089e0680a1029382060c00b8103524dc808243480b8fb13c524a44001e426644c6a85b03e048878b9076024d68ba0486a41820517c0d11083d,
0x14428141e83054a6a5520245426907202e01a7dc9e9251cca49488003cc4cc8885b09607c0910f1720ec049ad174090d483040a2f81a22107aa955213d24a14551aa1544914fd291524000ff1330ce16c0f8282342780a006,
0x1096048880b8076024d68ba048698171f50a24f00b9380502fc8e03454a8801eaa8524000f295f266444768d511219c2581f0964847181401a48c7205127805c9a8243520c10283444247d49a91000794b71331aa22425834,
0x1268a4549000438868091101700ec049ad174000af8d40ce0d51003407a2fc5080900c2e04e8120504409d03b02e6b49a8ba0486995193c0a2a849191a524000f295f2661d03385b03e034720e30a212c92121526000f2876,
0x12ae2cc0d0082b82d0001b21ee26c1682f3f87041902622c3b80980e40245c7800034049c6f86f0a6aa552137048ab0d403040c2fc1a22007a47c0a2ab554a9d221f91d01555312f1983186009602c02c051331a0310628d1,
0x135e69ccf8d90de14c0b8484ce688238233706807502501c6e87a0003746bcd38d90a60cd0f12609205445885008ac157aae3682bc129bb25c3d4001bc24e3dc6f8d91361bc0b8462544640a8131082040019f0fa1bc0a02a,
0x105a070b316804aac4ddab355cad0de05242283818a164140f1422482da448f52154d8001111f821837c4d81704a6e0cf84704699cd0848386098778ec0006bcd38df1b21504280402aac0958461e2038960f3094ac8001bb,
0x1382010178853f60555892615c0cc0421e16c3d4970af368000de1b622e3dc6f8dc1361bc0b81c2d65a82a02a4c4760001f732c3dc528492ba2d80d0082ac2c4001b11f026c16a33070110ad1d7034abcae000364654a589b,
0x11b826c0b84916c22c0400415cac158aae432111198383feae95c2af1ea4b8579660007dcde14b1ee37c6e09b0de05c131c11dc0bc072011e0ac00208b092ae47a92e55e2bc001bc22e3dc6f8dc1361bc0b80e1dc3c0132b0,
0x10648601e2460a89890d0444668001c15d2b4068eb9562247a8001f72964b4860f81361f40b846404464178133f6450192180784a523015400150428384c48680215a56c2280d2b72acaec579123d44b8001f737852c860df,
0x155e020001b31ee26c1682b08c8088c82f0267ec8a00033e4a08c86f0102d459849054878451d80660102212710a8640aaae252000d019725a3dc6f87d0de14c158170928784503300849c428152521190111905e04cfd914,
0x104aaf0dd92e1ea448001f737852c860df13605c2a2612d81100e1d92d4000fb9951f828c1921a4301101e26148c150b601c2d40a8592c057e22c022b057c8cd001123d4000fb95025a4307b8df14626c3e85305605c248b6,
0x14001501c2624648696102a164b016212d1e8128dc9b32ca2b8891ea586000fb94b2183dc6f8da13605c0a9281080cc0221d116000da12d0f605c131c11dc0bc072011e0ac00208b5802c8152c24647fc1c2c157a6ccb28ae,
0x156883818a100a4a0c2a2192d6111612154d8764002223ee7acdd9951f837c6c86f02e3bc1300e3803c017abf3f60c90c03c48c8002a0384c48c90d1123d4000fb9962964306f8511de098071c01e00bd5f9fb0648601e246,
0x10a8705410260a470d0884806286500a6741aab959847568855360004447dcf59bb35269ca58df1b21bc0b82f3fe7041c0264663b82200e43280479aae5661295a2b83746dcb30003ee6ecd794b1ee37c6e0d90de05d572b3,
0x10909a0d0ac90466f8dc1a04d8001111f737652c6f8de1b233c378172d20a80e2c72d6b182a0eb50608c291a142012018a6841cb24df1b834059c12ac858a4490aa6c586ad4002222964307b8df13605d198380887fd3102f,
0x157a8715b9b415e095659b90943d075ac608875d19ac35940e0890004447dca694b21837c4d8172500cd5ea1c56e6d0578255966e4250f41d6b18222330705680d1d72acb2961ab52aa2241123438a66c89000444848860c9,
0x141a9a0188484226842902337c6e0d02154d8001111e71bc33d672b73682bc000f81b826c3c8170a89892304407886d0c0003ee64cb292c0887655c02a0007dcc98f91ee2940a92810a0cc0221c114000d912f0f205c94033,
0x10946e4d98255a8b4c7a0eb01c4a4782bf064b40fe15d2ae0bc0d2313fc565669c11de098891ea000888fb94d2183846f89b02e5a00e2cf2d8151412d22ce001111f73263e46f0cf59eb44b30003ee64c7c8dc1361e40b847,
0x15a022c1900457eac0891ea0007dccf9292324307b8a31361f4158170647f15f82f40611894ad62bab400d2312b2448f50003ee684a612d22a4304d87d02e8782483359c49c0a8003664b43e87902e8782483359c49c0a92e,
0x131610820a5f4b86512a2960008b0c098017a760150441668640403216a4596b01325245d6c1fc05e8cd002bd070b5c9704a1e83c4070ec0466e4d999e2ca2b8890003ee5348a90c1b433c4d84f02eb093102a0a82c930ac0,
0x118a084c8177056078ee17c07c738149d308a634c2264040178ee9894a26202083f152298038a2058974f4296530a640023145c5d46282900219c328420749792029c0008a8c580103c5f0bb83e04276cc8183056080f01df,
0x10008a4ef9802ee4e45e88b00e2a451041058974f405d5b46241018814ea64002293005e85e8a85b401cc38a60008b0c01780521153218d0bc0812898830674c149ce5300011897a2e0084c8177056078ee17c52c000ba0fd,
0x144e0fc2f2de28a060a00364c88ac229d30527381f2dd5c4634c51845c26512a29a530001149df3005dc9c88b0ba97d2e842082780ee80045262cc18fe06c8aca0045030994a285e44e0d51198e0a008127a4c30c0fd7029a,
0x100e2b426a734981412824d30e2996ea9d0008a4ef9781fa3142eadc5be2b426a734981412824d5c6b6ce50272e25b80e9760e015c010fc0d803c7d83946e1312ba54328a754ba9f536000e298011615c058014461401aa4c,
0x1056080ed98407c738149d308a8ac1b140030994a2ae631029c1fadd532a614d0004525dcba8fd18a22c209df3120ac1025c3b66102e83e5b8b796e8a731000118a292f45d47e8c507c76cc182b04077cc58414b8174542dc,
0x131c11515836280061329450bc89c1aa230a093d261865ceb94e50272e25b80e9760e015c010fc0d803c7d83946e1313905632ab7410a98534a5d4fa9b53c001149c51fa3146188b0ae02c161e814417403a5c152104ef989,
0x14a29383a15103253148000462648bd0a90a088ce403504e5ccb829700077c9c8ae08a998c685e04093cc3000462664bb0bf03a5cc380350048a03a85f292061131450e85440c94c5200011919215222c1f1ce3080a4101d3,
0x10826241024d30e2981faec5d4ba4ba0571fc03c7c9d10720a51c9d030a1301f2703bc76cbd056056078cb9912f2ba03a1510325314ea9f536a614f296520001149c53243f46188b0ae17d1507506a008b907003abad1285e,
0x1042780ee9da31ebb54ea9f536a780022938a648c48c311615ce803e052610e88205d46194c0004625d8b78bf0be8a83a8350045c8380742a2064a62900006489c8ac0be8a83a8350045c83801d5d68882827509a2ac038aa,
0x10e8a7d4da9e52c000e299230230c5488b0ae0a40eaeb5dc8882827509a2ac03a4d14ca74001922f02a41481d5d6bb9110504ea1345580749a2981faef5d8ba4ba0571fc03c7c8393162a91c8410989713805d0ac980cb842,
0x11fc7282b8272e85c4b72f2148788162db4b679978253326101720740d29614d29853ca6d4fa97532001061c532422c2b81d2ec1c02b8021f81b0078fb0728dc262720ac6541097903c5e97798b0822a4038a507ebc5762e9,
0x1534a614b8004545dcb98fd15422c00adb5c6950b89ca04e5b94b8003005dc5508b00288c2803549889c1f85e5bc5140c14006c9911584531a61ce982005262ce71830820f8ef1db5ba0acc782132e1593804c4720e47c80f,
0x144e0d51185049e930c32e75eab74c78213261017a0694b05c4e50272dca614d297000830bb8c515422d1185006a9311383f0bcb78a28182800d93222b08a634e982005262ce71830820f8ef1db0567896da5b2e27281396e,
0x132e1593804c4720e47c80f1fc7282b8272e85b834a5853aa794da9f52e001061c515422c2b9930800856f98f0bab956e0ad09a9cd2605049a9414e80045277cbd97818a0f8e7184052080e998e08a8ac1b140030994a285e,
0x101e1b80107003abad110504ea1345599300e100522543c40b16da5b3cc298c3a4d53ca6d4ea990008a8e297b2f02a42b807002080c59830820f8ef1db056b74c78213261012a1e25b6bdc5400715a1353985049a61c532f6,
0x10008a4c297b18c2f41018930a1041f1de3b6000c296f2002f47c80f0721b91c8020981c13801d0acbaccba225ee14126a9b53c001149df38a5ecbc0a90ae01c1018b3061041f1de3b60ad6e98f04265c2b2700988e41c8f9,
0x131eba010993080b917eafc15401c5584d4ea8917d2f94a061c5329d000714bd97815222c2b807002060a41460be1791422506a5c80e8770e20011893d15222c0605d4c0970210413c077415afb4a65e82001e328644bca96,
0x14505241a81844c51577aff2f4078bc82132a1593904c46e0e47d80f1f815cbb01d0ec1c12c2f814aa594f29b53e001061c52ec4f46188b0ae028038a91481041625b3ccbf0c203e316614bd01e2f2a654b0002f631860025,
0x131e084c71ce05274d4c00033c5dc628c31160056e83e31e738c2021052080cb9d331c15822a704561301b2392800e40c0f94ca51407afd0dc0098018607e939122fe5f096034a9853ca694d800418780e28c311615c0385f,
0x15d65cc0e8705f000118a0c3be714bb8c311615c052285d617c0e8760e00083700f1f20e51c84c4e0158cbb0208a8ac1b14928006132945536a794d00046477ce29771862a44585700e0056dae73c4618158203b66101f2dd,
0x13005dcba88b44a17971a27448bf400231452600bb8a9116030159e23b6b6c1f2e65ba63c109970ac9c16f04c07e8e5278390bc3e51380f5fa1b801304606c057f2f84b01a54f29b000830e28c311615c03a510bc0fd12b00,
0x10be8a0a4835030898a280046e8c89e88b5bab881f18a308080c330739c0a4e998e08a8ac1b140030994a2b065b6b912a19408064d82afe5f01c821af34b01a47b9ed530a680020c38a4304598a5c4b817383f32895000229,
0x1538a6c001c52f85dc5488b0ae01c0282c3cc2902e8074b82a58530b4c078852a990008c4c61761828942f2eb4a2938002312f42b8109902f20ac0f1da2f4a5800170202304159dd3b61041f18b30abbc002313065d8b7901,
0x101e3f02b97603a1c0012fd44e17852a4f53ca6d4f800462714bd9761862a44585700ec2d779df316104548071480b12d9e60ba9081d06300297c3384261a2941fb0c6125cc0e8760e00083700f1f20e51c84c4aa948c9299,
0x1202314619736120743b0700041b8078f90728e4262700ac65c1097703c5f01f1ce3080a4101d331c115158362800613294561e6194da9e52ca614d00038a5ecbb0c315222c2b8075dec2d7f9910426542b2720988dc1c8fb,
0x153ca6c001c52fe5dc5488b0ae01c029736120743b0700041b8078f90728e4262700ac65d889ce05274c22a2b3c40d8211400cc06181a6528aa6d4f298534001191df38a624bb8c315222c2b80707c76d6e82b31e0840016f,
0x11f610c078720d8c4c7b9ed0d69682c3083e0a654e29e536000e29772182a445a5e084bc129993000714c918b2fc22c2ba5e084b98f118f622084cb8564e01311c8391f203c370020e0075862de6249381fb104a664c2030e,
0x133a22c1b22b2801140c26528a1791383544614127a4c5cec092f06631e0854d0003be620bb93918a30c45b0b5de77cc584115201c5202c4b67982ea4207418c00a5f0ce10929040628c34ca8564e42942603f46ebb01cae9,
0x111615c1aa274461782824f4980fd6f3173a60a4e73113c41098b1974a664c2b0404e0954262390723e4078fe39415c139742e25b98a8f74b4161841f0530a794da9f52e000e297721822c1b22b2801140c26528aa6800232,
0x10980f93817a0ac078cb9796323dcf68a649ac60f126053aa6d4f296000714c617321830c5488b0ba970f30410582a8522990008b4c082a5fa891742f74b6104c59de0400acc199231ec44109874a0000e2978202314618a9,
0x131ec44109970ac9c05404c00e8e45683909a3e53980f0a03f8e505704e5d0b731b3c43dc5318749ac614f29b53aa7d4b80038a630b990c18622d75a2203a14038275004134390ab08601d78b1a0dc03c7c9dd0720ad1c9db,
0x10221a8828585407bd4a80041e63c85001084948f0840056650c88003165f47e8c607c76cbd02b03c644bcaf739409cb72fe0e4979291e00cc10c2131463894cc98f73dac614b297000714bf17321822c2098b3bc08015983,
0x1062844292820a8989060440788650b0323f80bd19a002b67a8f9a0122c04c8b9123706f8e3235000850fb9a02a04306f0170b6b31459f3000848860c90ae5d87e01d01e1c0368020e410cf70f853e000c790e15202c31001,
0x106284506052078a09230542d8c91919570347a8b39b837c0010a1f73264306f09b12e05cb42cf038000fb9931f229c529c2090b55362680b611d09a0d3e67191a8004287dcd492221826c0b9c2090b55362680b611d09a0d,
0x146a7a90091602645c890004286ccd010c1bc05c7782601c708758485a89b13405b08e84d068314228302903c5049182a16c6482c8040b409257992a312b20e1911ea3e63c0581673706f8e3235000850fb9b33404306f017,
0x13e27545d04505c7e0fb0550a23a4730cd01a02c710de19212c0f8da1a80306d8534fa60427a811a2a4c0021c3e2784ea91308a16d5aa8b38a1651b15b3e6001099f82a04300b8384628002202f4347f01921607898d24326,
0x12c244c7708908a0dc0f81d0244386403b016910668003f85843483d0183686904b03e3886fa930002e4260450163386505503e39c6f0003f62e42503d05c7e0fb0550a23a4730003f67848984e0a69f46d84f0186086a000,
0x113c0a1978c0204a48001f12c24d4898890b81141a81f03a1686827f016ca8658004367c45d04507a0359632d0007ec5c84d08a0f406b2c656cb996b2a218058990cf0b4ca4498051882380513b1362600b806272274001f1,
0x12263ac4487f0d21382283703a0d0988bd02c024860b8178814181a95220006c07f0d40a09c91c02e0509d923000788758890ea05091aaa6563999832d662cb86301221a2e00b00925e2f41a0c54420281e89a12ea940311c,
0x119e324630003e21fc3484507c0dc0e80511c24c0532918a1689981621a048720cf18c035970e80007f0f89612261fc3484d08a0dc0e80511c24c0532918a1689981621a33c0932e21c0ed2232b666aa9968e61c0000f8961,
0x1204300490bc26e698d79b240a0c0d4a910003602e045670cd4001f12c244c758890fe1a42283703a2380500518a24d98b2a660cdd9b0003e25848987f0d21342283703a6040f84f65424c0288e014a046285a26605886812,
0x15023442d13302c26c660060aa280fc83d05c47cfa8140a2aa9968e91cc3814900042e78ceb9130fe1cc2704503e47c1e814140aa9968061cc3808d09c130ce19c80a524000f89612262243f86908a0e41b81d672cd04cb32,
0x167acf09e01727046949a9200085cf89d72c244c768ec1121fc3484503e31998812268434001f117421034845660cb86301221a0584d0061420f5529250a239006b2d524000f19611da2e43f86909a1140f81f3003282780b,
0x108a0e40eb401280146189611acec001f12c244c768890fe1a42283903accd5532b1cccc1970c665a0499f10d02c2680309e050cfc002173e275cb09131da2243f86908a07c068e41c414425925244a941e8a100c2680b33e,
0x13586a4d31372022494880028a3606a84f5026002d01f1a0328058cc0aa250fc8e000a0b80688d3ea3907100a0a212c4c125244019528a007a88464034546a980913225e42c4cb41548a4d490003e25849a9131aa2243485b,
0x14400d05f80921e31c5c0ba1fe2648592f5240006a0800d41140a2ab5543999832d19602c6605554c4bc858990007ecaf8800ee16c2283f552a9cfc8e80aaa992192f2162641db3421ed0860aa4020ce86b20506e0c0d91af,
0x124412c728e201a3800fb46502168680ca23c02c1e8e71988842a8344882f9560091902e4093451746c0992a625e42c7f899526a48000d51a8200228534fa3742780c300348001ed3b22d822814556aa9539f91d0d108f83d,
0x11323fcd82930003546a080028aad552a73f23a0001fc2be4cc3b8670b607c2893d246a900a0e554a4780683d1ce8842a8344882f956009174a989790b1fe26471922096365a3a925260006a8d41000d42893d246a900a2a5,
0x124412c728e223ca4c0016c1aa16c2601f01430c4705a00aa044a8004327681d81901430c4785a00aa004a0004367601c81909ea00c005a03e3446580b198155a490f18e0485cb484fc4882984b1b836469b4754c4c89790b,
0x10ce16c2581f032a915293d24a144fb02e3f4154738e401ad386434c0244cc86016136260030a00007ecf696c21e3543f8670b612c0f81919407c05b461983642a84b1d238c702930007ecf69d909c1042893d246a900a2a5,
0x10244d08681613425c030a11c60f425b4d1c437da8293524000fd9ed2ba43c6a8850fe19c2d81f03205c9e13a0a20a09191a028aa87300d1ce1552283b21e0488681613a2680311f1420f5a7a920007ecf695d21e3544287f,
0x10280188f8a1000794b70850ea07c0b93c274144141232340508f83d1402740309b02c430092aa2207dc1d82e4887e474351524000f695d21e3544287f0ce16c0f8194fc13c299801b807d980cb0163302aa4507643c63b4b,
0x14fed182d0d91a212da70e31c0a4c002193f67b4ec84e09638c6c80d68c3780f98109e9fc2d34c2660584d89800c2801eb535547dc688cb05c02cfc8e819aa4d490003f87b4878850fe0f40f81902e4f09d05105048c8d09d,
0x112e0185083d6acd51490003da43c6a8850fe16c2583d03e0642d27f1a013c059821960010d9d71740f5522a527a494289f605c7e82a8e71c8035aab4c2660584d89800c280001fb3da5b0878d50fe16c2581f0326042781f,
0x10a66006e01f65a37c001ed3ae2e42635918cd48001ed2ba43c6a8850fe16c0f8194fc13c299801b807d96b576964d00b09a12e0185083d69a37dac2920007b4878d510a1fc2d83d03e065a9aaa1cc035963576964d00b09a,
0x11722142d83d06e0649e35c02e4e814103020309af35d6b60010d9ed3ae43c758b910a16c1e8370329fc2785a6983100500043675c1d837032cb0fc82e01a7dc730003cc43c5c84b07accc28aaa000794f18eb11212d3f04f,
0x102030466b4b016d5c700cb6c00010d9ed21e3ac6a8850b60f41b81902848c91051096394712930007943a84c0a248c7293d0280355211b24438c1404b208364083461bc2546081f00ad2cc08946bea4c0021b3da43c758d5,
0x1188028481a43600010b9f93ca3503f8670960ec1b82e3f47d82a8511ce39006b6127aa908d828208d54080cd18202c052ad50234462b620007b4878eb1aa2142d83d06e064171fa3ec154288e71c8035b093d54846c14104,
0x121e0281d8c148a0402a9043f20a0172a43ee4f4002173f2798ae90f1d63543f8670b60dc9e35c02e4e814103020309b20ff26a0010b9f93ca3ac6a07f0ce12c1b9f60a20b8721fa01a155aaa445582e40910c02c4d1a605a,
0x10008704086b07ad6dabb4b00086cf684c07a0e40cb67686000a28d50b44cc628160144346081202043c8203b0509148d8556c23a1b2b6619e33063363138259ad34a3606b4d21351fe240120001ae3540b13321a168090c5,
0x13504381da4535ca49488003fc3582027c09eda5a5b6a12a0144680a2203084d097076040032431984084e0550507e89d0a105c05c1e9f52764788d8516c22448013634a6b8728e8524000f28d6098048858c702c02c9a0d1,
0x1180019530a11320f40b2202600d1b693418a2ed030303504381da4535ca49488004387f86b0122182e40b00925e2f40013410619c1980a18a3004b85a54c018509321320f40b2202600d05e80921a2e4090d018e2ed03030,
0x12704681e8281402749b36f524000778d60440184e89b050db4822a10203004b00a11e0144984f5003102d36e30407c678c9016db08703b48a3382a9f82764e0170173ee4f5b58e81be2445d90026c694d70001ac13005097,
0x10b40ec9990e18c059b692f0688801e8a11362ecd72060606a1b7b686e4a49488004365141204b1c63640680c1bc3486b837356dbdb42930005145b0534fc36c2780c30234cd88d706e6adb40003aa5145c13d55405c0a11f,
0x1014dc04b9006d0315ba80028a08882370020018600960143104785a00a9fc49b746e62448036800086ca28556d8334058cf0b4a007384f01a608700cb03edc5b7b686e40010d9d528a154738cd01a02c700cb03edc53fa45,
0x132ec74c98560809c12aa5a0b0c20f837953c000e29c4218505bc0001180185089907a05910130068db46300b6eedd89a0d16ea818181a8176da149291000514068e71c01540f8cd194dbdb936e6eada00014508004060104,
0x13e0a654fa9e536de4001c52181092f9e20ba0ad2d9dd634ded290403266400017f1880a802aeb444074280704ea0082687215610c03af114c9354e80031e5e054829016004338630840e9302425380011718700a63d6e821,
0x11641241515e2b022c0d0042b40e1940872a6088ce859642665bf0004267e0a590c1ee0bc0b9dd6340adbdafb4a4c2d7e191042799be82c154291be1740ae3f83700f32a3e42b0394e48e42637a4b41ac2c187610c607b9ed,
0x141c16c23a6a4ce0010f9ac352484130ee37e038178f34063c82504625a4a80a926066874248b40102c81515803445cff95a0260e0460861068d9bf95304471cce8591606d4dd912642665bf0004267e0a590c1ee378040b4,
0x1090038e20ef04ce0c7a04a25805493833438124ae81a2a645c11013118224430833406d4dd800356464708de19226c3781808c8087902f01c6fc7680033e4647005105e808df8465683c9590003746bcd399f23236418a15,
0x11e82142338300845c4081322c0c9011fc05e6fdc2b84702800ad83846a719c01996fc8281e1f33d4449241b837675d0c8003f0650a590c1bc679598234d0688242ae3883bc131a0376000d59271c237c6f06f02e08cd10ea,
0x1022518838180365203d85f0065483d075032008b014b0e6c80f89893baa61bca95528a400022f3045f4870a90161791294606a061149480be5483a81900452c39b205fa8902825049ade5480003b65e0870a92581280a92b,
0x131cc5d83040714b74c49dd4b6a61bc800312608be97718a2a40602b3c4640210214a4648001892f83f46286a0b00052c068080c78ca00041e5f47e8c60021a82c0014b01a02031e328b741f1ce3080a4101d331cc5c3005e,
0x13e2e30f7295000438011ca5ca09d7a16e71a101c53893e27752da976f2000c49822fa4381500171093dc583f70e29d3984d15aa74001893045f4870c51520a80c94b0f410c0195f0f6a414a0003222781f1ce3080a4101d3,
0x13045f4bb10e5fae211385e62ee456eb8971e7c4ee9896f2001179822fa4385483e39c610148203a66394c00033c5cc5db8849ee2d73af414c10003b8a71c2a12db8971e774f8b79000624c117d21c06cb19070b004434860,
0x10ce10000a540d0000c617d1fa31400b872dc9cc1384d3942b572adc5cee4d8bb910ba97dc82dd71296cee9893e2e3d4ba9d6f2000c117d21c141119ca06a09cb896e72489c2f24f498c5dc8add712e3cf89dd312a5dbc800,
0x12ea43854a5f0ba1096e1e072cb6dcc38f72e0011897d2ea438628a90b096035040002950341f171e000c617d21c9cdc384d07e2b453a9d0005d4870a905409ce41ca70eb9573adb72ae3d4bb790005f4ba90e1fa31454b8a,
0x10bab71bc8004628a4ef98b2ea3141483544e88c2f05049e930002313be5d89c85f2a41d40c8022961cd901485fa061139460bc93dcd3795200011897d21c2a4161e814417403a5c152b898f39972eb6dcc38f5320011897d,
0x107ec1dca2db730e3d2839f532de40017d2ea4382827349a1341f8ad14ee79ce1ca04e5c4b739b52ea74002312fa438161e814417403a5c152b898f39d5b6e61c7b9c39409cb7171736a654b8004625f4870295cab9d7125c,
0x12ec5cc8705f2a41d40c8022961cd902fd520de4002374624f4870a90628550585b0787c8f480043e59c9090a5bae257118a722080c33a031cc5dcfadb730e3cf8b790005f4870071522882082c4ba7a02ea5f08494853840,
0x1056104f118b5b696c102e530e000ef9781fa3145d801316104101de3060ad889e25b696d729ca30e09d7b16e71e1612c9f131e084c9ba152ede40010e18a2a8e539c04e5c4b73a3290061139460bcc5dc8a4f30ca5dbc800,
0x10925744601a00854c438003623204d81562ee9d813a871e64dd0b79000438629e2622b6cc1ae574c728139c870ee3cc7821326e85d2a970005e0870c53c4c456dade5ce0fdc7ba45ba63c10993742de4002312ee438629de,
0x1030de40008f11a0454a8000ca185692100b6e88f902d756668113aa4380cc938855186700a8592584ad1b15b0941181c0f41d6808ffb8305e6d4dd9bf38a000cf967296464858e01bc9c02b04c32e959d4ba153c000e390e,
0x133ac1dbc800452600bb9755fade40023127a2a4062e96f200119192152b9dbc8004525dcba8fd18a15d4f8004128142b29e00080cff84d53a000e69c9074a700015b2ae0b14c80020e40c13a970003a4728195200004a893,
0x17787002902f424eec18a17416000f39ab33e598909151c637438968038b00b30af0006cc6e0a71360ac2426834611c11a0f36c678188254226f4001ea3564846e8cf0264608a04606480cfe80033e4a48d07162ede400232,
0x13ee64cb3965252120e19a304c08c768ea0006ac718cf0a0038768ec04c08ce19a20909a423a0e1e20c42321240614817a833f81501924642cb401e3be3786d8cf1133d67f9188003ee6accf94c242438718dd1b4e0c75826,
0x110e0891a99c0b2a2ccd05b7567d0f591300087d0a9a12324386f07948ef042a2632d61100e1d82d27f01502f1628c4ff0080702d4ad958092ea90e08c0660109388516059cda88700059ca69191bc3203e03242cb401e000,
0x133e3906f06f030f08110151124ad598467888d42cb2142c6641e37e3d444816ba241a11cdc3c3258129591bb00087d0a9af34e684b39191bc364298323f84581781340245c001a024e4643781322e208230042562180abc2,
0x118c004078fe0daed4011740deedc3a0004646482a96003610dc60003226345083846a56c2cb846427f8cc82f6fc7f016832222afc099c37864b0252b2376861e28f101c3a8cf02334068935a6809071ce21c11de20c001ab,
0x13d017454a5f5c41096d8682a4005d786a2961cdc4858086590b09ec3def24001872fa5dc850c6144004038a71440fdd89863d00802e98a15297d710425b61a00086a712160b23c7790639dd0f63d87bc0023230e5f4bb90a,
0x101e3f836bb50045d0378001541540580f1fc1b5da8022e81bd7603f61a108338010d6c7ca5baf2981d1e3bca7923d8f61924a4000be97c2ee428630017605b8e53b8738009140750be521d722728c1792783f14e01c513b1,
0x108401d868a507ebc5be82179cded291920801d0a5baf298bb035a5a0008c5081922fa2a4159dd5f6c685537c30e0fde6b0b32200118a2d31e5f4bc8c61822a405b1a00e77454b1e614c3452b0b32200118a2d2fa5d8630c1,
0x10348ccad8383fe0bd0c9fb3d27c8e09c40006d4d094b250428720990fa9216a3c50b69ad3404834208c7580e1e61289681524c0ccdd9b53403bce09c438e0010e9a13264bc7c8e41bc3643eb0b5de77cc58414b61752f8a9,
0x1464760001b532c52c4c82b03456cab0385708c8222610a8a102921006283c239bd36e598001f534a65ca59231b82653384808e9ad07ba206284105852078a11242b837a6dcb30257a02b8040b343a2d4150493b0570ab044,
0x12a84608a82202623044886106444f48ef38871c0010a1c831c0c26b090e8933a0d0006bcd3167214124ae0b5034020ac0b30545a40e16d0a8984eb8447a6594570003ea6d4cb94b1b4264040b51661241515c2ac068ad838,
0x10a605c0a92d256128230f31e003875823376680001a11bc3343c85305475cac0b2088068043d32b82d024a1d0664980a92d0943cc070eb0466842426808e6ecdc1b53402c012bd27aaf5123a0b07886d0c0327a28d02c99c,
0x11bc29437813044670aa8590348d0ac8382ae8cd920443fe86417bc4402acc4181310e204779c138871c001f737669cca8e41b229c5286f0280387a0f00941189712b5ac2d4040b67a86e4d98ae0007d4d09972963684c879,
0x14908610620d78a11d35a680903bce09c438e59cdc1bb37c000d59a11c83786c86f4660e0221ff4320bde2201000680ca94b2321bc0208b1061240995e1684500d00806455c591fc6480bd189fe2b22c0b38003ee53095919,
0x112e665bf02205a66cf58590788d50b8380648cd0d8444c2918002153e8654a592721232c1119b2a81640d28c2b0e04152102d01480e2832d859cdc1be000854fb1ac1f23786589778cacdedbda7b2988b605450414908831,
0x11681250e83324c0549684a1e6038758234d4685e31172284440988c112218418ef38e2c0d01b53706ec0014b1c8378378183361641128c2a816c0d1f42b00b4153863ae111318547bc0010ea153ea654a59272123e46f0cb,
0x10903bce208210a22c001eb35667c908e41ba29c4d81702c679598234d0688243813766e0d00ef38820802087518164cd9c700067c908e41bc3200b9ea05a0f0fa20a0b6e05460593360890c154064f4d0d3df7ba2c80415c,
0x10647f16802f4627f8001f72ca530939190545a0ec01c088599188250706f0ad9580a4f89422632da01043a350b266ce3bbc344120e20003f06accf9211c83746401743c0cc24926168055de9b425c095599bc0a4ef1341a2,
0x13ee69cca16329649c7c8e41ba26c3781743c0cc2492656c054da0af25c095599655840a8eb9570880691995b070f91312470a8f8d2320a1de54c4288b46a164cd9c7788208020873829a0241c40006acb21271c837464017,
0x12b654d343e5778688241c47c6f104100410e704001ab2a049c908e41ba3200ba1206214905a825a015019262434110001f73d265cc99272420bcdf9fc5760c812ab34305941e01c48e5b0b5054054984eb8ef388f10e0800,
0x1518164cd9c710401043be50007dcd59271c8374640170264588883205a85cf50002cc49c8686f06486d0bbe77c88c41c3e87c6ef11a85933671de208200821ce09a2090710001ab24e484720dd19005df32317ce55c0d233,
0x17d8165f099b2da98d421e941471c001f833e590938e419005d243eb078fa8fa05b426fa5f288200821d4605933671c001ab24e3906e8c802ef98ab8440348ccad8387c8704a9a354d0120e221a0648601e3ea3e816d09be9,
0x102e16df726a3840010f9f8358424638171100101108133404dd59130004386386f02e088aa99956adf8169f4000888fc1091be31c0b82a2d07600e0442cc8c41283837856cac05256a844168313e883c2db814d470946235,
0x17e4828f4a635083bce21c70007e0b21271c831c0b92e566ac0de0040a4f89de3f14d0688243f02aa088ccbc46fc7cc8916d5083bce09c43d2828001f82c849c860e418e05ccf2b30466ecd00ef388000d399f1c83786786f,
0x11e83c02504625c4ad6b15d7b08d02ca8c70283c18a83422148de1b93663bce38003d66b0d09972423906d07902ea0c293d8378094db8477ae99cd0a0f0900c535a140b6a2d1a059108670aa0040444604119a7deeacfa02d,
0x124631c3805302e0387a0f00941189712b5ac575ec1b936646042004104000fa9972963683805302e094dbbf408e84907831428fd533a6a7ae68477800358684cb96724242c7207902e0b4fa3a20b60010fa1d2ce4848580e,
0x122204c8b0002964b0718c70de05c24a1e1680cdde9b404a6f0292842da000fc1e93664b46e89b05afbd9099b000848848c90de05d69a612aa150112842ae550293d237a095fbbd71080108c08234299c001f53ce6b0cb94b,
0x101c80878ad73fcaf4001f73564b4860f819e26c3e85302e8782483355e6d05782557ab65fd3bc3761289612602a4ac230f41e23adc19c237e3b41323538c8282c83c33a555f502d044fbcfea1822845c4288b7f222002081,
0x136e6f4001f735667cc992923237037be47d40e119be757e705e000e1e21188c8132220b5fe15a3ae0695795c09222c413ab008668aa8891084a45799f37a4a10f0333684987a84a3744b0001f73564846e0cc0f4705e002f,
0x117a0a9bdb1a3c077415afb154df0c383f7fe52dd7bcc2981d1e39640d61612ca531ec7b0f7b0b3220011897e2f2428630c14a4bfc212ef61a295859910008c4c497618c3042426b4d216c239f4426835f53e75a086c192bf,
0x11c637c678531dc038133c038e1651a8384666fc2202f4347f1ff321332df8cfbe457e448f50003ee6accf9932324306e0530021a83005875a5908380041628802bcc5e21d0001922f01541482b3babed8d0aa0008b4b7901,
0x137f0195c1d7808f90f51996fcafc9491215e598cfa1e0666d0930f50946e8960003ee6ac8c90c1b81e9d502211622424ac356c56c1c2350b271e02b21332df87a8003ee6f0da9ab32a52c860df19e0b47700e04cf00001ab,
0x103898d2416d2cc4b8891ea332df8001f83785348c90c1b808844baa009021578af37a5a00e16d2cc000fc1bc1b83244d81324cfe80a88b10a4b8dd8003f07a4de09b02cea81108b7fa125052b607856d0c0380647fcfe02f,
0x104cf007680e1e2119019c18167cccf8f5000844fb9bc36a67cca94f21837037a6a0b7019469bf0b20bd1a9ff070f915f8af33e7a8f98004227dcde1b533e654a7919218370378444627601c02a2b656204ab0788858b403c,
0x106285107bf508e9a933bc04140381e0f142e119dda0338244cf599f36e000cf91a21c42c6e0530bc894a303575c8a4a405f0ea009dc16e760890e50504e6ecc568074a0934530732a4ebca58003205e012a8d0b216ce326a,
0x137a000fb99529e464870dc0a616d45a6b0b2120e39c480b040df82f46a7fc1c20a7c80f2079eb3e867cdb8003ee654a79272324386e0530628510785b08e9a9338004426b0d39210889850d85406491d0b8003ee654b3127,
0x1062848292820a891d0583c42c7081902622a3b80980e22e3c2071fd38244cf59f436e6f4001f7234438858dc0a6098e39c20b21214626b4d216c23a1341a0c5090525048d02a03848e82cff9c00780bd0b1fb8227acfa1b7,
0x15081490803142883c23a6736e6f4002203584386e02638e7082c8485189ad3485b08e84d068314247010585205ef05412343fc75c2a0385709891921a8247acfa16636e6f4001f729e464870dc0a612135a690b611d09a0d,
0x1112088aa3d256e8d0cdab80b21111b2332b62bcb31b41d808cd099f5190553085448ea1029210062851078474ce6dcde8004406b0b3150232370aa3d20448d0cd85946c8cd23c143340f209bab3d63b0119a133e7cd4620a,
0x141e62cbe976012005c4add5c46281039131cb6c0020f33c62cbe8bb002098e39c00b20bd1a1fe07105e0b1c2518a1029210062851078474ce6dcde8004406b0b31191b87ee0782f4647fc001f72cc5388cbea57e4a5fc2ce,
0x10e67b0f78003205f4850a276201cf40a90bab892fbb6084f2d2904014eee41fadb834181d69070d100cf796478e530f615275e52c398003205f4bb90a7605b8e53b8738009140750be521d722728c179dd41949e61800239,
0x12bc5560f2ce368000fb94c1b83243c8172aeb4c0d159462000fb94c1b826c3c8170b2a34e305b04c9a8e100043e844d60e35c4e252e39d0ba9d4f40a4766ec4558a281a9420dc1a5b6180343ad80659083bc72a4531d794b,
0x13ec7aca612d1b60387a8f1094118961298426e8001f7346530860dc09e1189511702a04c4308383e448ccb7e0007dcd194c2183703cc0c43c1281992c25249889321332df8da1ba0007dcca94f2183703d00411621c24822,
0x125a468860db08e838db03104a848df42442616d362693d47cc001f73605309690c1b60c508a0c0a40f1412460a908c001f73d6594a612d24236c2495e1680680421d2ae2c819b2436a59c580253781494196c2b28c4001f7,
0x10008c4c617d2ec64985840802950f10424be1752db1a80461c0022d32461cbe9780aaf915fc263d4448001f733e5309690c1b68361204737c6e01299e0463b0073c04d0688240f108d075019c14687a8f9c250007dccf94c,
0x10442200208302646078846406704889f22b28c51a084252000fb94c2344286d8c70f476815aef3be62c208a900ec692d85d4be7842142914a0fe1424276419831b1f5d8f3de63c80e810e0e0f63d8000be90a32410186a54,
0x119a08cd199e090095359bb0b6129468f41d6165c19c2338098113d611201041013232119011c005f0ac96129108444f91fe468000fb94c21436c6387a04a6796a0233443b02400e4d83b60e85b04ca30e31570b2068ce955,
0x13e466026272768656172568545651a1c02561190102f3fc000cf94c2324286d0795ac224ae81a2aa000968cc12e1f43cc0004264d763cc0e8f21e39640b0966151ef3d83d80010a182e0c75826046710d180036067c8c8e1,
0x104c7082400035e6b4d39a122a38c6c82a3b05a02201c4c65b4001f83263ec528314208302903c50691c2a2632d61100e1d82d20a85880837c59c5800032658c918fb1bc0b42426b38416c1328d38e164ce02285f0b4d999e,
0x122a858f4bc107891c2a2310007dcf99a12ce5308585450491c2903c42483018a0d08e9a619c3237a6dcb30258629ad0a05b3e47a4ff2312b0068aa15938ea342c99c468000d094c2143646502d08c80c7802f01c700772b4,
0x13f0688a6272768130caa5685d0a81691302645c2312b02a49819885104879d5198092088ae95455e068b41580390c8b6c352b28c4579663687ccce8595188d1062820a4848de800440684a61261b845c2301340644df202d,
0x14d66742ca8c4683c48c12a86e001101a2298428129b3862b105a9660930c8af15811406802154110088cc04c4e4ed0caa5685d0a81691310604d0b114064868222632b28c4f9a1433a165462342304a8fe82f4047f800220,
0x1374000fb94c234438858dc0f604c2a28248e1481e2124180c5068474d2120d08231d80387984a37a6e8db99f04a6ce18ac416a4b8248152bc56045084034010aa0880446602627276820ccaa560270ba151e922256518a14,
0x1000880fb94c21c1b82488b2bc0100d0862ae0559221c24c59e120258726f0292832d88482a03148c8281e217064450408133d644c16c3886e7f417a02254460ac9fe4627cd0a000440688a608883e010430152581287ac13,
0x133c000dc8da1a213e1895816a0682495443823011033008f089388502a4b0251bb36a094cf42d1e8121c19c204c7020a02f2563c9193bb08d03c8b914102564ff2314289acce9c746c1654623422685c1e24686b0e8f99eb,
0x13d70d416a463d2000fb9a12c853085c312b02d40d0492a8870110337846d412c3c346120e10ed04c7020b82f2b27f918a144d6674e38595188d01e24686b0e8f992725a001101f736a59ca61191b61f0070f51d6128119b9,
0x100804c43917044118cca036fc449f243e42c214950003ee594b214c1961f0b4c320550f858c310102d42495e2b10fcce859518850f98852542c10e03336a49caca310008810894c1bc1f011154754068001b119626c4b815,
0x102620c02087044665bf1ea224214950003ee530860cb0f845c2301340620ded00410e088ccb7e2240b4f583c88291c2a21b2d61100e4323b05a4151f216216c044402ce2c04292a4628d0aa958000884a60de1381f016883,
0x10b2a313592a25a7f91a000440530918dd0f813c131c21dc120071a31d8000d68e31a413cd184887868812bbc37a149090314270742d80044287d089e737248c718dd09e9c9da04c32a95a1742a00070c8520308cf908b914,
0x151a0011121f34264c7c8e41bc3643c84f64e0b42cbab33a6684495d87e06a241f20b6214aca344380ccda9270008850f9a02983783e0b5093108af21c0666d4938004425306f09c0f811d06a690630ce1b1b704b0f2231c7,
0x1000888a60de0f84642301364e44816ba24908416a2d23441220ec4a2ba55c4081a0085544488525456518c4024c6cc199b524e3cc251bb25a7d13605951a8d0002222983786607c78a921342d40903acd080e7ae70477a6c,
0x14d484c0021e3d46bc6e91205aac1d58042566684484687e7ca24c480b71310e0338806d4429272545651a0002983783e1690550c858c430100b45ac44092660af1580450fe2599c0b2a34fa0852b28c51a0b04380ccda927,
0x142414818c4e4267102dc450008850fa113ce6e4918dd09e8da0a05987aa302dc4f1e4eec2312a3fc8d2269eb3e885c001f73ce6d4cf9662984383e07189c148e221277c0c5352134160010f1e733e5988a8dd0e2688243bc,
0x125a3746e21a0641110b263079094f502d22c44d1880036059ca612d21236c3943f2bc66824bab1140b402112104000d990912e1c00bc5188e3c22820b5040f21a9f43d60b61f4432544b51a44d0007dcda94c21232c3e071,
0x1344120119c41d4098073831e8128960152563c8232023800bddd8003766accf92922a3443d87189c14a169bc33c0962a9c005eeed0d04450898cff231000878fc19f2984b46e8712bafe80d1588646f4b3159462000fc14c,
0x10b60be1d2022b27f918a3416020c8b00043a688a60de0e40c90d2160880f131a480007e0c9965256120d141d5a91293605b518164cec3f2bc1244500410c054948f02b28c51a44d1044600021d3ee6ccd014c1f23786c870,
0x133e530860e11ba11993c5a23222c020871060b6221982260010ea14298378640720b67c94682d0b2df8ce19900087d0890d19401045887092088af15516806804157164b522ca0b062841691a23381202cc1d51a9b10a9c1,
0x10463bc7600043e844d78cd0a8120d141d0463bc7600e1e8128dc99e25c0940ac222523c22ec5c05a2162200433021c419132329b0e305951a16d1a00043e874fb94c1901c8d9c2704b088768263820bd010463fc000fb9a3,
0x1382038178f54043c4250462584a5699ba8c07f91888323255cae81a2b20010f9f735e530850e11ba31c4d8723830c0130f01da03a2f8f40944b96b1b936667a160254680010f9f73666bca610a1c23746d8c702e120d141d,
0x11e03cc779c438e7f10102f382098769c63fd18800222428530282100a4e89422485a66f4129577af0c00d0842aa010113d610466009c442225651899c5183a87791908c808179c104c3b4e31fe1e00010a14c214140130ed,
0x12b28c40021e3f067ca60dd1961f438c0a094095591b38acf915f9ea2244642320205e7f9340484d40010f1b735e67ca694c2324306e85381412812ab278a6f02921141c0c50503c508861f203257e7a88902d42a7d11aa8c,
0x105a7f8f900043c7dcd099f29842c6e87150513e1abc18ca669d59eb05b190d00233441213505b8c71889591908c808fe02f388704778261e63c0768ea3fc8c4e32355180010a14c0a05621943f2cc214128154386cc93456,
0x105a46489c693e47180021e4287dccf94c1ba095dfc3905b174408f21de0bc0980e4044a88c0f18d07f8e34663e484d3500043c850fb99f29837438be457e7a8894674061180021e3ee684cf94c1ba1c54144f86a0f0f5c3e,
0x18d67182cc5b51a9b0fa2340008890f9f733e5306ec6083e5744201a0085544482210466009c442225640021f3ee6bca610a1c2374648718c2554168228bb1788ca6c8b67d0e346a0b2a351a00044487cfb99f2983743945d,
0x129837412bbf8720b637a1a77680c4082f026808951188d07f8f92134d471d1b0598d48d00021e3ee67ca60dd0e308210c6e0007dcd199f32a53ca610c1ba6ce138250007dccf94c2183746dbe422880c09c5d3d444816c6c,
0x10b67c816c5b2268d00021f3ee530858dd0e510e1781525c1287a00e8bf094dc9b333c0960f88333204dbf1f32245651a0f022e4a4001f7340530860dd781088cfc6e05a46489c7038e1663526a3e416e36a3400087cfb99f,
0x13e44b42dc3c4d868e3a0138e6564781172531c8d980043e7dcd014c1ba368fa45b0b71b0f945243c0cc93c2f02a4b8250f41dc03a2f9594683c09499e3666e639c7200087cfb9af3405306e8da8c2718aa859044a353645e,
0x105a66089822026220414775886ce3b08633a0542cc47518850aca34000880a610b1ba1e43684f2bc1261f88a008000d98cb12e05c0a84741a9a418c3386c6dc129fe4289ae1d1c70b2a311a0004405306e8d98a6b1043015,
0x14680010fa14366680a60de1b21c80ba6808e121eac1d49112a2c1b804b1e53605b51855c2c81a1e0674aa8843e411a3b8048a6460411594628d0001bb36668ca60db0e005c7a00e09517cdc99e00087d089bb35e36827c44,
0x14228302903c504918001f43d6594908492bc2d00d0082ae2c8001b31f425c179138ae0b50b9ea0006ecd599f2cc454848d10f6f55240475a89a0d104883b128ab81a2aa0893645c0b7168f902d64e565189b81e04a62d913,
0x1000844fb9f633e64c8a9091bc1edbf19905a089f78870082180a926066874458003684c4848cb0f61be2d8227df0e88c08708c0109588602a4981995543a22c0d47d2aec911895916059cda8004227dccf94c1bc2943d831,
0x10008750b1632964347b8de0de0a8b4ac20385ac2a0003ee7d4ca8f714e0c50820c0a40f141a470007d8f5963246df8cc82d044fbc461530931f64011808c6750185905e8d4ff8b4070021198b2088c905816736a98a3f96c,
0x12ce52c9490e2163783c8474d0f54241c480a3ac071a11d4f5e428f208c460410132226d4dc1bf402000d896722c4286f07109287446033008498420003624c43d015432fa82203c4c692241c824288c82d83851a8d8b39be,
0x1104570da8002324386f0980e0111192190700c9001fd00065ca5929234684243d73883bc1326b38af0c2ca360707fce002f00084cd094b232454870de0f29ade184838e712028eb01c684753d77583c9dd846226000d099f,
0x10a0098e10ef090038d10eb5a8760222190649210c48b4d816cf900043e65c9490a1c2378278261de708070481d69a169047420f55d11b84d816cf900043e59c850e11bc13cce488044804cd4877567aca99592244548c485,
0x13706f8ab1590003784c07090c8608b0323f60be4702d914564891152312144115c36a0008c8de1301c0d08487ae7107782638a1654626b9188d9198383fe7024680034252c949182143783c8f208cf5c780ea0006846f079,
0x14c67641c4894002c0b39b83766f841813223210ac9e92ac7c8f88584b30a8f7800252468850de1301bc131c53861642428d4d816cf938105a840f5a140a40f24128348f20d1aa3242c98c1c032912800fe9c191e45489167,
0x10de5740d47b2aa1663c82251a9b22d85b3767c8cc4443e21612cc2a3de20c7823400087cd014c2143784b87291c8089482f57f244ac9fb064458099110004a4850de1301bc2dac915c8510700838b208590599060a91aa32,
0x18625605a81a8ee5504402233a1654621492611a2d2343d27c8cc444106464001932984286f0970e50c4ac0b50351dcaa0880446742ca8c42924d1a48e4044a417abf3d2662220833f68641911602644649000252464850de,
0x115c59cdc1bb37c001111f732a58ca58df1bc1bc1601738ab262d85b428838574310102d63b8880445540d15a4c67641c48992a8024a4924320c8581b83766f8f49f2331110f88584b30a8f788322c04c888002524286f06f,
0x10df264151d70888cc1c15a0345564c0b51640224b8b03766f8cc44410604c88a1a4900f10bc963d20011114b21437c6f0970de595612c7000888fb9eb3766547e0df0de05c44477044000d98cb18e25c0bc8241d20d648b1,
0x192a8c64e013222000850de12e1bc0d15a2aa0e24c23316a110041d716320e412140b726c5816737c7c8cc44410604c88a1a4900f10bc963d2000a590a1bc25c3783846a8002c82f38a6fe4d28d3f9258002222964286f097,
0x13707a4f91988887c42c2598547bc411152312424f0002964286f0720708d50005905e714dfac90b65950a20e039208b6483908564ab49d4900f10d2173f9258418132ce6e0dd9be2227a4f91f10b0966151ef0004286f06f,
0x132a52c8b90a1be378658173820be029fb1d60c807267430ad02383c41c82c001af35258c9492422e37c6c84f386098241c54d899e2d85b08e8510743116b1dc11155034568ec838912800e082f91c864fd8840640108b083,
0x13d2662221159212793628d000888a710a1bc2c8150083ae2d022486436860191fb1604564f00032a458850fb1bc1c417c8990c98d24483905280588ae0112345a88a1091dc020b02ce6e0df1e91044548c49093d27c001af,
0x1518718ce0150b24a47844d4681181c2034006eccc44422a4624849e51b28c002222344286f21c0920cc5a9278620550c929064eecfe82f94483823a6709070c133d610d27e50a3438a578ac1550b20691aa323fe568da9b8,
0x138125417c4d4688c4ff1a03767a4cc4443e21612cc2a3de4564849e0005308c90a1bd07e3d2632572300ac665182102c80433a2241115d2a86eccc4441044564f23489a000a610a1c23784d47a2bb0780d2632ab23011086,
0x107129101a0094e7c8cc4441044624849e000534850de4300ca431fb05f238450840082241115403456c1c49f94c6622208222a4624849e0005348c90a1bc054948868af260e10b504d0c4e3a140b316cce0222b05540d4a5,
0x10b606a51a323fe56a5449022b278cc4443e47a4da800214378430158f44a45a8af77680e18c9594d135189bb3d2454ac01a2b52424f2140b728e541f2000530850de3670d1620b50451dcce8860b20554612989a8d02d846,
0x110a0544608910c20c581a036b2a80014b1bc25c3c81848f20c1e2164c67ac1948905a4548901322e119019fd2cf2a8001a132a52c8d0f71bc1c49383302a870430499302d618a192520c9dd9fd05f28a4fca9428578ac155,
0x10084a8938859552b00014b2323784b87c0f321cf582d22a4480991908d2a8001a133e52c6f0790daf0c16a6b224121ee1c7389014759a101cf5c790464026fc17cab1628c8ff8080702d4ad84987e8721e48d0664b495127,
0x146c8ccad9b83e6fe4ccb7e954000ca95029649c860df1bc1bc0bb2705a16489bf902714cae9540348d8ad8383fe0bd00917954000d014b2323784b81764e16416bf975714ccd15d2a90fc0d2362b60e0ff82f4032b440ace,
0x13712a80014b24e4346f8de12e1ec378170a85b22c81c3ae5a23f02a4271f42dc8051a560aa8590348d4ad038960868190b02ce6d4df3ea3e6fe4ccb7e05b2a80014b25649c868df1bc25c3d86f02ee05c2b2338ce182c844,
0x116059cdacaa958000a59191bc25c3ca460781520ba632d81100e1d72d00a8ac01a4645680016729c4647c8a712e0a8eb9580880691915a0708d82c9c68fae1445b810088284083c02686d0c116962fe4ccb7e3e6fa8168b0,
0x100052c8d10e1bc25c0ba460a80f13196c42e1100e0323ae5a08a02a0271f6298b02cf2a8899eb0006ccca92b21c3ec6f09702e9a82db855187182ca360712ce3ec80336669f7bab3e87ae592bf7064607884695e4ac0acae,
0x1130150b645903875cb402a8fd1f50988b0b6011468870b2089fc9996fc7ccf511205b2d8ac1550348d4ad0384007f65a4ac16059cdf4aa00052c6f0970f2462558131622040400416a22e5a9131607f5191580345681c200,
0x1112089909996fc7a8a9c9000052c860de1306fe5802f4347f0194b857f24044a000708d42c99d04454d909996fc000cf94b2183784c3f14d0688243814147101e3fb4306e2481ea3e6224111996fc54c0019f2964b0860de,
0x13d71f65e19a7562c10e83324d2ecda8002964386f0c71112141115c2a6000988cb1301e8130ee758039018f208d2349501522ef80430137de7ac8982d975240a9cb7954000a58de0f20f124216644f125ca000708d42c99d,
0x136a3d02512c9766ec0014b21c3782a16c8b2070eb9680545612301a0785690b838776800fe80033e59ca591a1f229c4b87148c0f02a2174c65b1dd8440392cceb9680700a9e995b2b02d00d4851185504449804459c94913,
0x125249c7a04a2586ec891ea3e71f65d0b043a0cc934bb36ac84ccb7e05b2fe550002964646f0233443a82400e4d47107785b04ca30e305946c0e259bac97c66e5ec7d978df8cd256756e84fa1eb2262c0b39a025287419926,
0x142675cb405b054a34ac0590348d4ad0384007f6603218fa6665d37e3e67a816cbf43a0cc934bb16059cda9be954000a58de0385a0b602a0a85612401a8fd2ccad21307016d1b26c0b2120e31c383a099f04b257ee0cb39be,
0x198330c894c40007dc860de01d198758598beb4946a6c34216e612138fca08dc1be469304f51f30007d0860de2ab2000d47d2ae2c0dacaa2b3136608001f4378378484d89a02d8474268340021f3566a4910542d91fa2c81c,
0x10006586f02a1625600443f16a22a2980410c2080a81325245c5815989b3048999a7560b6634aa0006807c8de8aef11c0a1a42c828fe9160880f22ca63491314f99ea224680dc1bb3fc8c626cc10004306f16c0a8c90b3a31,
0x11bceec17cc73802c81311586271c09c3e0b30ee1d28c41c16c23a6a4ce708dc1fe46844cfa02d98d2a8eca6308932118cc10006b06f05938ea301305b3809a8e102f8aeeee63a1a3b0680dd9fe469136609133e80b6634aa,
0x1000885089e735648c6e04f0922d9620083662b8001b11b41ec168172d70d40e1182d204e6391799498c224c83d644c16cc6463306551670003792303c0a91f2409a03767f91a44d3d60b6634aa4c6112642319833240019f,
0x11b413d612320540e0ab47a8a62c9624cc36609666a360b26701108a10e0104119a026a08b5bab3e844c2a02d48e82cf50f022e2189592e02a4a6658004227dcd59a02cc4243da6909011d35a0d8a20c50905237a6e8dbccb,
0x19006742ca352b40e2682ce36809667c5b8e47cc8902d4187ac1e4ce1e02189412e02a4a6658004227dcd59a032658c8487b3b0f6d69a002b64a4001f734064ca814b1b81bc0b83141d30823a698f26d80021f4226ecd5925,
0x125332c002204227dcd010b1b431c3d9d8088b4d1995507107c1123533816546cd21e02180a9293e4662224d1000844fb9ab34064cb18dc0f720909054062a09084cd42816c0022143a844fb9ab2c63702781a2bc54c24822,
0x10b316d469f422e4a40022243e844da9a032652c9687d0568542dccf9a809669b7e33095a2242a3e5344970151e04a6658004227dcd59a032658c3d82a164b0a662322b85581c49846c6742cc785183c08b9655886cc43015,
0x10b2b64ce95504421c0208302644816c5b3d60f1059f28a216e6b4754d63ac2400e43c4a0d18ec0670f0de1b315c3c08ba0110a49c96cd5996001089f7356680c99631b51101699822408809889106b58aebd30888cc1c235,
0x12c73641e1f43d6001089f735658c870dc09e0104188702736089117000844fb9a03264306e01550415266a4741600110a113ee6acb30dc09e8d42c83833b3401108333204e3937e22445e658004227dcd019321837063a35,
0x107116e391f305a44c4181322a8cc190445a0a0d312470a89190b1e99b83c08b929996001089f7356680c98444667601c2d383e5544482246a6702ca8d33134a221f205b36e6d0259ae2166a8f025332c002113ee6acd0193,
0x13383c0949f4334eac4101322645e65800428844f39a0246439bfa351660e01520046275de245942c4584183c0267a889117490000fc1a02183e50905299e6f0129b459c4b8248152bc22c4281a00854c4382233a1651a95a,
0x13fe0bc1c48900065ca794b2524556247a10c3d47901501c4b47a43c0711191b1c70b337cff82f3fa0c93411508e04d079130620b50b20a3d23c08b9294026ccdb1bc000844d016424642c6d8da10c0540212d10f1441128c,
0x19c43c094a6333c6ccb62110a46f1424de2d2070b296d000844fc1a01b405e29813589150f912d89d1442dc782b338546a361e045c94a014c66cd0b83c9c1378b4a110a46f142166038594b6a489960010b2113f06806d017,
0x14c732c002153f0680a5818506149ea1bc04b0542426b0b67d016bd6388099459c50b2670111530342244626350932c002153f052c858e11362640c3d82b257478c2f5ac0389745f8f2089361980b7110f902d9bea30ce059,
0x105b110cc0223381651a2319caa104488222404c419179960010a9f834006108cdf0a40010a2113d679cd010e9be6f10882505afe9de8598888705a19b3301241115d2a9390e015b05f38644a011122308911502620c8b96d,
0x10b67d0ab82d87e06a2215b33054c1c0225188d4ce0591122088901310645e744e79960010aa11340061eb19883b1126ec528f08d1188f01122300a8862524480988322f32c001f73405300c3aa2b0872194552cc094de4e6,
0x103105c1c1c1467119ea43c48e000fb9b936a6b4b314b1b42642782537905429048424710188264147001e02f50691cfe8540649850c9eb4289ae658004407dcca12922a4386f965038094b616a15e150152af4c275e6ea6a,
0x19ce3c10091223004c4191725a054431299960010a9a0030834238314d28482405282a6f4db8259d6a082a2477833a935a140b67d0f58f04022308a81310645c9681510c4a6744e738aa2caa0223373a444ccb000854d010e,
0x141a11d34c3337a6dc12c3c88c9ad0a0f02304b40a88625271d0b032437386742369da8048a81310645e658004407dcd00180a8a0a410524240c50a20d0b611d362698666f4db825879118e18267ac7a416cec516714cdce9,
0x19c2a1131cef51a8da7692d22a44841015026224430831e045c94a01996000d001842214a28ccb0008850fa113d679cdc84f9baa2d3505b9dc8641921b9c33a10091502620c8ba3651b3b4001f73400602a28290414909031,
0x13f0680ce0590448d843ce10084544119a026eac899174033c40021134065ca590e02714c8995d05a06a6f1583b10c8222312b245d319f22cc09671a8b9e332c0021e3f0680a643f2b0872194552cc094de4f08f08d118959,
0x13e8a342dcf49960010f9f834052c1c235400165edb213b06666f37e2240010a9f834052c8600411621c2482216c675bf85946a0e1003db3b13788945b05b3ce7916859c070da16604b38d459f22533c4b6a639960010fa1e,
0x11e04a6658004227e0d02100a4fd4decde04a762718444688c67b4f49e292131a849960010f9f83404b96b04a2ba3d1ec00e1de098e2a0238138cdc9b305e096449bd48e85c2903c4207a5fa82d9ea3c094a019e292131a84,
0x18312081e20a7ec3d02400e3883bc132023800be44cf938a66e7c4784d6850f9cf750898d240f022e4a500cf1996000fc1a03d20b41e3ef42e4540016725442c6381707885cf4ce105a8da7985940292131a8c8f07ce7b917,
0x14147a5e083c48f3ec778264047001795b9133867ca019e33e8cd9c5516001091a032e59ca590b5ac4b8ae84a7b06e4d98255a6760222610a84a678cfa1e8038784cb0007d4d09a032e52c4d8535ac4b8ae84a7b06e4d9825,
0x14288342d8474d89a4dbac804b3c67d1c551732c00212376680a59251ee364378b29980a896ac2878594784f19f4000d89a032a3dc6d0d14c41127da192b60ca709fc1e20bc071c11de3c10080034065ca592b1c93a9fa82d,
0x1465118e18f501c3b8131c105e7fc1c233a00804e28f0000848d019429642caac98034b10ae12d9fd0f0d9cff3ae110ad21a22a0e244a001eb1181780e386700770269fa861064fc1e08067899b38a001091a032e52c85831,
0x10708ce8028b38a66c782019e33ea65800424680a590b9fc570ab5025884b61e1b31e13c4001a032a368688c71325564c01a0006cc6389912e05e4c155588ad8ae12d9fd0f0d9cff4193e48a8b20640a90c9d79e266ceca1b,
0x1422680a710b1b831e691f23d20b5f79150648666e8f09e33e8fe82f3fe8054685946a001089ab340538858dc18e151412470a4f067ca124180c50a20d0b611d362695686f4db825a074062300e3863b8131c105e8c8ff95a,
0x1a08000d015029642c192194301101e26248e000fb1972c64a4192199f3374f5c1d8b69ae2350304b4181119d3fa7042c82f46a8c8ff8f04033c67d4cb000844d014e21631c4cc464d608e0e9a1a0a67c781c105e7fd00800,
0x19ba08a0e99d38216417a353fe568781294033c67d1f3642665bf4cb000680a710c22604c16882888010cc087a0e5681c509a0845e7880034052c85c1d9ba3bd30cfb0a9420f4a8c05a808fe0599e60bd1b23340056d00cfa,
0x102f16e0f9f404a16e3aa6a8f1376392344634327d4f125245c784cb0006826ec1d4333f5e22334000e285b2122c66409b7e3e644a851179f4000d014b42414a679bc04a6d16712e0920554195e1162142a01a008984a9887,
0x15ac7f918a34a1f436658003665303c8172260b4099ea2291641950e8a6e890821a0a411142263490232389bd0931d812a1c366564ff231997434001b32984b83c81525621423004404204178133fa45a868002584543c86f,
0x149143c41a0308c4a80a886a21436658003f06cca607904c71c7685988ea311a1c005e80c2312a3fd32e868004405309187c8cc16667a8d42a16cf902d226eee0ea173d47062cc7105f43812c3a404460da0460664b895928,
0x10780b5054300620950a9f42cc16e194654911c688a312aa5600d15da265648c92b4061189550d996000a61230f81e688a148e34480a886a21436658003665303c83c4147a81882d42a7d02dd1142214a181bc04b15a2aa84,
0x121632d0a85b0631590511607916518926a2c92238ccba1a0010f96529848e2dbef0450e88c08708c0109588602b4528a9582aa068ae88ba265651a50d0005303c825378598294325091c50a21146332e868002984907d9ea,
0x13fc8d286ccb000880a60461e2464070138bf1984126c0b20102d99d1127c888d1805b464f551733c0962ac7146821093516a1b32c0021f29848c2dc563e844c935168e332e8680043e5308719888808816c5b00087d0890d,
0x1756f9c16a133e40010f1f73d265c9390b19228c4d9bf80a0bcd11ff0900e20ea3638e3c901d1c00087d0b21135e690de05204a8462aa84a351c68d926a2d32e868002987082402685a70017a0338e118cf0598751d94626b,
0x1248458648a3056985680540649890d0003ee658b29273ae0a8222c20007dccb9951f228cfa05b05b4780021f3ee7a4cb927216424648a31360c90c11507804cf49110005949390a0e255c1501a58454d310220a8669309d7,
0x1a1a0010fa113484906d153044068449575b148690522a3e864eba0b42246495a03a1a0010f9f734865cca1292483245189b056088a9889034b04ab9d7a4211291520a3e7ecdfa0b4223c88c92b2b68cc0021f3ee690a812d,
0x11154615b91210456cf5abf070f055c5224648682250da380010fa113ee65cc996523229416889a30fdc892bf4c47ac19044782b42921fc05f48d1995b0708d4ce059a3aa113485208e6f0db1b32ca2b905a0e4223c901d1c,
0x102811a868003466841c51c00053ca68259960006d8d9116ea824822118224001b119226c0c089044011d508502aac203912a1a000fb9b1356464860dc19226c3ec0583a71cdf85905e8d4ff80043e844a711919e14c02089,
0x135e69c8c8d959b470002223ee534860df13605d6451c0007dcdd9af1ee37c6e0d90de05d5fd0d0004a08c86f57b470001f725a4307c09b0fa05d5b51c0006c8ca89b05aace868003766bcd38d90de14c0bab0a1a0003e86f,
0x11b41c0298177db434001f82c849c720c802ef628e0003ea684cb8da1321e4298177a9470001f536a65c6d0997a7470001b532c26415bd2a38000fa9a532e48c6e099777434001292341c5c1d0d00046470051705434001ba,
0x1000878f51af8a332c0022143e844f39b924613e16d0d0006c08c8e119b03a86800234438858dc0a6ffa868003ee6acc992923237037bfba38000960e318e1bc0bbf8a38000fa9e735865c918c70e014c0bbf7a38000fa997,
0x1116215d5022334eac16d4655f47d0c9d715e6d2950003ee650b29191c23646489b0fa1c6992b1a82708d0d2822486694aaf15f4a8eb8003ee6508c90c1c23646489b0fb3868e00032e53c949159134700019725246a274cb,
0x12d0070b696615e000fc1642583846e0c91364b2871bf094208134097554ec439ba42d4a5579680385b4b30af0007e0b212c1c2370648c813749aa38af2cd4a80021f4227dccb9652323846c8c91361f43883343c49824815,
0x13d26dcd79a72323244d86f38809a971bf8120be969fc22a0caa552955e858b403c038920b6d48466718ce05946c56e95d2733e59857d2aa4a80c959191e482d0700043e844d212405a449d5d3e334fcc115493d285a94aaf,
0x12a049294ccca5e2ca909650007dccb9951b43244d87b56212841d34a9075c22522a983cc070ef388098e35351e26702ca362b6845075314004629654b4168cc0021f422540920d90fb4b60492e0954d2951bc0a4a10001f8,
0x12303c69654b00087d08924780688070488be9a4239b633c83878d2ca97074e385946b4aea780043e844920da25c12aa6d34a9d48aa60f301c7107782638c6702cd31a6a8d919a002b682d072111e24609552ca960010fa11,
0x100087d088e31b81522dbef04454c0d15e093200f905b51a6742ca352b40010fa113625389887b0de05e2dbef04454c0d15e0932016712810c0549604a1ea039e01ba36867e955503e416e0ea8d38e6742ca352b54aea792a,
0x13381651b52ba4e80e960f101cf020ed5333e0010fa1121638c6e0188654fc599d7010abc5a5290094b4579660006ac949191b83244d87d0de054e30260b34d51b200a575496712810c0549612a2303c42552c1ea3c8da1ba,
0x13e47a416bab334089d52d159d5548955410a056a89663686f4959fc05e6fe0295b4666702ca36a5749d01d2c1e2039e041daa667c0021f42238c6e0790a90c9410b3a8475d310083e8abe978b4a314a444d5115e598dd15b,
0x132e49c6c8c91361bc29817a7e209308040a955523c07a910242512c109558ce05946c8ccadd2b3f949c17a03256466961bf1e23ba0280eaa6f020e99f3754a80021f42238c6ca6159e151421570a54dd0820d0628542dd08,
0x116675cb4008222abc5a013a5221841d58a622bcb31bd388670e305938e56d19d2ba4e70477d5733f4a80021f4223643785b3e9479f55302d148957d2f0928781992602a22c42c090094b49752e15e6d0db9bda540010f9af,
0x146656cce52b0b349ce39c11df55cde99f2cd4aaa880043e8446c8525048482a03186484c5985b3ae988041f455f4bc5a518a52226a88af2cc6f4ce05938e56e95d273823beab99fa5444aac80043e8446c8183d5482a4432,
0x146a1662f82d51a9b0fa19eab60011121f4227dc858c913605e9612a23353a8fa6248e15130a190007dccb9942143686489b4c215167a842ae14a9ba1041a0c50a85ba107c8f482d756668112d110e2100255a22a44841559,
0x137e3b500533a568d42ca8d000889089f72183684d81738c166a0a36a6d4ad0b95a8fc0682a153a86a0c11052334849d59130620b5099f20b7576a899e37956c0021f4227dc858c913605e913eaa634f131044ab88cd0052b,
0x1a8717ea09c60b28d90052bac25b02901c50898d2416dac1544b299e37956c0021f4223244d817044674a98590348d4ad0004225386489b0a8a0e3f0524240c50985babe7aaaf55137956c0021f4227dc6489b02e3ad6cd35,
0x11027d0f59130b2df80245b33866444563aa26f2ad80043e8440b913a6c0b60ba173d51f82a263a72a0c2921206284c2da8d0b31111a95a3314ac1115e2b6556b155137956c0021f4223240ba0a0780c5f52153e94c42dd3c,
0x10b28d4ad55137956c4188cac80010fa1129d4da0ba178fc15131d39506149090314274ac2da363e81662d99c2a9544de55b106232b200043e8446553c436a0c190523f63c90902fa580c4ffd3623084e95cf902616d1b087,
0x10a605e915214900f298a0a3d444818d1842a7d02dd67a82718ab8590348d919a002b74aeb315304559444d64378678b2d5baa20010fa1142414818d434260010f1e735e48e9b41742f1f82a263a72a0c2921206284c2da8d,
0x102efaa98d3c9040f1422480007e0cb963246464868da0a605df5531a792081e2844915a44482d044c84cd9f44140c50a85b5175a11980043e540919191b432429d227d54c69e262089570ada330007dca811921a4286d0c9,
0x102e98a9e044a62866b6d6cad6f581695c6fc068cc954ad48ccad99b3e882818a150b6a2eb40ef00087ca81232323906d4cc2542ca9652123348a8f9650007dcd89972ca49c850da02efaa98d3c48e000cb9662324346d053,
0x10b6a2eb40ef2b48c8fd82f3ff4aeb757100087ccb9232323906d37e3320b4113d611266cfa05b5175a00021f1c8061bf19905afe6b6d6f3367d02da8bad00010f9f732e594938da1321bc0b88ba04010ae08a0006c863899,
0x14660aa90ac20007dcd99951f231c5181705455859502998b12b991506486cecd72adf5c4fd82f3fe56a95d6e3375a0d980043e48c8c8e41b44a29683300849c4280025a1f037817a104542a570ad95ad308443e882818a15,
0x11b55b28f8f243645a9603205a4608a912aec7d10503142a16d459fb05e7001357438b5a00021f2464646d017adf330ab8b2aea9210d2c40780cab9beaa7c66cfa05b5175a0b29b300087cb19271c6368378172b540a95956,
0x1380098e2d6800087c8c90a1c636a8f9fb05a0bdbf1c03320981157111220ccd9c53e816d45d6800087cb291903098e9cc0f48f47c16b7ea70664aa02211822441d773f60bce0026ae866ce29f40b6a2eb40ae00087c91919,
0x105b5ecfa05b5175a0b29bc00087c8c8daa114f119d2b3fe45417d313f6000b1928232368298171655d6662c4ae6454195222ca6cc001f7362594959271b431c0b999642df8002122180c88a916aed47cf4d794175e0fd82f,
0x1ad00010f91a02f5a2bd9f300043131d750882c90cccc5895dab78830264a88c2322b54b295a03400706bf1b32ca66c889e905b5ecfa05b5175a00021f1b55d4ae957adf5f29157d4303bc1e57aaf2a10292114175e0cd9e9,
0x15708c8579665686de9526c0b6a2ebf9c5ad160ac080043e6580ba107441492428437b4aabf82d3e816d45d68b000010f9f843c1241988b24c0100ad2d25d4bab792a23056a9652b406800cd9b45686de9526c0b6a2ebf9c5,
0x1a5d4c55a1b7a549b02da8bafe716b4581b080010f9b10de05c9752da5c454190043f622c17d023fe56a95a1b466110ab1d7336ad0dbd2a4d816d45d7f38b5a2c0d8300087c7c017ab14c4410041145515b81a46656cab52b,
0x100087d624982aa870ae2b1b0b4b895118a58466c3587b0960ec099b5686de9526c0b6a2ebf9c5ad00010f817a567fd1982f0887ed0c80032a4a08cc0fa3e0b4fa05b5175a2c158000087cca9270e222c248042bd4b55892e,
0x10b28d919d2b46498844886119632c5d8a0006580c26bb12000d7214b120009228cb120010a21ba6e0c923a0b3f75e619d364ce70c8c1152a901413013044f5841889b1044416ab44d87d0db99f0b74a9459c53375feb4580,
0x133e71024580b18000d591721c3702985946c66e958222b4552c50001962681e24681e150001f73ea654b392706284905052078a0d23d8b0007d8f396702a4b09504aa583d47940538812133d3737467e955392a8088e299b,
0x1379638f582da3e91c41886b15632c4d800007d8938183f951417a36406166961c537e3c60280eb24f00e20484cf4dcdd19fa554e44308cb20226c558cb16000fa9970300549612a0954b07a8f20006e43e85437e0be02d40,
0x10006606d0c71461ed0f04906622c9300402b4b49704a3746d08c12ab2c000db9b13443708ad3602761c8a595b1a20c0001805a7ae8fd8f81e98ec9d94107636c000024e0602ca3638b4ae029ff3896442459282a6e8cfd2a,
0x10007d0cc10ab0f47d01919a59665068314180f11952b4665ad2319888962c001f4330594851c2568120072691e611ecb9b7a55660950f1ade56a95a33b19658001a5344660638a3aea2c9624cc36698d1956f2b54ad19d96,
0x19f3054dd1b40654a90b1bc079638f5a1b2b47fe95a3348f672cb580b12000cc10ea6c85ec383cb1e7ac8982db369182a2634654ad19d800007d4cc0524246f418d2a41b662cc92aa5880e0bd9a33111131d2b4665ad4158b,
0x105b676ce2322b54ad19d8cb1765ac00003307095a04801c9a479847b2e3c4dbd2ca54466be51f4c686d23d6f331110ad52b46683418a129047a416d9db39632cb58bb00000cc12759c1249615e1161280d0041ea54c43d91,
0x10914f4e20f204d4b0e29984047002cc44a620bd1b28205b512958543d69210d2324c40f0222163f6866c658bb2d67ec5580000594941c2568120072691e611ecb9b7a54596cc8f1a5880ec3d9e41a0c6b7a1233120a221e9,
0x1b4421002590230208cd3ef7567ac16da14d2122cb59fb01630001ab2ca31c29a360b34ace29ff80b644cf9c409162ac60003564386e0532af5be90d6d2cb4a8db84741a0c69120c4900f0f4da0b2d67ec5800352594850c7,
0x11e675c0704425446078d22a58921349190796868f9e905b690e15a3b4165acfd80000594638532af5be90d6d2cb4892403c3d3682cb59f000594850da18f63a9e1bca55055f79ebb2d67ec480035843863853b1d4e8de52a,
0x1b15658000c8b244a2d103382a6e8da02d8886610e0492bd58695a360b266c4408b00821ec4d96b15600000dc19008cd099f0914a934da5b420b5f7918a583b0795a6b2d602c60002ca31d624982aa870ae2b1b2f4ca955a5,
0x10003688c5af000689f53efa636aacb5a9b5a000378f2a594f08c5abb2d67c000da0e1512cfdac0004690bdaa0004a923daa0007dad3da9000596c75393794aad415eac3642959eb33a8d8168880b31100219b33021ecfd80,
0x146d6f6de0000b362add80042b516d659fb74000a79c5b72001091bfb720008b405b6b6d2db5b800037ce25b70003902458cb6c000d7c18b5b626d55b30006b0cfdb3000340795b2000152955b100036e965b000068ed75af
]

private theorem sym_edge_mem : (77, 91) ∈ E0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem proof_ok :
    (origClauses E0).length == 655 &&
    runWords 11 2047 64 stop proofWords (initDb (origClauses E0)) 655 false 0 0 = true := by
  decide +kernel

private theorem refute (f : ℕ → Fin 3)
    (hE : ∀ e ∈ E0, f e.1 ≠ f e.2)
    (ha : (f 77).val = 0) (hb : (f 91).val = 1) : False := by
  have hP := Bool.and_eq_true_iff.mp proof_ok
  have hLen : (origClauses E0).length = 655 := Nat.eq_of_beq_eq_true hP.1
  have hdb : ∀ i < 655, ClauseSat (asgn f) (dbGet (initDb (origClauses E0)) i) := by
    intro i hi
    have hicap : i < 1472 := by omega
    rw [initDb_get (origClauses E0) hicap]
    have hi' : i < (origClauses E0).length := hLen.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact orig_sat f E0 hE ha hb _ (List.getElem_mem hi')
  exact runWords_good (asgn f) 11 2047 64 (stop_good (asgn f)) proofWords
    (initDb (origClauses E0)) 655 false 0 0
    (initDb_ok (origClauses E0)) hdb (by simp) hP.2

end PEqualNP.Outside.L_lib_28026

theorem PEqualNP.Outside.L_lib_28026 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 16), (0, 57), (0, 65), (0, 87), (1, 14), (1, 28), (1, 66), (1, 94), (2, 24), (2, 26), (2, 91), (3, 18), (3, 20), (3, 33), (3, 72), (4, 9), (4, 35), (4, 78), (5, 9), (5, 21), (5, 39), (5, 60), (6, 43), (6, 62), (6, 64), (6, 76), (7, 36), (7, 41), (7, 72), (8, 17), (8, 35), (8, 51), (9, 15), (9, 89), (10, 17), (10, 30), (10, 84), (10, 89), (11, 30), (11, 54), (11, 74), (11, 82), (12, 30), (12, 74), (12, 80), (12, 84), (13, 34), (13, 37), (13, 69), (13, 73), (14, 44), (14, 56), (14, 86), (15, 35), (15, 39), (16, 26), (16, 91), (17, 21), (17, 58), (18, 44), (18, 49), (18, 69), (19, 39), (19, 60), (19, 74), (19, 80), (20, 50), (20, 69), (20, 73), (21, 51), (21, 89), (22, 35), (22, 39), (22, 80), (23, 53), (23, 54), (23, 93), (23, 94), (24, 66), (24, 77), (24, 94), (25, 33), (25, 41), (25, 55), (25, 72), (26, 66), (26, 87), (27, 36), (27, 41), (27, 83), (28, 38), (28, 52), (28, 86), (29, 32), (29, 61), (29, 91), (30, 78), (31, 61), (31, 62), (31, 64), (31, 68), (32, 42), (32, 63), (32, 85), (33, 75), (33, 88), (34, 36), (34, 71), (35, 45), (35, 47), (35, 54), (35, 58), (35, 82), (36, 50), (36, 70), (36, 73), (36, 81), (37, 46), (37, 71), (37, 88), (38, 79), (38, 91), (40, 61), (40, 68), (40, 91), (41, 67), (42, 61), (42, 64), (42, 65), (43, 91), (43, 92), (44, 59), (44, 66), (44, 87), (44, 90), (45, 80), (45, 84), (46, 49), (46, 55), (46, 69), (47, 51), (47, 77), (48, 59), (48, 70), (48, 81), (48, 90), (49, 59), (49, 67), (50, 72), (51, 60), (52, 79), (52, 93), (52, 94), (53, 68), (53, 91), (55, 67), (55, 88), (56, 75), (56, 91), (57, 91), (57, 92), (58, 84), (59, 83), (60, 77), (62, 79), (62, 93), (63, 65), (63, 75), (63, 87), (64, 92), (65, 92), (67, 83), (68, 93), (70, 71), (71, 90), (74, 77), (75, 85), (76, 79), (76, 91), (77, 91), (78, 82), (78, 89), (81, 83), (85, 91), (86, 91), (88, 90)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let f1 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28026.swap (col 77) c0 (col v)
  have hf1 : ∀ e ∈ PEqualNP.Outside.L_lib_28026.E0, f1 e.1 ≠ f1 e.2 := fun e he => PEqualNP.Outside.L_lib_28026.swap_ne (h e he)
  have hf1a : f1 77 = c0 := by simp [f1, PEqualNP.Outside.L_lib_28026.swap]
  have hf1ab : f1 91 ≠ c0 := by
    intro heq
    exact hf1 (77, 91) PEqualNP.Outside.L_lib_28026.sym_edge_mem (hf1a.trans heq.symm)
  let f2 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28026.swap (f1 91) c1 (f1 v)
  have hf2 : ∀ e ∈ PEqualNP.Outside.L_lib_28026.E0, f2 e.1 ≠ f2 e.2 := fun e he => PEqualNP.Outside.L_lib_28026.swap_ne (hf1 e he)
  have hf2a : (f2 77).val = 0 := by
    have h01 : c0 ≠ c1 := by decide
    have hne : c0 ≠ f1 91 := Ne.symm hf1ab
    have hval : f2 77 = c0 := by simp [f2, PEqualNP.Outside.L_lib_28026.swap, hf1a, hne, h01]
    rw [hval]
  have hf2b : (f2 91).val = 1 := by
    have hval : f2 91 = c1 := by simp [f2, PEqualNP.Outside.L_lib_28026.swap]
    rw [hval]
  exact PEqualNP.Outside.L_lib_28026.refute f2 hf2 hf2a hf2b
