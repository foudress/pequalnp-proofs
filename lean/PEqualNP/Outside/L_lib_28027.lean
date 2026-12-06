import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28027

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
  [unitMask 0 0, unitMask 42 1]

private theorem orig_sat (f : ℕ → Fin 3) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2)
    (ha : (f 0).val = 0) (hb : (f 42).val = 1) :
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

def E0 : List (ℕ × ℕ) := [(0, 11), (0, 42), (0, 81), (1, 33), (1, 57), (1, 63), (2, 3), (2, 27), (2, 38), (2, 90), (3, 6), (3, 18), (3, 26), (4, 14), (4, 17), (4, 32), (4, 51), (5, 26), (5, 30), (5, 70), (5, 71), (6, 11), (6, 81), (6, 94), (7, 30), (7, 42), (7, 70), (8, 37), (8, 53), (8, 60), (8, 76), (9, 54), (9, 55), (9, 79), (9, 86), (10, 13), (10, 23), (10, 24), (10, 62), (11, 50), (11, 93), (12, 27), (12, 38), (12, 40), (12, 86), (13, 39), (13, 56), (13, 82), (14, 15), (14, 63), (15, 20), (15, 43), (15, 51), (16, 24), (16, 44), (16, 58), (16, 87), (17, 53), (17, 63), (18, 38), (18, 68), (18, 81), (19, 21), (19, 46), (19, 64), (19, 73), (20, 31), (20, 57), (20, 67), (21, 54), (21, 55), (21, 69), (22, 40), (22, 41), (22, 66), (22, 75), (23, 28), (23, 76), (23, 91), (24, 82), (24, 91), (25, 42), (25, 45), (25, 70), (26, 90), (26, 94), (27, 34), (27, 45), (28, 32), (28, 51), (28, 61), (29, 37), (29, 63), (29, 78), (30, 46), (30, 85), (31, 56), (31, 72), (31, 82), (32, 53), (32, 76), (33, 59), (33, 72), (33, 80), (34, 40), (34, 75), (34, 88), (35, 64), (35, 73), (35, 74), (35, 84), (36, 37), (36, 53), (36, 63), (37, 92), (38, 83), (39, 45), (39, 49), (39, 62), (40, 77), (41, 73), (41, 74), (41, 77), (42, 47), (42, 48), (42, 50), (42, 52), (42, 65), (42, 66), (42, 75), (42, 85), (42, 88), (42, 89), (43, 57), (43, 63), (44, 45), (44, 59), (44, 92), (45, 87), (45, 90), (46, 69), (46, 71), (47, 68), (47, 79), (48, 68), (48, 81), (49, 56), (49, 61), (49, 87), (50, 84), (51, 67), (52, 74), (52, 84), (54, 73), (54, 77), (55, 65), (55, 89), (56, 67), (57, 72), (58, 59), (58, 72), (58, 82), (59, 78), (60, 62), (60, 88), (60, 92), (61, 67), (61, 91), (62, 76), (63, 80), (64, 71), (64, 93), (65, 69), (66, 74), (68, 83), (69, 85), (70, 90), (71, 94), (77, 86), (78, 80), (78, 92), (79, 83), (79, 89), (83, 86), (84, 93), (87, 91), (93, 94)]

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
  db.length = 42 ∧ ∀ k < 42, (db.getD k []).length = 64

private theorem dbSet_ok {db : List (List ℕ)} {i v : ℕ}
    (hok : dbOk db) (hi : i < 2688) : dbOk (dbSet db i v) := by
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
    (hok : dbOk db) (hi : i < 2688) :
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
      else if Nat.ble 2688 id then false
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
            by_cases hcap : Nat.ble 2688 id = true
            · rw [if_pos hcap] at h; simp at h
            · rw [if_neg hcap] at h
              have hidcap : id < 2688 := by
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
  (List.range 42).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))

private theorem initDb_ok (cs : List ℕ) : dbOk (initDb cs) := by
  refine ⟨by simp [initDb], fun k hk => ?_⟩
  unfold initDb
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp

private theorem initDb_get (cs : List ℕ) {i : ℕ} (hi : i < 2688) :
    dbGet (initDb cs) i = cs.getD i 0 := by
  have hb : i / 64 < 42 := by omega
  have hm : i % 64 < 64 := by omega
  unfold dbGet initDb
  have h1 : ((List.range 42).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))).getD (i / 64) [] =
      (List.range 64).map (fun j => cs.getD ((i / 64) * 64 + j) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  simp [Nat.mul_comm, Nat.div_add_mod]

def proofWords : List ℕ := [
0x101422c1240001ba1450810771ed29200021a1ea2920002141e72920002021e42920001c61e12920001901de29200018a1db29200013c1d82920001301d52920001241d229200011e15429200009a0ac29200002e0662910001e8060291000044,
0x107701713e13c04302a2691cd29c0001c20f708904326913e04b0171cc13c02a2a322503522a29c29a0001fe1b90f70890241a81a404b04a1cd1ca1ac22503522a29a0001fe1b90fc02319b19904c02914313a29d0000f10d108a01613111a037,
0x11f91d01811450d108107704620513502f01611f11c0001a31150810780470ae09a0080060aa0982950001a90ba01f02a1cc1ca04b04a1a71a40242a61ab0552a42a12a50001f91811450f708908107701412312104a0411a61a30001b91810d8,
0x10a504e01301101411e11a02f0162061370001a411508107717d01f05617b26f02f2a911f29e0001150b90810781c804a2a12ab22d03722f1cf04e2aa0001f91d31811450d108107713d02a2a70001f91811450f90f70810772a72a21ce1c5000,
0x121521005204511811501308300407300311107802726c1bb0542850570e50df2982940002091f504c0130111390170292a20000f50f10d108503121021504505226c1181150540131b911108302700407907300307501c0e00dd2982940001f5,
0x10c70c40de0e42942982970001df04a03a03713022b2ad04a2a61a60241ab1a705504b2a41cc1c92a502a13b2b02301d01c72a20001f91d41811150f10d10b913b2a72b02a20e100d2b12781c72ac0001f91f51811450d108107704d013011031,
0x10d10b904a0572770c804e00a22e0bd0002051d314603900a0c00bf0380371331302b50001f918114f1451150f70b90890392a72ad0001f91811451150f70b908908105221511803101321011411304502726b1ba20c05403028727f20d057050,
0x10001dc0e707103121521005204511811529829400019d0700030780730270041130830000e70720130112ac2ad0001f91d31811451150d10b90812ac2ad1330380c000a0bf03722f04e1ce2b62b72b42b32a20e40e123628400021c1f9181115,
0x10502bd2b828400021c1f91811150d10b90a50130112af00d1ba0df0000e80a50490130111330382b90c00bd00a2780c82b100d2af2800c42362b800021c1f91de1811150d10b90a501301105426b1bb0450271141110132bb20c03027f20d297,
0x10112780572b90c60bd00a0c50502862802c12ad1330c128205a2bf2a00001f918114e1150d10b90a504901301100a0c80bd2b12b200d2af0001f91f51810d10a508107704903901301101f17d17b05602f26f20629e0001a41150b92bc2ba2be,
0x12c32c023405a2bf2a00001f91811150d10b90a501301104226423304603813613329b0001a314b0820572860c62c100a0be0372782302b912f0162ad1360462640422331340c20382c223405a2bf2c029b2a00001f91811150d10b90a5049013,
0x106904900223c06e0001b115c0cb0090100fc0f203400f09108800508c01210c03618908d0212c610e0f300017c1431370c30a905d00f0f20880100050fc09003416c01d16a08f0001370c60a905d0550381340c10162b712f2b92c42b30e40e1,
0x100918d0bb04d25a03f1c30280e700e0eb0f703901523922412e14414712618000019817d1750ef0d90bc08c05303100508d09108902103400f2c60fc0f00100fb02c1ef03a2c81f30f407004025d1970001e61b117b1591370c30a905d022193,
0x10d90bc08c05303101210d08b03600518908d02116901d16d0920001411380c50a906702116908d01d00516d09208803400f0fc0f00100fa02c1f40f50001801351030c50a905f0870052c608f08b02101218910b0361b10251b51100402c70b6,
0x10001531270ef05003618910d02101208e08b00508900f0f10100fc0900342cc10e0f30402cb0b500918e0bc04d25903f0d400b0ca00e0e70281c01ef03203a21812b0f803901523822312d0442ca1801260cc14414700019317d1751591270ef,
0x112903a23c0491841811270202cd0cc1441470ef1880001f21b119317d1751591270ef0d908c03100f0f10890100050fc0900342cc2cf10e0f300017c1411350c50a905f03618902110d01208e08b0001410c506701c0322181c00390280ea0e7,
0x10a907b03c23e19103b0222401920001b21631610c92ca0440202381810ef1880001f219317d1751540ef0d908c03101512e0f60440102230fd00019313607b05f0402d02cb0b500918e0bc04d25903f0d400b0ca00e2ce22304412e0f80151ef,
0x12d12d414424518e0b50090bc04d25903f0d400b0ca00e2ce2d30ef0cc1470001f219317d1751631270ef0d90c908c0310710020400692d50221940491841270001b119317d1411050c90c50be0a90092d02d20fb02c1f200019317c1411050c5,
0x123a03a2d12d806e00206f04025d05119606a2d70b500918e0bc04d25903f0d400b0ca00e2ce2d30cc1441470ef0001f21e119317d1751631270ef0d908c0312d51f012a00019317c15a1410c50a90690020220711940400492d523b12a1f006d,
0x101522412e0442382ce00e0ca00b0d403f25904d0bc00918a0b50001c919317c1751431421270ef0a907905303d0310280e71c300e03f0eb25a03904d23918018d04402002112d1271892d50360001c919317c1751431411050ef0c50bf0a9053,
0x125916904d01d18e16a0001e61c919317b1751591270ef0c60bf0a905303d0f72c701522412e0442382ce00e0ca00b0d403f25916904d01d18e16a2da2db12903a06e00206f0001c919317c1751591431271050ef0bf0a905303d0310090f72c7,
0x11931751591431271050ef0bf0a906905705303d0310090f72c901522412e1831260440202381812ce00e0ca00b0d403f25918d0001e61cc19317b1751591270ef0bf0a905303d0f72c901522412e1831260440202381812ce00e0ca00b0d403f,
0x10092d20f203400f09008700508c2cc2cf01210b0360b500918e0bc0001ce1931430a907b0690570311800390202391270442d22230f203400f0900870050eb08c00e2cc2cf0120e710b0280361c30b503f00925a0bc04d2de2dd2dc0001e61c9,
0x10a907d0092e11b205102525c1f31b410f0f40702d91880ef0cc1441470001f21e11931751631270ef0d908c03101512e1260440202381812ce00e0ca00b0d403f25904d2e012a2df0001e61c91931751431271050ef0bf0a906905705303d031,
0x12c804919202219705125c0402e30001e11b517f1431370c90c30a907d00903b24023f04903c1931900001b516315f0ca0361b110b0250121b51100001801430d906923b04903a19212902201506e06b0f70022c706f0001b517c1431370c90c3,
0x116315f1430c30bd0a907d03923818004402012e1280001931550bd07e2c90f712a0151831260201852e707005125c0400001e117f17b16315f1431370c30bd0a907d2e62e50001e11b517f16315f1431370c30a907d0090150f71292c903a23b,
0x120a03020f2970001e00e606f00c0da0a005e00728e0a505f16001b08608029300023923109d01802219206b04900223b06d0001b515a0c900703a23b2c80491920222e518502012912601512d0442242e819705125c0700400001e119317f17b,
0x104302a14013d29c0001c10f708a02319d19904c02914113829d0000f50cd0860572850e605400d1ba0df0272ed2810502820c70c405a00a2360c203813301612f0bd1372310422662a029b0001a41460e906f04904526b1160540131b9111281,
0x120209b05b00615c09301b16105f2f227409d04826326007f0852960002211ab18610f01600c0d90a105e00728e0a529300023623302704e1d01c502a02913c1390172f01a90241c81a404a1250141a21210001d11b91840f508507304b2671cc,
0x11ac1a418308101a15915804702e27120209b05b00609d15c09304801b27516105f28f05e2f228a05522803522704b1ab1a80242611a10412f32072ae1a612504a1cb1c807f08529629a0002211b91a418310f0f808101601a15915804702e271,
0x101b27516105f28f05e2f228a0552281ab0350242271a92f001713c02a2f62611a10412f32f52f42f12ef16516207f08511a01613729629a0002211d11b91a40f50a40810160291c513904e0171d013d0001d10fc0f50851220412ae25e207000,
0x11af0b302617201e17904f27c1b605d2f91741b300022d1d717c1691430330251b11af0360260b40b10090b903d2501b700022c1691430d903303b23f10503c0111f910300016315f10c06501a15915804702e09b27120200605b09d15c093048,
0x103e03925223700019417315312704923a18403a02012b1280152fc2fb2eb24203b24318606f1f219023e0001ee19717c16615305f03923718204402012d1270001971530bb07c02c1f10fa03a0101290f600015910307a05f0361b10b4025009,
0x10001d916e1651090af0310261b617305d01e27d17800022d1d80e10af12b03a01523a2fb0492eb19402219618f05103c27b24806f1f225b23e2410001da17c16007b05f01814714504d01d18e16a2d00001cb17c1411350a908f05f03221a218,
0x10a300708107e2940002090e903902901407d0032f70730750001d11b91a40f50a40810160c900b00e0d00ec0e80190390281502161bf1be05c03202e28c21d1ff00022720e15312b10f09504102d1fc1fa05d03c27c24604f3010b20092510b9,
0x105e28a0551ab0242611a12021a92280352270e007501c0dd16629329a0002091c218211204e04903900a0c60c50570502bc2862802be2af0830740002090a504e04903901801300a0c60c50570502862800541b926c2bc0272bb112013119052,
0x12f002a0001c10fb0f708504820909c02f00617b09701f3080001ad1a31150b50230470b009a0080060a80962950001a50b602304626d20505602f17f17c29e0001a31150ba01b15c16105b05f07d2f200308507f0730043063050a100c28f0d9,
0x101611d30a2f125f04130d2f62f32ef16516207f0002392211d11b91ab1a30f50b50a402301605f28f2f205e28a0552281ab0350242271a930c2611a129a0002391b91820fb0850270241a81a604b04a1cb1c830b0001c11b90fb0d308501713c,
0x123d18f05103c27a2470001ed1e11d816715f0bf01a15615b02e04716727120201c05b0dc07b07500d0030e007a2ee0e40570c727800a04e0c222e0bd0ae0380370082311331300aa0422ae2c026607308229629529b0002211d11a4149115077,
0x104f27b05125c17500022d1e11d717e0df03b24024504905323c18718403a0201f012912602c0150fb0f82d016810c02101218b10d2fa31025b1f210e12d22300022d1ed19617c16916715f0c30bf03302018718305304924524219303b022197,
0x11440001c90c50aa08d16c01d2cb0001801030c50ad0a905f03221c21a05803e28d25700022820d16f12b01814b14905c04d25718d03e02116e1681442cb1ef03a12b0f801525322312d0002231c91961801590c50790261b717305d01e27c177,
0x103a05314f0ee01900e0cf0c90001ed09305303e03a1ef12b02c0150fa0f700015910707905e1b602605d1ae0b32f90250091b00b400022d1691431400dd03301512b0f703a0101ef0f93150001801590c50ad0a907905f04d18d149021018168,
0x12c40c001600a1310bf0372b731b0e40001d31a314707f04a13b02a2b01d01c70001d40f90f10d10162c41310c003700a2b731b0c80570e400d1c70e30292771c60001d21a31470f107f04b1340160382c423405a2842b40c12a00001a307f04a,
0x12001be00020d12b1140eb00408507201b00315e07d00022209d01700f1ce02a04e2f61411c604c02919d19a29d0001d30f90f10d20c000a2c40c70160571310bf0e603700d27622e31e04e31d31c1980230dc1631c922c0001ba1a30d10a607f,
0x10002292231c91b119718015312710d0e10c50a907903c2481f804f02d27d1fc00022c1d516510d0340fe16c31701d1702fe2220443130002231c91971801591531270c50a907904727115b05b01a2011562960002211a511003221c1c0058028,
0x117c1410ef0ec0d90c50bc08c0530310442232fe03417009001d00516908c0212cf2cc01218910b0361b20251b410f00019717e1531411270d90c50a901e17817104f02627e1b805d32527905119619002219406904900223b06d32425d176071,
0x11861831261be1f723914b1511bf1c228b0582000ca0eb00e0e732228c2180ec00022616d1561140bc01d16c1700342fe2223282cc10e0403272391bf0eb00e0e70ec14400017f1561410ef0ec0d90c50bc08c0312cd2d81bf1c214400019317d,
0x116110d01d16c1700340fe2fe2220100440f912d31902c0151f112b03a23b06c04900219406b02219019532531217727d01e05d1f31750701b81730400261b31ad3293260b50b200918e0bc24f0b704d03d25924a14714403f0180d40ce00b31a,
0x11700342fe2220001941531371270a901d16c1700342fe2222e22cc1b310e04031232b1f802d27d1fc05d1b80261be1f72450002291f21b317f1751531411271140e10df0c50a908c0310491942d40221903252791951f802d1fc00022c1e21b3,
0x102204f06a27e00205d06e1fc03a02d23a2461f818f2d12e22d832d2cc25b10e06f0403271ad32c0b50b20090bc24f0b704d03d05325924a14d03f0190d40d100b1470cc1be1f70001ef1b319717f17516d1531271140c50a909308c03f01d16c,
0x11f723914b1511bf1c21080582000ca0eb0ee00e0e732228c2180ec18402032a18200022617f16d1561140c50a905d2501b803d0261ae0b70b10250091b20b62c70f100f0fe0f22fd1b30f30002291ee19717c16d1661530c30a903305119727a,
0x10361b00b50250091af0b30001430e40db0310090b70b303d0262501b717105d01e27e17904f27905125c17504032f1970221922472e504903c24223f1fb1f803b02d0bb10610304d01118c10102124301916931a0cf01d00b1491460ce01832e,
0x119717c1661530c60a905d1b727e02633233125c1b40002291ee1b317e1631430df09306103104d25914703f0180d40ce0001cd17508d04205127919704f0221922472e504903c24223f03b10601110101924314d0001ee1e31d91b3163093061,
0x114b1511c21080582000ca0eb00e0e732228c2180ec18402032a18200022617f16d1561140a90b703d33425017105d01e27e17933225c17504033503c18b0002291ee1b319717f16d1671631530c60a90930610f12c600f0fe0f22fd0f30001ee,
0x118402032a18200022617f16d15611404422312c0340150fe0f800019713307b0600b703d33425017105d01e27e17933225c1750002291ee1b317e16d1631430930611f833623f1fb03b02d10610301110124301931a0cf00b33318e3301f7239,
0x10fd00015713610707b05f0100fd0f003400f09208900508e08a02101218b10d33810f0f40402fd33903c23f1fb1f803b02d10610301110124301931a0cf00b0ce01816b1681443371f714b1511080582000ca2fc0eb00e0e732228c2180ec239,
0x118b10b02101208e08b00508700f0f101009203433b33916b1680f511017633c1f40002291d719718016d1570aa07b0b733103d0262501b700022c16d1430df0db03a1f012b02c0150f90f600015710707b05c03a1f012b02c0150f912c0102d2,
0x12e40361760002291d718016d14313f06901e17717204f02627e1b805d33d1b10361ad10b2e401208b00518b08f1101760002291d718016d0c60190100f133900f09008700019707b05b05901a01e17717204f02627e1b805d33d1b11ad0362e4,
0x103c24223f1fb1f814914603b02d0181061030cc01100b1010d101924314d0f51761f40001ee1b319718016d10d09308d07b06103f01e17717204f02627e1b805d25003d0b70b10002291d716d0b303201e17717204f02627e1b805d33d1ad1b1,
0x102627e1b805d32b2790002291e21b316110d0e10b300206d06903a02212923c19432604924003b23e1900710002292231c91b319718016616115312710d0e10c50a910c3410360b60093420bb04d18c18902134033f16901d33e33c23a247049,
0x10ee0eb0ca00e28b1081c21bf0e705832228c15114b1f72000ec18221823900022616d15611432612c2d42e22461ad04f02627e1b81be1f724514414719627a05125d00022e2292231f21e11971801751531271140e10c508c03101e17817104f,
0x10eb09508b0f82cb01522312d1291ef0001961801580c50a906d03a12900206902223c19132604903c2d424632505d3461960513453440b200924f0b703d24a14714418e0bc03f0183330d40ce24500b05331a34325d17607133a1840202fc32a,
0x12291d71b216110d0c901d14501814704d18e16a0001cb0c60a908f05c15014c0190181470d00cd04d00b25a0d403f1c30280e70c90002251cb1750ef09505001814c0cd30300b0d40c903f00e1c30e80283221be0ec21800017515615311410f,
0x117e1591430c107900b00509108703400f0fe0f222201004408c0f912d01202c31901510b1f112b03603a1b206c0250021f31b410f0f407004017601e1ad1710260b50b200019717b1590e30b107903400b05d27e32504f23e24603b2d4240000,
0x118a10c0361b00251ae02617131901e1f41b51761100f504034e0b600918c0ba34d0001ca19717b1590e30b107900b03618a10b02101208f08c00509108703400f0fe0f22220100440f912d02c3190151f112b03a06c0021f310f0f4070000197,
0x11761100f50001c91971801590e30c30b10ad08d07904412d2220150340f816c31701d31609208f0001c91971801590ad08d07901e03618b10c02101208d08a00013f0c306b01a04422212d0340150fe0f80100f000f09108800508f08a021012,
0x102305e28e0da05f00c0a60a029300023923102805f2742f204826326004130d0002391b91ab1830fb08502714831604d01d1491460001c90c50ab09004422212d0340150fe0f80100f000f0910880053513501b00251ae02617131901e1f41b5,
0x11ba0270542ed2810001f31e00e906f30a2ee11d03701422d12504a25f1211c835402a0002391b91ab1470fb0f90e90b508506f04902702313003701622d13704a30a12311d11a2f125f35422e2f604e1cf1c90002391d31ab0fa0f50b5085027,
0x12f226305f04127425f0002391ae1810271ca04a3570002391b91b71ab1470f90e90b508506f04902702302f11f20801430a11b20404626613604201623113203823605a2820500c40c100a1310bf03722b12329b2a00001df1b81470b5037023,
0x101435c00023914f1470e90b507506f04903702702300a0c10bf03803713212f00014f1470800370c100a0380bf2310370422ee26629b0001a414f1470e906f04903703823113304201626613730a35b12011d11a29b00023914f0b5074027023,
0x12ee12f0e103702922f1c60001d214b1490f50e908306f0502820c405a00a2360c235f12435a3593582850c605727722f0e604e00d1c50e132035619a2a00002391d31ab0e90d20b508506f04b02702320830a02f20404613601635e35d11f11c,
0x10730273541241210002391ab0fb0850760272f135422f22c0002391ab1480fb0f50850730272f111a35401622c1300370bd00a3611340c20002391ab15014b1490fb0f50e908506f0390272853580570500c70c40002091db0e906f03a2c4016,
0x101436435c3673652782301d03601180520a400719a29b2940002391ab0e90d20b508504b02702502336236328223105a0422362332a029b0002392091ab1501490fb0f50e908506f02704a22b1250370143643650002391b91ab1490fb0f5085,
0x12062602c404101612011d11a0001ab18314b08307404826020804102f12011d0143692062c411b01622b12f0001ab18314b1460d70830241a51a104a0411251220001b71830d707820830a02f20404626604223103813613301612f11f11c037,
0x10e605400d1b90de1ac26c2bc0270552bb11221f0130331190d70a128926205200c3550a30a036807a00308107e0722a02992942930002391ab0d20b508504b02301400f1c804a2ab12411b0141220410001f91bb1831811450f907320802f048,
0x11490fb0f508506f04b03702700d0e10e03203600002391d31ab0f90d20b508506f04b0270232f20da05f00c28f0d92930002392320271c802a04a2a31a50241a136c36b1cf04e23022d03736a13403823405a2762840c10be057050305286280,
0x12301d00002391d41ab1501470f508506f04b02720430a04626604223103837013613301612f0bd0372782301d036f22c1c904a12511c19a29b0002391b71ad1ab0d20b508507806f04b0270230e405700d0c70e000a3670c20002392091ab150,
0x111f11c36401435c3743652301d037308207f00436d2ef19a0231630dc29b0002391ab0cd0b50a602301700f11a0163641303721341d00002391d41ab1500f508506f04b02736f35619a0002391d31ab0d20b508506f04b0270230bd370037278,
0x12870e605727704e0c60c31ce35f02a3650002391d31ab14f1470fb0f90e90b508506f0490270230bd35f03736435c3673652ef2782301d01c70002391d41ab0e90cd0b506f04902702326604604220423102f03820813613337101622b12f037,
0x12392211ab1480f50b50a402301603722b13135a01612411b35f35e3782772f63773560002391d31ab14f1470f50e90b508506f0490270232800500542ed1b90270df00d2870e60570c60c30002070e906f0490382800500542ed1b90270df00d,
0x10502820c405a00a2360c22a00001df1500370df02700d2ed0e60503620c400a37827737b28205a2360c237937a3562ef3760820db2a00002392211ab0f50e90cd0b50a402702301602a1ce2f604e0001d31d10f90f508530430e22f22c130000,
0x127622e04e37f37d2ed3780270e50df00d0e337c3760820db0002392211ab0e90cd0b50a402702301637e12435f35922f1cf37d0002391df1d21ab0e90b506f04903702702302a1ca13b04a35a0002391b91b71ab1470f90e90b506f049027023,
0x137d28205a2360c22a00001500e906f04903737b3562ef0e300d2770e50002392081d31ab0cd0b50490270231cf04e37e22e22b03713101612411b35f35e0002391d31ab14f1470e90b506f04903702702301613111b03735f35e0be00a0c8057,
0x12a31a50241a136c1ac0001fe1f91bb1831450f90733841180520a400707e0043800db2940002392211ab0e90cd0b50a40270230170572760c804e00a22f0be3813833783823760002391ab0e90cd0b506f04902702300d0df0e60273622ed00a,
0x122c1c92a413a0291ce1c50001fe1f91d01ab18314b1450f30e236d02913e2a213a0431c52a52691c804e04b04a1cf1cc1c938623022d03736a36b1340380c10be1ac22503522a29c29a0002391fe1f91ab18314b0b503a02301400f1c802a04a,
0x12800541b926c2bc0270552bb11221f0130331190d70a108128926205200c0043550a30a007f38507a0030db07501c37516108601b09c09316720315d30909b04727115901a1582a02992942932960002201140cd02000f36b3861311ca03702a,
0x10002391d31ab1140f90cd02702300f38507a0740030750002392211ab0cd0b50a402702300f38605521f0330d700c2890d92992930002321bb1831450f907338636b22d13103722f1cf04e3880e200d2780e60bd30500a38723405a2840c5050,
0x11ab0b509f03702300f0241a51ac04a05522b21f38a1a10331200410d728926200c3550a038c23022d2992930002391ab18514a1140f90cd02300f0270e011200d3730780e12ef00332019a0740233751630dc01c38b16720330915901a158296,
0x104809d00638909b04727115901a1582960002201d21ab1140cd00f23438705a00a2840c50502800541b926c0272bc2bb11207a01300308107200405508621f11901b03305215f0d70a307f05f00c36e28f2892620d92a0299294293000239232,
0x11ad1ab19f1460e50d20b508504b02702301435c37137019a3652750480002091b71ad1ab1490fb0d20b508506f04b0370270231123840270e007800d0030e10740293750dc1c701c38c38b35538e0bd03738d22f1cf1c616720315d309260275,
0x102700f35638d2302ef19a02316301c38b30915901a1582031672960002391ab18514a1140cd02702300f04226623104603813613301611c01435c0c200a0c70570e400d0e002711239027823004e22e22b12f0bd3652f619a27504829b0001d1,
0x109b04727115901a1582992932960002201ab1140cd00f13401635c11a3641300373923912f60782ef00319a0740233751630dc01c38b16720326d05617f01f09730926027504809d00638909b04727115901a15838f29629e0002201ab1140cd,
0x103329900013112d01a29600009b09700c29300004704500829500002f02b3880e204e00d2780e630507a0030db07201c38700437505508621f01b0330c00bd15f0d70a138e28926205f00c3550a60a007f39338f27504816715d30909d006389,
0x10c61120570270e60e000d2770e137b3201c904a23022d19a0001b715014a0e50d208504b05a2a000021b21705929f00021521105629e0002031ff0522940001eb1e904c29d0001c71c304329c00019118d04229b00018b18703529a00013d139,
0x11a41501151140e90cd0770160271ba0e005400d2850e405727804e3a20c728100a37d22e0bd0373a12ef19a0231630dc01c0780750c20001b71a41501470cd0a700e1120273610e000d0e10291c613723139a2660001d21a41490f50e504b383,
0x116715d25e27311e02f17c01f09723139a26630a20739430909d00638909b0472711593971580002322201140cd00f3783830002071500e906f0490e537800d3830e30db02901c1991630233201c51c904e04a23022d30f1672030820001d11b7,
0x135501b00708407e0040740030a407839d0271181120820002310e909f07000f02319a16302901c0e10db0000f30cd0a704a02319a16302901c0e10db3a52771c63a408200407a0740033a308412301b03801416113313012205f2f504128f262,
0x11450f50cd07511a2f10162f522c1301370001d11ac1a41480f508501c0dc07500d0030e007a0000ea0a704900f01c0dc07500d0030e007a3a93a727722f1c60002311d21a40cd0a709f00f35d3783a53a80002312071a41470e909f04900f161,
0x101f09d09700638930909b04727115d1671593971580002201140cd00f0c800a0be0573783a92760e504e00d1c70e33ad2ee3a83ab3aa0002311ac1a40cd0a709f07504900f0411222f101412304a1c937b23022d0373ac2ef25e0001d11ac1a4,
0x104e01622e12f0bd3ad23111e39a02f26620613730a35b25e2073753553091610950002312051d11a50f50cd0a60a201700f00a0c70c205703827813304e01622e12f0bd3ad19a0231993a70e43ae3aa3a623139a26613711e30a02f20739417c,
0x10f50cd0a602701700f01613312f03803737423037b1c935436425f11d0482c009e09837517d23139e39a26f2661372f62ef27305f0a70070a339d11901308107e0040851600001d11a40f50cd0a60a006f04b01700f00a0c70c2057038278133,
0x10a70070a339d11901308107e0041600852f62ef0001d11a50f50cd0a60a006f04b01700f01411f12002f35b2080002391ae11507502737b2301c903735412f25f01604813609e11c04637536401420417a11d3652f62ef0002391d11ab1a3116,
0x10370382300c10be04e00a2760c60002061d114b08103b27305f37528f3093b016109501b3b419a0231121c61990e202701c3a70e40de0db16715939715815c07407a00307b05b3af2030001140cd04a00f37530909e0483b33b23b136527305f,
0x13af2030002091d11ac1140cd00f11e02f3ae20630a30909501b28f27416016715939715815c05b3af2033b52070002381ac1140cd00f08500401b3051610a700023a2090e909d0390170291c50e204e00d2780e600020a1d10f504901612f134,
0x127600405725f0850c70c40c10be04801b3b82902751610a700023a2091d11ab0e909d0173b62c42343a02840c50502bc11201311939d0a32c000709808107e0060040570940850c70c401b3b81610a705f3b927320709c15c07407a00307b05b,
0x107502713436a0382343a02840501ac2bc05511221f0133981190d728926239d3963550a30a00002391dd1ab14d14606d02805e2892610550411ac1a336a1340382343a02840502bc11221f0133981190d739d3960370a30a023000704e08107e,
0x101613611c04601420411d3bd2ee12f0002391ab1a51460e907506f04902701613611c04601420411d3bd2ee11839d0a43650073bc12f0370c40c10be07e0810002391ab1a51490fb0e908504903a01430a30909e0483b30002391ab1a51a3115,
0x11d11140f50cd00f0a339d3540a42f13051230c704a0571c927637b04e23022d3c02f63b70002391d11ab1a50f50e90850490141373bd01611d11a3641300373bf3651180a039d3960a40a13053be0002392091ab1a51490fb0f50e9085049014,
0x100f2040463b313611b01613135d35e0370be00a3783a511839d0a400707e00408504801b09e0950002392071ab1450e909d04903b02702401738430909501b08508207f0043c13bb3ba3b72ef15939715815c07407a00307b05b3af2033b5000,
0x122e28005428705727604e1c70e51b90270df00d0e33c23b507a00307b05b3af2030002391d11ab1140cd00f38b3093c315939715815c07407a00307b05b3af20322e01c0dc1670c805727604e1c70e500d0e33c23b50002391d11ab1140cd027,
0x11c719a0e33c215c07407a00307b05b3af2033b50001d11140cd00f2c42c02b909800625e20709c0001f91d31ac14b1450d102105f3b92733c50002391d11140cd00f2343a038828405505021f2bc3981190d728926239d3963550a30a03c40e2,
0x136b0001f91bb1ab18318114b1450f908336b1370142c411b2aa12204126105e28905538825f0483c72343a028405021f2bc3981190d739d3960a30a000707e00409408501b2902751610a73c62800542871b905702727622e0e50e20df04e00d,
0x123003722f3c80001ab1451140cd02700f00408507e01b0071610a700023a09d02701738a26205e2611200002331bb1821450f905e26138a3c936b3ca21f3980da0d73960a00001bb1ab14b1450f908302827535504826225f0001ab18402836c,
0x13ca0a30a007f07407a0bd0001ab1460280122bc0501122840c40133a000a1190812340c039d0043cb0a307f3ce22d1310bf03707400307b05b3af2031cf22f3c80001ab1451140cd00f38c3c33cd15c07407a00307b05b3af2033b51cf2770bf,
0x107407a00307b05b3af2033b51cf3c80001ab1140cd00f13b35402a1ca04a1241210002391b71ab0f907602705e2892610550411ac1a336a1340382340c13a000a2840c50502800541b926c2bc0272bb11221f0133981190da0d708139d396004,
0x10d708100639d3960040940a30a007f01b3cd16105f3b927325e20709c3d222f1cf3c807a07400315c07b05b3af2030001140cd00f0381340c101600a12f0bd00014b14608103b0070a407e39d0041180823bf3d13cd3d022b3cf15939715815c,
0x12081f70e704904a22d1c80372ab22f1cf2a10001f91d218114508107719a2ac3b72780573b60002071f91d118114b14508107704903b04a1c822d2ab2a10373d32a92c42343a02840c50502800541b926c2bc0272bb11221f2c0013398098119,
0x139802428821f1aa2a63d52a13d80db2c40002212071d11a318114b1450cd0a409d03b01539d1180a401300711308107e3850042ec27509e0483ca26225f20717a0412a91220002211a31810cd0a409d0810780150271b90e005400d2860e5000,
0x111839d0a400708107e3550041610860002312071500a20490153960da3da3cc2611cf22d03722f0001e01d21821450e709d0150271132ed01311839d0a400708107e0042ec29005e0d90a000022f1e00e709d04601505e0d92633960410d71a2,
0x109c0001ac1a402102018818305304924424103b3df0001ed1b515d0bd09506301914e0ff0530112451070001ed16209506301412236b04125f0480001af1ab18114b0830753960da3da2f228e05f3550002392372311e00e709d0151133a5013,
0x127529008509401b16100023a1e01490e709d0373063053b81bb00d3d70e50a700023a2092080e70a509d0490393063053b81bb00d3d70c70e20570293b719a2761c52ac04e0a700023a1f91d31d11811450e70a509d0810770490982c0006207,
0x12a504b13b1cc2b031d2a21c70001d41bd0f10d13e40bd0500370c40be2bc3e500023a1490e709d03a0a339d3cd11908300023a09d07221f3980550d71ac28939636a05e3da25f2610483de3e12c411b1343d30380372340c10be3a000a2840c5,
0x114c05c28c10900022320e1b515d0bd08d04127e2fa04f27a05119702206a00225b06f18f24600017c16916414303300b01e17117802604f1ae27e0253181b51761b00001d51801691431400e30330322161c10390280eb0e80001551290eb052,
0x100023a1d418111204e04900d0040810740130031120793e63ed08501b3e523027816100023a1d40a509d04e04900d3063053b80e00a700023a2090a509d04e04903901814c0cc05c00b1510d000022309408d0410d001900b14d0cc3e0018152,
0x10be0c700023121d1ad1a409f04903a01f09e00604809720701f2c017d39e26f0001ad1a40b901f2072c03de2c411b1343d30380372340c10be3a03062840c50040502800732bc2a82af0032ba2be27207d05b15c0930843ee275166202230278,
0x10511762c90400001e11d91b117d17b16d1591370c30a905d03203f25a24904d03d0bb0b80001c917716d0343df10303b02d23d1f80001ed16415f10d0953d30c22c40380001a314d14b1461673ab02e3a920207c32305b0ae2723952a80aa3f0,
0x100022320f1f019717116d11107e1fe02e0581be21d2ce03200e2382180ec0442e92522190ee18700020f1f019717011107e04f27c30105d1b80261ae0251b22c71b31743f50b100022b1e11d91b117d16d1591370c30a905d03227c34204f27a,
0x100023a2091df0e90e70a509d0490391b20252e01b410f0f416e2520001ce17e1700d907b0310530ef14d00e0190ca3ec00b33314804d0cc1470002231ef1cd17509508c04f03921734703202e21c1fe05828c05c25721b03e3f7180020187128,
0x10c80c50002071f71db03c01311808139d0040a42ec00736e3fd0a505f0002392371fd09d07101521f3980550d72893963550a00002391fd02830a30909501b16005f2732070002391ad1ac1a51a309d2802b105007400d2bc3053b83ed3e50a7,
0x12742ec36e05f2903cc40007c0030740040a507e0073cb20717a2a91222a13f22c41340381241c90001bb1ba1a314d14b02901500d2a801f27209705b00615c0932ec27509e2623de04100021f1ab18518114b0b5083075018054285280057050,
0x10943e109c0002311ad1ac1a40a104903a39821f0d70553962890d905e2904021ac0242611a10001a41820d504903a0290153f115c0932741602ec05f0040a507e00736e3fd0002391fd1a404903a02901501f0972a800627209e05b04815c093,
0x11ca02a1c91a51241340380c10001ba14b0f704903a02901500d4043dc0c709d3e10002311ac1a415004903a01507c00340007400407e0073ca4043dc26225f0410c71340380c117d39e26f0001a418518114b07504903a02901500d15c3f101b,
0x11fd1fa1e00e704903a02901500d40020717a2a901412104111a0162c400021f1a318518114b08301839821f0d70553962890d90002321fd00307c07405b00415c08401b16105f28f4062722a80942c03e127309c11d3de014260122405403401,
0x115c0930843da3962900da05e26125e0002311e01821170e701500d01f17a09702f00620909e04825e4092a827205b07c00327407405f00420515f15c0930840463da4023962902630d705e39828821f13426439a2330382343a02840c1408000,
0x107400407e0073ca2072a92a704140b1a30241a404a22d2050370463f22c40be13426439a2330382343a02840c14081ab0552a40001f91e01b91a30f70e708903a02901500d01f2a817a09727202f00605b20909e07c04800327407405f00415f,
0x102a02913d13a40d4070be0c71340382343a02840c10001e00f70f30e704903b03a03702901500d1222a70413d312111b3de27540640240340c1ab05540a4082a41340380c14072343a02840001e00f70e708904903b03a02901500d07c003409,
0x11ac18114b04903b03a01500d00307c07405b00415c08427201b2a80942c03e109c2070001ac1a40a101500d00307c07405b00415c0843e405f27228f2a840627309c3de2604052c012011d01412504a11b3f222b3b60370572303b704e1cf1c5,
0x107504903a02901500d04a40122d0373f20be0c10001b71a314b03a02901500d22d04a0372a12a93f22c44064102070be0380c10001b71ac18114b04903b03a01500d3d53d63f22c440f21f39816112222105f04140828f2620c10c7273000232,
0x10000e90e707103b03a03704a1251a50144031204154144120be0001b714b04903b03a02901500d4134114124140be0001b718114b04903b03a02901500d22d03704a3d312411b0001b714b14707603b2603de4051340380c10001ab1a418114b,
0x12d816e25200017c17015b1410c507b05c15228c3f905825a21e03f0321c31c02ce0281bc1fe2192550001ef1751701531100ef08c27605704e3b72301c613a03740e40d22b1c84160a423439d3a01180822842ed0de0780500272bc0be0c40c7,
0x105e26125e0002311a91821170181a50242a41ac1a41c80001fe1b80891c92a438a4082620002321bb1450f70890732743f005f2a815f0932ec29005e00023122f1a91a401804f27a24805103c19518f0001e51d51650c82d22d00f801512903a,
0x102100918a0b50001cb1420c503100e0e80cb02800b1c20d20001760ef04f03f2d20f203400f09008700019313707b05701a0281c20e803f00e0d40cb3ec2591480002231cc0ef09404f01f17a09702f00620909e04827405f2a815f0932ec290,
0x11460e909d07506f0490272802b10500c80c50001db04c03c0130111c704e2ef1cf30b02a0001cf1c10fb0f70cd27d31205d3451b81730261ad0b20250091b20b603642224f0b71b408f10b01208c10f0001cb1b317e16a16110d01e04d18c0bc,
0x105f3fc27342735b42600023921f1a31460e909d07506f04902701b09415e00605b09e2700990483bf00023921f1ad1ab1460e909d07506f04902709e0480063b309420401b04615e13605b01627009911c3bf01425e12012f00023921f1a3182,
0x113b1384291ca04a1244280a339d2bb26611911611339a2bc23122e22b0500383e60370c50c20bf0be0c10c407607907c00009d04903c03a01015e01b05b16027005f3fc27335b36530d12400023921f1a30fb09d08507602715e01b05b160270,
0x142d3392fc23a1830900001b51b219717d1530c901a06f2eb04003a1f41f10001b517d1571080c900e0ee0cb05300b14d0cf0001f109204f03f01814b0cc05c00b1520d100022309608f03f00d0dd0e201c0291621c742404e2691cf39b02a13e,
0x12691cf39b02a13e13b1380001cf0fb0a508604900e0e90ca02800b1c20d20001760ed04f04114942b04d2590d30ba03f33124b02633d1b705d28b1fb1c205802d3222001f700022d20d14312b11410b0df0db0961f204002c0f50fa33f01033c,
0x10a509d08104902801030600400d30543207f0a13960a011939d0a30002090e90a50490390370282843a00502340c43d300a0bd0001db14608103b41700a3ff26c2bb0131110270e52bc0df0000e907104c03700d0dd0e201c0291621c742404e,
0x105b15c08416620200014611209e0810493ff3d74331bb2bc0272be0780720034353d027311905f39d0a60a342920213701611b12f4311ca04a12422b22e16600023914611209d0760493ff3d71bb43442a0c84332bc0790bd11939d0a3000146,
0x101202e3d420216516205b01c07d0772be07908415c0000e80a509e0490742be00408101308511201b43816100023a0a509d07104903c1bb3ff3fb3e32bc3e60bf0c50c800023a0e70a509d07104903c2af28000d0504250c54332bc2ba2be07d,
0x11ba0dd0e00e300d0df08111101311243e0000a507104903c0131112bb02726c1bb43d2bc0000e707104903c3ff3d70001f71db0e704903c00d4252af43b2800502bc43a0840c50000a509e07104903c01311108202700407a0740000e7071013,
0x109605324318703b0202421850001f11b615f0bb0151292e903a1842c80492eb1920690222e50001b519316315f1550cb07b0093ac0373a22ee3fc35b25e38430927009505b01b20208507f02e0042ef3d407d0741651622af01c43943c0bf079,
0x108e02118c08a3f401200918b10d0b642f17134201e27e17904f27924705103c1971914402230442fc25421b1701f81fb02d1031f723744118003934705c15228b21710601110110805821d20014f07010f1751b425c00017e17717416d12a114,
0x11031f710601110110805821d20025a03f1c20281c01be00017e17716d12a11409601d16914602101818c1473f400918b0b633d17105d34201e27e17904f27924705103c1971910002291e317716d1630db0cc0b10a908d03416b09201d005169,
0x11cd1c917c17716d1370a905d04d14718d01802114608d01d00516c09108903400f2c60fc0f00100fb02c1ef03a2c82241922fc12a0f702244044316e03e44225c1f31b41750f407021a14b1fb2372e544118003934705c15228b21714f1f802d,
0x116d1370c60a905d09034003402116c16901d14601818c1470002291d71ca18016d1370a908d01d16914602101818c1474452c60f30002291cd17c17716d1370a908d05d05d1b825002603d1ae0b70b10250091b20b62c718d04d3f41b3000229,
0x107b02219519105103c27a24744925d04044616e03e2542242fc0f721721a0002291cd17d17716d16312a0c90bb08d07c10c3410361890214480b618d00904d3f44473421760002291d71cd18017716d1370a908d05d0873402c60002291d7180,
0x13f444944734224744b1760002291cd19318017716d1631370c90a908d07b10c0362e41891ad0210263400b60b342018d0090f104d3f417244944734201e27a17705141a19502219103c17625d0002291cd19318017716d1651631370c90a908d,
0x123a18403a2e912b0152fb2eb1f206f0001b519317c1550c907b05f1842e904901523a2fb42d0f202c00f0fa0f12eb4461f20f306f04044c0002291cd1b519317d17716d1631551370c90a908d07b10c3410361890213400b642018d0090f104d,
0x10002291cd1b519317d17717116d1631551370c908d07b0090b63f434118c10b02101234208e08b17611000534004042e44e2240fe0922370390002291d71b51b217d17716d1551531380c907b1842e904901523a1290001b519315815507b049,
0x144118003934705c15228b21714f1f802d1031f710601110110805821d20000017716d12a11409602219519105103c27a2470001e51d81630c903c24723f4502d40002291b51b217d17716d1631551531380c907b04425422303e03416e16b44d,
0x118017116d08d02116934001d33f33e0f533c1f40002291d719718016d1570c10ad07b3f400918c0b602134134034245310b01208e08b00533f25d1761100f504044e2240fe09245133c42d44f44a44425a03f21a1c20281c01be14b1fb2372e5,
0x115f1551340c10ad07b33d17105d01e27e17904f27905119744025c1b41750700002291d71b519317e16d16315f15514307b44f4552fc45621a18023703921718c0002291d71ca1b518016d15512a0ad08d16e03e4472542240002291d71ca198,
0x117f17116d16315f1550c10ad07b00508e08a02101218b10d45810f04044e0923390342230442e50002291d71b519719317f16d16315f1551330c107b0f200f44e0f304045808800518b08f02116901d16b0902e50002291d71b519317f16d163,
0x112a0c10bb0ad07c33d17105d01e27e17904f2791b41752e80402c718b02116901d16e03e2542242e92fc1270f745b45721a18023703921718c0002291d71ca1b516d16315f15512a0ad08d01d16e16c03e03425422445a4590002291d71b5193,
0x114642b2590d34542e54412371801fb1f803902d34714b10610305c01115214f1011f721721a10828b05821d20000016d12a1140960211692c601d0001370c10ad0a905d0550f32c62c902116901d16e03e2542242fc0f721721a0001e61b1159,
0x116315f15510d0a908d07b0f200f44e0f30001b519317c1550c907b05704425422303e03416e16b0001931711370aa25403e33916e16b45e0fa0fe02c44e1f20f30401f107003a44044f45d2eb0692d402223f25d19703c45324745c18c04d149,
0x127c1fb45745325d0001ca1b518016d16315512a10d0c90ad08d03c2481f904f02d45327c1fb25d4510404624612e54600001cd1b519317717116d16315f15513710d08d07b05702d1f91fb03c44319144025c1b41750700001b519317e17716d,
0x10f746308800509018b08f03402116c16901d4602e54413f32e92441870530ef00e0d30ca00b23718014d0cf03901934715114b05c14c1490ce1f721721a0e70281c01be28b05821d20045f18c0001ca16d13712a1140ad09003c2481f904f02d,
0x10ca23718000b03914d0cf3470192240fe05c3ec46514c0ce0184661f721721a0e70281c01be28b05821d20045f1470001ca16d12a1140ad03e25716e05c01d14b1450002231710ad08e02d1f91fb03c44319102219525c1b41752e80404642c7,
0x142010f0f400019317e13707b06701b0491842d40202451884682e50001b516315f0bb09506104f03f03b24310705301114e10001942c0001f115f09506104f03f1fb02d45c1f945303c19719144007004044e4642e54413f32440530ef00e2fc,
0x125d1b51760001e31d91b318016d16114110d03124f03d3450b80b20001e21b316d16110d0b30340b800903d0b642303600510b42046a0f40001cb1b319317e16d16114113710d07b03101b06e00241906f00017c1701410c507b00908c005012,
0x114113710d0c50bb0a909506104f03f03101b06e03a0022d806f00019317c1571410c50a90090100f20f900f02c0871f100503a08c12a0f701246a1f310f0f400019317e15713706701b0251b01ae0360260b60b300946d17101e17804f279051,
0x117c16d16114110d0c70c50a90310b800903d0b642303600510b08a46f0001cb1b319317e16d16115714113710d03101b0b800903d0b642303600510b08a46f04047046e19606a2d423a24810704903c01124123e1064690001cb1b519316d163,
0x119316d16414113710d0c50a906103101b27a04f05127e34505d1ae24f0253e91b00360b60b30091761b525d00022b1d51b318016114110d0330310b30090260b817203d01e24f1b617934c04f27a05119702206a47025b17423a0001d51b2193,
0x112b0f801522312d04423b1932390490391831801264714750001cb1b519316d15314113712710d0c50a909506104f03f03101b34c27a19624f05103d46d0b847425d17604047347223a04924103b1070111fc10302d24623d1f818f0001cb1b5,
0x11931530bf07c27d05d31224f1b803d0260b80b20090b60361b01ad3272390391951800220201931840001b417e16d1531411270cb0c50bf0a903127d05d31224f1b803d0260b80b20091950b602203606b1b01ad00232707004034806c03a2d0,
0x110805821d20045f0001ca16d12a11412e0440153481290001931801580c50a907b47446d32b2791760001e21b318016d16114110d03146c4774780001cb19317e16d16115314113712710d0cb0c50bf0a903101b03923918004402012d127000,
0x147a02224219425d23b06900206d0710001b618016d15a14110d03119602205106947a00223b06d03a47b25d07104047941947824223c19418547646018a08e1480cd03e2fe02101817016d16a14646718c1470ba1f721721a0e71bf0281c01be,
0x10610391800ec02000e1870ee0001f01530bf04f01914d10005301124510747e18702018304947d23b00018016d15a14110d0bf0950610310b847403d32524f24634c2d427a19623e05103b47a25d2400001b31b218016d16114110d031051196,
0x103d01524a0d323c12b03f03a25a48104d48247b16a1460002231ef1c919318017516d10d0bf0ae0a909507b06104f25a3f903f0182591480002231ef1cc17509508f04f42247f0b703d24a03f25a04d0001cb1c918017516d15a10d0c50bf095,
0x117517116d15310d0bf0a909506104f10646801124510747e0491840201264220150b723c12b03d03a24a0d348103f47b48225a18e1490002231ef1ce1c919318017516d10d0bf0a909507b06104f10646801124510747e0491844220200b7126,
0x124405314d01941f25914804d0e70281c046021a1800392170002231f11e51cd1c91b519317d16d15513712a10d0ef09503c2481f904f02d27c1fb00022a1d716310d00e0ef0ca05300b14d0cf0193ec3334844664834804780002231c9193180,
0x118e0002231ce1c919318017517116d15310d09508d06104f47e1074220490110b724110603d46825924a0d303f25a18e48718818518248546021721a0e71c20281c025d0002231c919318017d16d13712a10d0ef09506144d44a4864532e53f3,
0x10ef0ec00e0ca00b14d0cf01941f0bb33304d48912d04446622416d09248821721a0e71c20281c010828b05821d0f517625d00020f1c919318017d16d12a11110d0ef09547e1074220490110b724110603d46818818525924a0d348503f31625a,
0x12170e71bf1c20281c01be10828b05821d20045f47c48b10e00017c16d15612a11405c3472570392fe2372171bf0281c01be28b05821d20000019416d12a1143410b608b18900900545534233f4860f645344f0152e53f34413f8244180053039,
0x11b519317c1550c905e41947823c1854762cf2cc4220b703d25924a0d303f25a18e10e16e0001ce19317c17517016d15312710d09506104f23c4764192cf2cc4220b703d24a03f25a04d34b16e48231414c0ca05c48047800e3472181820ec1f7,
0x148f48e2eb2e51881853f314d48024401948241f25918d1480bb04d48d16e03e25714c21721a0e71bf1c20281c006f25b0002282231c919317d17c16d15512a10d0ef0950612fc44e2240fe1800390001b519317c1551531380c94610f70f1000,
0x10610093f61920b627d0222c748627b19718d44648704d48e2eb25a2e53f33f403f2440d305342c0e71c20281c006f25b14d46021a0002231f11c91b519317d17c16d15513712a10d0ef09509208d3f619227d0090224860b627b1974462c7487,
0x10ca00e0ef0530002231ef1ed17516d13809508d06704f03d4762cf4220b703d24a18e03f4823330d40ce00b0ca48000e1880ef49146021721a0e71bf1c20281c010e14b0cf01915105c4900002231c91b519317d17c16d15513712a10d0ef095,
0x10281c01be10828b05821d20045f47c48b00017d16d12a1141112e53f324449348f4922170e71c20281c010e14b0cf14d01915105c4900002231c91b519317d17c16d15512a10d0ef0950610b742203d2cc24a14418e03f4820183330d40ce00b,
0x11430a907b06905714d0190533ec0ef0cb0002231ef09508d0544732d124618f2d82e24220b703d24a18e03f4820183330d40ce00b0ca00e4600ef49305348024218549414d0cf01915114b05c49048c25b1b310e04048a1f721721a0e71bf1c2,
0x10264771ad0251b24970f410f1b447818e24f0b20090b703d24a03f25a0bc0001ce19317e17516d16115314112710d0cb0bf0a900b0ca0cf00e01933349641f14804d0002231ef1cd1c91750ef09504f03d24a0b703f2e025a0001ce19317516d,
0x11b519317e17517116d15310d0ef0bf09506104f46616d3164600002231c91931710c50aa46616d3164604994220b703d24a03f48225a18e1494984802421941850002231c91b619317e17517116d15312710d0ef09504f27d05d3123451b8173,
0x110d0d90c50a909506104f03f03103a06c12b23b00201546d06b1262450224694681951f823e19031202d32527d1fc17705d01e1b81730261ad0251b249749b0b200924f0b703d24a0d303f25a18e0bc4984804780700f410f1751b40002231c9,
0x11370c80c30a905d27d31205d46d1b81730261ad49d0b210700901124f0b724110603d46825924a0d303f25a18e0bc0001f11ce1b519317e17516d15312710d0a909506104f2cf10b4760362241b23270251b44220001cb1b519317e16d153127,
0x12242fc12a0f74622e53f314d01924441f25918d14849804d49e1b425c1800390002231f11c91b519317e17516d15515312710d0ef0a909506104f4864534431971751b425c00017e17716d16310d0cc0c90a908d0512c91951920001e317b159,
0x116314310d0c945b33e4864531974402e53f314d01924441f44f49804d2fc18e22416d49b4601684a118003918818249c49a07049548b47c45f28b1081c21bf0e705802821d21a2171c01be1f720000016d12a1141111b20252c71b349f0224a0,
0x11f300019817e15713301d21803930318102012801512a34e23712c04400022720e19719517e14310f0c10bb09504100b21b03e3032532380ce14c00020e19616f10f09509033d17105d01e27e17904f4864531751b427905125c0001e517e16d,
0x118d16816b0001cc1b517e12911410f0aa09500b3221bf30303221803918102018312804901523b12a34e23712c0002271b519719417e14312911410f0c109504100b1f103a02c12a0f901501012c0f246f00f08a0870050fd09103422412e0f4,
0x12fe03e21b0324aa0ed0531871810001f119716f1290ef0be00e0ec0e80390282161bf0001531280ef04f23b04934e1831260001b519717e1430c10bc00b03221c21b05803e4a42530444a720016e0ce14c01814814418b4a606c00207008f021,
0x115f10d06506303e25621b05c03228b21c00022720c16f12912a01534e12c0444ac1821280204ab4a914f4a84a606c0021be16b16e07008f18b02118d1680001cc1b517e12911410f0aa00b03221b21603e03925323800019616f155129044253,
0x10ce15005c28c14c00020e19716f10f0bf09509021803930300022720e15315110f09504105324314e03b0191071014af18f02224119304923a03a12a01512c0444ac1881821280001b519716f15b12910d0cb0c009106310202d0112f8000163,
0x101818d1481be1f720014416816b16e0001cc1b517e12911410f0aa18f4af0222411930491830204ab14f1014b24b010915005c28c14c00020e1b519716f15b12910f10d0ef0cb0900531860ef02000e1810eb4b10c923700b04414e0d04a4019,
0x14780202371800390eb00e2451880ef2390910342240001f21cb1b519817e16d13310d04f0314b10eb18000e4690ef0c905300b24310514e0d003b0191071014af18f02224119304923a4a64b315005c28c1090584ae06e06b4ad08f14c0ce021,
0x14b507010f1b40001ef1cb1b519817e16d13310d09506304f03f03110202d0111fc10705d42324f1b803d0261ad0b80b20250091b20b603610b42201208f08c4a623a04910f1b40001cb1b51b319817e16d13310d06303108f4224a646c44f184,
0x10d012c04418624305314e01915005c28c00022720e1f11ca1b419719517e16d15910f10d0c109504f04105d24f1b803d0261ad0b80b20250091b20b603610b42201208f08c4a606c00206b0221fc18f02d4af10210746803b2411934b6243053,
0x11280444b24b714e0d001934a1502580ba05c04d4a414c1490ce16816b16e07010f17510928c00020e1cb1b517e16d10f10d0ef0aa09509024f03d05d0b81b800934f0b606f4a500206b0221fc18f02d4af10210746803b2411930701751090ba,
0x10100fd33903400019713713307b05b24f03d05d0b81b800934f0ba00022b1ca19717b16d1590b107903500b10202d0111fc10705d42324f00503d08e08a0b81b802101200934f18b10d0b606f4a500206e03a23a0494b812a18601505312c188,
0x121d1150d10a501f0130113cb22d13103722f1cf04e38821f39827322126205f3fd3550a60002391d314b1450f30280502840c43a000a2340c00001db14c03b1053e00110001ed1b50bd09506506305c15031401910910000022516f12b095064,
0x10342220fe04431731316c01d0002231c91971801590c50ad0a90791ad0253121b400022d1e11d717e0dd02e3d420216516207305b01c00407d07707400021d0a501301201c16707502e00320207c32305b0ae2723952a80aa2c5261288000230,
0x12a61aa2a12b52a930800022f1a31811451150f70890813de3e11372c411b0001af18114b08202115205c4bd28c10910405802d1fe1f500022320f1ed1b511010b0bd04412d2220150340f82cc2ff10e0b50bb00019717c1350c50a908f079034,
0x113f0c506901a03618a1b20251ae3f602625017917303d3420b70b40b10090bc44525b1b30400f712a1443f41470002291d71b117f17d17716d13708c07c0090bc3424491760002291d718017716d1370a908d05d03326304105e1a24080242a4,
0x121e0cc14a0002101f117917315f08c04f0322171c10390280ea0e74cc21c1080581ff1bd00020f1f117915f15511203d0ca46800e0d10cb4cb0001f117915f0ed06104f03d03f0d343000b0001790ed04f04103d03618a10d02101208d08a000,
0x12071450a009d07204903b01f3fc3bd0002391ad1a51a311509d0750270572760c804e00a22f0be35d3a53780e500d1c70e30001a40f60e906f04905c28c1520580191080ff00022320f0930620190ff0d14cc4cb1c003221903e25615105c28d,
0x11000d01270001b519709509407c06503d0281bd1c102e4bc4c501114d4cf01915228d05c0002252231b516f11310b0eb0bd0930651664c102e0033d407300415c0840751650000cd0a409e0172733c305f0061600940831130a339d119000239,
0x139d11900023914611209d0720490ef00e4cd0eb2182fe02e4bc1bf1bc0e70114d44cf4d51f710402d23e1f90cc12725a04d18d14715228d05c25603e25204412d17001d16914414a0001b51971661090c408c07c0eb2fc00e1860ed0cb4bd00b,
0x10460380c800a0570be27638104e37f1c72ed3783a50290270e50e20df00d0dd01c1981623842bb11611317a2070002391160a507204902702304827309e05f00616009401b15e05b27009900023921f1ad1a609d4284362ee2021132bb1160a3,
0x11120a300f16238401c07a07700307b05b3210730040810134d91662024db2ec36e17a20700023911611209d0490270230070a407e39d0041180820000700270172800500543da1b90820273780c32870df00d0e60570c600022f2070e909d049,
0x100e1c40e90281c00322160ea03918818200015312b0eb0c009303d03a1f106c02c0021f307000017e15910300b4c71201ce01404e2ad22f1302b731e0e411e31b13504620500022f1d31a31181150b908904a00307b07705b01c202166000221,
0x11ad1a311509d0752a13d32c44be2bc43f2ba2be0001ba1a30a50770490130110321c04aa0280e900e0ed0ca05300b14f0d10194e11870204e000015d15312b0eb0bb09306503d03b24510605301114d0ff0001ef15d09206501942c0d10ca4cb,
0x12be31e1322c42a94e722c0001d31ba1a31150a501301131e11a4e301412422c0001d31ba1a30a50770130113cd4d107f2700044c10740001ad1a31150a509d0750130124e34c115c0840001ba1a30a509e0770494d84d13fd28a29000023421f,
0x14c10770741660001161120130123b33cd4e607f15c0044c10744eb1240001ba1a31150a50132c42a94e94e34ea4e81c90001ba1a31150a501301116431d01c0e10db0001d40f90a504a4be2bc43f2ba2be00014c0a50490130114be2bc43f2ba,
0x14ef4ee2a20e10002331b91a31830d108104a1cb3e72a72ac1220412882612a20002301831450f10d108128805e0554081ab2a40241cb1a73e71a62b704a31b22b12f0e42a20e10002331b91a31460d104a0954dc01b3cd0db08507f15c01c004,
0x104011001208a00518b08f02118a10c0b524606b19700022b17d1641420cc0c101b3cc12f04131e1251224ea01422c1c91244f013604611d20429025f04827520716401c0db00023a1a31160a504a22f04e0373e722d1ce1cb04a2a441d40805e,
0x10b30250091b00b40364f41761b500022b1d51801410aa08d0330ba31600918b0b60001440aa08d03335318b0ba2fa0090b80b303d02624f1b617205d01e27e17904f27a05125b17400022b1e51d517c16d0ab09027e04f05d27a24f0513ea25b,
0x108800013305d05901c05324418603b0202421850001f11b615d0bd2390394ab1812162190001f11291280ef0be03221e1bf0580281ff1bd00020b1291120ef01e17817104f02627e1b800022e1d50e10b304f17827e01e05d17124f0263e91ae,
0x135318b0b64fc4f34fb1fc1f907117625d0001b519718016d15d15914110c0ab0900790b831803d24f05d4f61ae0251b00361761b500022b1d518016d1431410492412d403b19623f05103c2792460001e51d61b516515d0100fe0f003400f091,
0x105c35325621a16f0ce14c0001f11791721130c50bd0901bc02e0284f700020b1291130ef0ed35318b0ba4fc47e3250494fb24123e03b10701110202d4fd25d0001b519718016d15d15914110d0ab09007906324f05d03d4f60b81720094ba0ba,
0x11500a204900d00509233f03433c33b3390f51f400019718015713307b01b01914e0d105300b0ed0c90001f109105003f0201861820533e80ee0001f11290eb0bd0521820392160201860530ee0eb03200e1c10e94ff0c900b1c30d303f28b258,
0x11a40270180794dd0270db0de0002211120e904a27505f3de2f23cc1243cb1342343a023622d03722c1c90002372331ba1ab1501450e33ad00d2770e55040002311ac1a41501450cd0a207504900d00307a0733a53dc4db355161086000231207,
0x12ec01b50a20504650936e15e2720002392221ab19f02701301f17a09702f00620909e0482742a805f09315f0002391ab1a911709e3f02742a805f09315f01b08500450815e2720002392221a40270133f035b2a826109341b2ec36e0002391a9,
0x115011206f0270140270de11350c0134db0792ec00308408107250b07d26439a23336e0002392221ab1501120273541c925f37b4d83743c12f62ef16201c0dd0e300d2770e53a51130131662020810840002391ab15011206f049027014004085,
0x119623a05104927b24204f03b24623d1271840001e11d717d16415f1360be05f0f04bb00f0920890054ca10f0f400019717e13f1330c507b01b1b80263011ae04f0253001741b30001d517c1600df0dd07b05f50750c1130130810002392211ab,
0x11c704e51222f2760370570bf0c83c300408501b0950002392071ab1a51450e90cd09d0490270240171c704e5121cf3d13bf22b22e2bb1160a339d1190002391ab1a51460e90cd0720490142ef3c10002391d11ab1a50f50e90cd04901442d33b,
0x10e70cd09d04902801501420850a04851509b09e5160002391ab1a50e90cd0720490173093842bb1160a339d1190002391ab1a50e90cd0720490230e351200d2770e551451300408501b0950a339d1190002391ab1a50e90cd09d072049024017,
0x10e90cd09d04902801741700a0bd5180502800544be1b92bc43e02726c1122bb2f201328a0813fe00408501b05f50a27420804809b09509e51725e0002391a51820e90cd0490240170e24bf00d1c70e35123db25e0002391e01a518214b1450e9,
0x14192d000017c17115b1410c50a907b05f08400451a07f51b30951925e0002391a51820e90cd0490173844db0002391ab0e90cd0b504902702301741700a0bd5180502800544be1b92bc43e02726c1122bb01308100407f51725e0002391a5182,
0x117c16516107b05f1c403f4aa0d20c925900b04d0d01490ce01901815014a05c25703e14516f01d16d03409100508c18c08d01202110c18a2190002251531421331280c50a909506700e3e82ce2181c10320001531291270eb05317001d03e16c,
0x10ab0a90950670090bc3f404d25834a0002251cb17716d0ef0950500312884c72b52c020725e13b14039b13e0001ac1450b90860811330382a15063692732a441d1ac28a26205f3fd3550a600023914b1450f708902823d03b03c3002480001da,
0x125b06f17400022319317c17516d1330ef0be0a908f06604f08849700549810d08d0ba01202142210c18a0922ff0342d212710e34b48218700022319317c17516d1330ef0be0a909508f05f04f18903602151f16a01d0002251531431331280c3,
0x107201b0840943e14d01130130810002311ac1a41450cd08007506f0490140ba49800925a0b303f02624a0b817203d01e24f1b617934c04f27a0511972460222d419206a04900223c06e03a1f012902c0150fb0f85251041071011271841871f2,
0x11ac1a41450850800750490270173a927722f3ad5294d00943e10002311ac1a41450e908507506f04900f19d39c2b019b1980000f50ce08519d39c2b019b1985274d01130130810002311ac1a414508508007506f04901437835e27722f3ad505,
0x117517016d1330ef0be06604f3a852a3ab16702e07c20205b15c2ec52b0943e13230ae3950aa2722a82c020709c3550002392311ac1a41450850800750494dd02e0751670033ab07a52a0730045284db3230ae3950aa2722a82c020709c000231,
0x106a04900223c06e03a1f002c0fb2d212903401522412e16f04403e4ac52d1071011271841871f225b06f17400019317c17517316d15513312910d0ef0be06604f49314d0cf03401916c15114b01d05c14614c52616e25510118710e00019317c,
0x10ba0b40910342240001cd19817b1571330ab0900321500194960d00cd51e4211c22ce0001ef1761531291270ef09501814814a04d4980ba00925a0b303f02624a0b817203d01e24f1b617934c04f27a4f305132523e19724603b0222d4240192,
0x118a18d02108f53153016801d14618412901512e1270910342240001cd19819317b16d16113310d0be0ab09003a47d23c04947e10c01211008a0400054a60910342240001b319817b16d16115713310d03101d1103500400054a608f18d35304d,
0x10b64fc4fb1fc1f917625d0001b518016d15d14110c03103a47d23c04947e04047242208f5310ba04d14801853209112903401522412e16f4ab03e1f71be1271840001f11cd19317b17316f16d1611331291140be08b03a47d23c04947e04046c,
0x11a91a402018112803901523712c0442240f70344fa09100508a0121100f50001951801551330bb06901d41f4cf14a01814800020f1cc0ef08f06204f42234b14c41f05c4cf16e25500022520f1701420ef06204f03124f05d03d4f60b80b2009,
0x110d06303323a04903a19306e0221973ea18f05103c27a2472fa1fd1fa25b0001b517c16915914310e0331ce2a404e1c91cf53940813a1c70002321831450f607304e22f1ce03702a22d1ca38a0002321d31831450f90732a82c009c2070001ac,
0x117516e1571330c607b08b5032e40001971801571431330d907b04d0ba25900903f0b924b0001cd17516e03300e0e95014f71bf02e03220021e0584ae00022720d1f116f12910f0bd04f06b0223ea18f4af10703b2411930001b417c16915d143,
0x127910d0b405101251025c1b417510f42e08a00508e02154019702219216816b0001d71b51b219717b17516e1571530e10c90aa07b01d17901e04f17127902605133125c1b417504053f1b00ba03604d0b50b20bb53e18e18b0001e51d719717b,
0x10750180570c654400a43f5430be0372ef2302781c70830001d41450cd0a50183052af0e000d2860e50800740002092080a50490390181642b001c0e10db0000f50a508504a02617133101e1b417500017e1430e10b303101e17117902604f331,
0x108d04f01411a2a90162c40001a314b11508307501411a2a90162c454820754708600021f18114b08307501815c01b05b0942723e153800021f1ac1a40a15462603de00021f1ab18114b08307501839e26f17d40940000021f1ab18518114b083,
0x133354b4210002231cd0ef09508d04f03f49352f14d0cf24401903b10110701154c24004919348f0ea2160390002231b519317c16d15515313812910d0ef09308d0670611f82e502d1061030001b510d0ca0643334213ec0d00002231cd0ef094,
0x10002091d11450cd0a50490180131134db3850002392211ab0cd0b50a406d02702301737835f27722f5053ad2ee4d01130134db28f0a605f17d08116109b39e00440f53826f54954a27325e20700021f1ac14b0cd08307504901500d0cf00b019,
0x10df0af01814614701d04d16918d2c70bc0b600017c1370a908d05d0364630f10f70001cd1b519317717116d16315f15513710d08d05e23804454d2242522551c121803221910e0001b517c17016d13812910d09308d0615440c705727604e545,
0x13d40001ab1841140cd01741600a22b0bd00014b14604903b02901500d4c64ef26105e2902752ec53a19a1c53b704e5515450db01c07616709401b08615c05b07c3d42030001d118314b1451140cd07301848630105d1b802600022b16310d0e1,
0x13d73d926c3d62bb28843501343e05e3cd3e54e43fc2c413711c54f25e2075580db08408107201c00415907c0790760733973d415820316712125f26200018414b1140cd01755030909e3cd0483ca25f20315939715801c076167081084004073,
0x145534200545333f25d1760f50400f644f46201512d04422416d0920002291b519317b17716d16315f15513810d0c90a908d07d03355a5573d743e0001f91f718114b0e708107707104902901500d3d63d50002071f918114b14508107704903b,
0x11130831593971580db01c07616715c05b07c3d420300018114b1140cd0810720131112bb02726c1bb3d755a43e0001f918114b1450e70810770710494b546810410110503b1070001cb1b519817e16d15f13306604f03f0310b634118900908b,
0x116808e01d00516d0920001380c50ab01900f0f00890100050fd09100013605f05701900509108903400f0fc0f00100f701522412e00019807905f05701954955912104112211c07c3d400018114b1140cd0783fc2f535b5173e50a339d559119,
0x11450f30830705383fc3c14d807c35b3e50034340840720c62ba11305755e0e50df00d0dd07701c1630232ef5640be0372302781c72ac3d60001f91a918114b1450d10a30810770492a713b2a25291981c72ac0001f91811450d10ce081077021,
0x116d10d0df0bb0b109504f03f0342a95482073de1210413cc16129027512512213212f01611c00023a21f0f90810780573b63b70002071d114b0f508104903b40925e50950b05b15c2ec07e4db36e0074bf0a439d11800023921f1d319f18514b,
0x103712f01611c22f00021f21d1d21ab14b0810782a95382070001ac1a908107801512e1260440202381810001931540bf07b03f25a24a04d03d0ba0b70001cb17516d0324691021f823e02d3251fc17705d01e24f1731b803d0260b80b20001b5,
0x11640cb0bd3cc29004150a25f01b04809509e00617b09701f17a2ad2a809904727115d56d56c12f01612212511c20115b3971561cf0001d214b11008107835e3a53780de02711307901300308107250b5664bf07d56805b2771c61cf122135230,
0x11090af03103221d21905803e28d25700022820b17112b03a23b06c04900219406b5700700001f11b117e15f15b1090df0bd06519531202224719003c1fd1fa02d2f856f0001f11b117e15f1090df0cb0bd0650491934f902223d18f0001f11b1,
0x10eb05403f0530ed18800e56b5763e80001ef1931551290eb07b05303921651e0001551531290eb05312e4bb01522212c00019413707b05b1ef03a02c2c81f30700001b117e1591070cb04d2580bc03f00924a0b803d3020001d91cb179169165,
0x11aa0001fa1810d705e2634080412211a239802428821f1aa5792a62a12ad2c430853825e20715b3971560001ac14b1451100d12b30e12b956516525e2ad3082c453815b3971562070001f91ac14b1451100d103f1c30d202800b0e90cb000179,
0x13e500343f08407200a4e90c05650be0e107703702954501c2302781c71991632ac02356457b2a62a116515b3971560001ab1811451100d10810772b32b93082ae57b2a62a10001811451150f10d108107705e2634080412211a239802428821f,
0x13960a00070a707e00023a1ac1460810390142743fc05f2730002391ac1a51a309d4d83fc35b0a700743507c07613701612f07e0840001ac18114608104901401043f3d32ba4e90770df00d0dd0001460a80a508104901335b4d843451707c113,
0x111c3e61311120133e508108400023a1ac08408101407654300319a07a57c0270e10de20725e0001ac1450e708508107704a00d01c1640762b30032b707a0e40e10db30543e0c843325e2bc1120130813e508430840f07f07216120721f3980d7,
0x107a1640db3052b843e0c83a04be2342c45833e613125e2bc1120130813e508430840f07f07216120721f3980d73960a00070a707e00023a1ac0840144be55b43e58252258125e26c2bb2bc30840f07f07216120721f3980d73960a00070a707e,
0x107f0a001301b0073e51610a727520725e09c07207e08108400023a1ac01400307607a01c3051640db3e62b843e0bf0c83a04be23425e2bc1120130813e508430840f07f07216120721f3980d73960a00070a707e00023a1ac14c01407600301c,
0x11cb17d16e1681651371090cb05d0071682c702118a0361b218e02504d1ae0ba0b43013021741b304f27c05d1fc02d1fa2512480001cb17c16e16816513710905d52258212f55b01656c4c658558421f39809b3080d726c00640f3961122bb094,
0x100017a0eb05303f1682c702118a0361b218e02504d1ae0ba0b430130204f27b05117425b1b304007100219606a02224618f03c58825103d24a25900017d1781691651371090cb05d00702206a41a00225d07104058727c05d1fc02d1fa251000,
0x10df0db03503100e0ed3e83e018218500015d1290eb0c00bd09506305331c22f04e2b357b2a631f12f22e57c56c20725e5382a809c0dc1980231630001ac1a90d10a608102d1041f901103c10523d00016715e10906300e0e80c902800b1c40d4,
0x14df2520f904401012d12a1270f70fe22414a16f01d14416d1062412440001cd17e16013810908c07c0330345625634ca18e04d1451480f410f0b40ba00017e13308e05f03201110a0ff05801928c15100022620b0950630260b2331009000143,
0x10040740854e901b5861615935921662020001ac1a314c1120494d858027405f27300023921f1ac1a309d4e94c115c08400014c0a509e0491c253e32248b02e1f602d1040114ae1fe10858f14f05318602018504928c23a05c03a25721b06e03e,
0x100a0bd0c75055045964db0c228f0a607b03805f05b23108616115e39a54826659513311b2022730001ac1120cd0820810040130731134dd5070db00022111206f04a0172ef2b01c716401c31e0e10db5941322c41661300001ac1a31120cd082,
0x108107704957b55e2ba2a64c143743a4e515c0841660001a318114b11209e0810770493cd59300021f1ac1a309d02701707a0034d00732ef54f52c12f1321210162f51374db59328f0a607b15c05f05b08616115e27300021f1ac0cd0a2081049,
0x10162a956c12211c57c20220725e16401c0db1661c70290e10001ac1451120f308104a59b2be57b5450742a63d30044ec43f0855863e501b59359a5942a954859816620220725e5970001ac1120cd0493d63e200023a1f91d31811450e70a509d,
0x10002391ab19f18515014b1451120f308304a2a657b2a12ac0001d31811450d108107713731b0162b712f0e40001d314608104a13731b0162b712f59d1c702919902316401c0e40e10db59c5971660001ac1120cd596566086161135132548272,
0x127215e0002392221ab11709f1130273fe0790733215962ec15f05f0de0002392372311fd11206f04a2615a005e1222630002311d31861450d108153a25f05e04829027500023a22f1ab1450f60732ec15c59605b36e50d4bf5662021c70290e1,
0x116401c0db16659f1c70290e10001ab1a41120f308104a0271130790130030810725095a65665a336e4bf2020de07716401c0db16659f1c70290e11321350161370002391a41120f308104a2ec15c59605b20200023923122111206f04a50a01b,
0x116005b05f15c09308415f00023922f21f1d31ab1a309e08904a02711a31e53a22c05e4f04ef59f1c70e10002331a31830f60d108104a4f02a125f2a90484f129027516401c0db00023a1ab1a31450a508104a25f4ef0485a22755a711a016137,
0x116401c0db1660e10002392311d31ab1a311206f04a02728a2f25a405f00023923723111206f04a02701b16015e5a45a64db2ec5ab3fd40828a5aa4ef2022a216401c0db0e15a959f1c71660001ab1a31831120f608104a4de2042a85a550b272,
0x11451120f307304a13231e2c41300001d31a308204a20450b4c005b5ab15c0930842ec4db5ae3ca2625ac5a95a859f2020772a216401c0db1661c70290e10001ab1120f308104a2044c00465ab15c09308420501b5a51605ad15e5a62020772a2,
0x12391ab15014b11208307507404a5a12752603de1205b113103713011b26d39e26f03823139a2665b01c70290e11335af0001ab1451120f304a2613de5a22755a112201411b26d39e26f03823139a2665b01c70290e11331310371305af0001ab,
0x107315c3964dd05b0da50d05e3fd4081ac0242611a15b41a504a1250145b32020db0002391e01b71ab15014b11208307504a5a650d4db3ca2625490412021220145b30002391ab18115014b11208307504a5a650d4db3ca26254936b120202000,
0x107530700d0c70e205738827659e5b621f3982210002091fe1d01c218318214b1451120cd4081ac05e36a26125f3de0482902755b537d22b0bd1375b203823139a2665b013311b5af1c702919902316401c0e10db16659e0001120cd04a3da079,
0x12302781660a700023a1d41c218214b1451120f50810492ba4ed30511343e5670df0e500d3071300be03723004e5b73b71cf2f038a53a41d1c836a3691ac40802f05e11f1252610143de5b62900a720836b25f04827559e00023a14b1120cd083,
0x104e5a05513b700023a1d31d11811450f50cd0a50810770495b704e3b71cf5395b930c2a32ef4085a205e2611a15b629036b25f04827559e12412f01611b5b800023a18214b1120cd0834c12ba15c3053e511343e5670e50df00d30722f0be037,
0x10cd0834c12ba15c3053e511355e0df00d5bc0be0372305bb3b71665b60a73d657b1a312f01611b5b812204125f04827559e5ba00023a14b1120f50cd08307501c3ef0dd16600023a1d418111204e0493ed00d0c70e24d305702901c2761c5164,
0x12612901a15bf0c103813413711c5be25f04827559e5b600023a14b1451120cd3ed0e600d0e555a3d343f57b3e51a359a0411662c400023a1a318318114b1120770490395a01c719a5bd1220415ba12f01611b5b825f04827559e00023a14b112,
0x150e05b4db50d2ec3fd40820259e5b60002392071fd1501120cd09d43f4d73d343716600023914b14611208104943f3e53d34375c02c41375be1665b600023a14b1120cd5b704e3b722f5b95a20371312c412004b22539922a1a80241ac40805e,
0x15b65c100014b1120cd09e5090a605b05f15c08415f5c42c45c22025b65c100014b1461120cd01b50416007b05f05b2f250d3ca26236a1ac28a5c320259e1372c40c700a0c20381335c25c15b60bd00014b1461120cd09d00307307a00407b3a5,
0x11481450cd0a009d0730490273642f62ef0002391d11ab1480f50cd0730270c80574d20002392072051450a009d07204901f3642ef1d01c70002391d41ab1480cd07302712059a0142a92c420411e50950b5a50a616005b05f15c08415f20259e,
0x10a009d07204901f30d2f62ef0e300d0e53c30bf0375ca0060995171133fe28a2f205f0851602ec36e0941200002391d11b91ab1821450cd0a009d0490270e55c800d2760e304e5c95c70995171133fe28a2f205f0851602ec36e0002391d11ab,
0x11ac22539922a3fd5c100018214b14a1120cd0282ef2b00e332000d1c50e504e3c32300bf1c90375cb5ca5cc12035b0064d80995171133fe28a2ec2f236e08509405f16000023921f1ab1450cd0a009d0490270bf4d203727722f0002391d2145,
0x15c55c600022214b1120cd00d3070e53b756722f1300be0375ce04b1a802453a1a11205c53ca59e3551ac43f11939d0a35b616622539922a3fd5c100018214b1120cd0285b704e3b71cf3cc23022d5b628a53a1203555c53ca59e04b1a80241a1,
0x100408107401300311207955e4c609d04812226011957b0411ac39d5cf3fd3ca07f0a359e5b65c15c507b05b5d020200014b1120cd0280810132be11255e4c61222600415cf21f39811922139d3fd3ca0a35cd09401b15e07d16620259e5b65c1,
0x10a300014c0a50490280814e901307a11351b30927005b09515e4db01b2ec5cd36e20259e5925d25b61660002391451120cd02700407308100301307a11351b3090954db01b2ec5cd36e5d107b27005b5d05c65c55c120259e5b600014b1120cd,
0x14d70df59200d0dd01c1625d616600023914c1461120494e907a0814280134db2ec4364d736e5d35d55d426639a5922315d25b61662020001120cd4e907e0740073cd0a75925d400023a14c0a50490740044e90810131122bc4be43f11939d07f,
0x141e2ec5d811e01425e1200411a20244081a61252632a404a4ee1cb1a71c93e74ea2b731b0e45d720219816401c16216614339c19b5d612f22b26639a23100023914c1461121605a55a45964db4083fd0002391fd1ab11711204a0174be43f2bc,
0x116622b5da27529016100023a14611204a4081ac05e36a26125f3de04854813731e4ea1c912422c16620212f5da27529016100023a1ba14611204a4ea2b71c931b0e44ee5d52905d926639a23116401c1625d616612f00014c14611205b27215c,
0x11ab15011204905e4082611ac3de5dd5481372c411b5de1612902752025da00023a14611243f3e53d34371665da5dc00023a14611208125f04836a54813727516100023a21f1a414b1460d725f36a0481a654813704a4ee5db20216401c1625d6,
0x10001a414611201b50416007b15c05f05b2f250d3ca26236a1ac28a5e05b520222b5df11b37d0c700a0c203813301612f5da0bd0001ab14611208301b1605043dd07307b15c4dd05b50d3fd4082020df00d0dd01c1625d61660002392071fd1e0,
0x10411a20244081a62632a404a4ee1cb1a71c93e74ea11c59f0165c22c45e25df5da22b12f20219816401c16216614339c19b5d600014611250459607b4db05b28f0a615e05f54954827325e5e10c700a0c203813311b0161372020bd12f5da5df,
0x101311337800a0c805727604e1c70290e50e200d4db5d85e404128a26305e4ef12111e2021980dd16401c1625d61665e33550002392311d11ab11208107603905b27215c41e2ec00023923121f18211701805b27215c41e2ec5d811e01425e120,
0x15292a453a40814339c19b5d65e30002321b918311207313b5292a453a4085e51210145e622f22c0be2c403713713111c14339c19b5d65e30002391ab14b11208457c12011d19816401c1625d61665e30001120810770744dd5a5073085004081,
0x111202701722f35e5e53780c111303801350c0815e90e500d4db5d85e404128a26305e3555e81354ef36b01612412111e11b2021980dd16401c1625d61665e35e70002391ab14b1120764dd07350b0041625d60002391ab19f11202701701313b,
0x10840810722021980770dd01c1625d616609e0480002391ad1ab11207506f02701404e27622f05735e0160c83781333c31131c70384dc01302950c0840810e50e25e900d2045d802f1980dd01c1625d61665e35e74db0002391fd1ab14b119117,
0x114b1123214dd1625d600011209d01700f54a20450950b05b15c08400023921f1ab14b09e08307502750954a4dd2040735e90045ec2085eb4db1625d65e75ea0002391fd1ab14b1191120270174d00293bd0e24dc00d0de0271130794d8013003,
0x154a2021980dd01c1625d616620725e0a628f05f2735f100023914b11208307501436936b41d1ac2624085f05ea5e714339c19b5d60002391ab14b1125ed28a11f2f201405f36b27425f5ec0040735ef4db2ec5ee3552025e75ea0002392311ab,
0x11625d61665e31615f40001ac14b11212204157c12111b5f25f325e2075f119816401c1625d61665e300023914b1122c457c13711c19816401c1625d61665e320725e0001ac14b1120841134d00130290810e200400d0735a64dd15e4db548549,
0x100014b11205e5e84ef12411b19816401c1625d61665e329025f11d02f5f62080485f52755f400014b11207605e5e84ef5e62a12c411f20619816401c1625d61665e329025f0485f52755f400014b11a11257c2a92c454825e20720219816401c,
0x111d0141662025e313226639a2315f85f90001120754d14d82085d55d459202f31e20423004603713611b13001611f11c1662025e313226639a2315f80001120785e805e1c92613cc3de12511c0145f711d02f5f625f2080485f52902755f45e3,
0x11010114825361c20e714a0181481062441be2000001cc1601140ec08f5e525e22f0be04103729026313105e5e80164ef5e612412111b5fa5f91325f85e316401c1981625d61660001124d84d135b5d55d44e531e04a23022d0371305e6123120,
0x117116012b11003d5fe5fd1c05ff0285fc2001be14a0181482440001cc17116011408f07b0114cf1013ec4960cb10624400022320f16008d05405c57228c21c32203200022317112b1291140eb25203e57721b2180001ef17112c1290eb07b053,
0x14e210124018358f15104905c6015726021fe1bc02e6000cc14a0181481062415fb0001cc19717116008f07b5fd1c05ff02821e1c124400022317116012c0eb08d07b1814e24f918610505301114f10158f15105c5721062441bc1fe0002231b6,
0x11901930001b116715f0ca4a919406b00019717e1430cc0c10bc21d5fe32200022317112b1140eb1c05fe02821b5fc1be03e02e2521f504459112d60322414a16f01d14401814816d5fb0001cd1cc17e16013808f03301512c128044020238181,
0x12380001b219717e1541430c14e22431860001ee15312b0eb09306503d1950226086071fd1fa02d1942f804923d1844e20204e00001ed1b117e15f15312b1090eb0df0bb09306503d31031200022d1ed1e117e16715f0df0bf03b23d24203c049,
0x10a504901701555030908109500401b2ec5cd36e5d55d40db15c05b00022121f1ab1a514c1450cd0a50a401503b10758b01160c00020f16715f10906102e1fe1f705802d1091035fb00020f10906406e03a34e12a01512802023a18318112c044,
0x10733d415939715820305e29026125f04827525e00023a1821451140cd0184bf36e5452ec60f0002391a518214b1450f30e70cd0a509d04901500a0be0c60370572302784bf4db0133d743f0811bb11300451c0002391a518214b1450f30e70cd,
0x12786123d726c2bb0130810046111c525f02943f05e0485a23e52902756100790db15c05b12026160e25e01c16707c0760733d41593971582030001821451140f30cd1cf04e5390002321d31cf1831450731cf53955654512060e01c16707c076,
0x13d41593971582036140001ab1861451140cd54f11e23102f39a20626613758020700023921f1ac1a50cd09d04901500d51c3bb5510e00e600d1c60e261325e1593971580db01c07616715c05b07c3d42030001821451140cd00a0c63e6057230,
0x13e55d51612756176140790db01c07616715c05b07c3d42030001451140cd2ec55926204161660e6151593971580730db07501c07616715c05b07c3d42036140002391451140cd55f55e4c609d57b0481a32600790db56060e01c16707c076073,
0x160d1911751b425c1482595fb00020f1cc17e15f0cc0a90615171130830002391ab1a50cd07204901311808139d0040a408055743f00014b1460a507104901500d43f5573e55d50a700023a1460a509d04901500d57b2a655e2a14c609456001b,
0x112c0cb09508d06104f00948049618500e4400ca23812d54e0442552521c12180001cd19717016315f12c0cb09508d04f0094be61a2bc43f61b61561961815c0750db05b01c07c0790760733d415919e39739f15820316724e02e4431f51f81fb,
0x128b02854e0e80ca00e1880ef00020f1f21cd1970ef09509008d04f25603e05c2521500440192380d003900b0ea0c914c0ce21821b00019712c0950900500ef46800e0d00eb01903915023705c04425625303e61d21821b0002271cd19716315f,
0x12565ff05c62200e61f14c14921b21e1481f81f51020700e81c00001cc19717e12c10a0ee09509001d4b416f18503e4b205825528b14621b21e02e5fb0002241cc19717e12c12910f09509003f1c44300280001770ed0eb04f0414b20581bc255,
0x123812d61c04416e2524ae05810910601114f10121821e1f81020700002271cc19717e12c12910a09618044103944023812d61c04416e2524ae05810910601114f1016231c014c21821e1f81020700001cc19717e12c10a0ee09016e61c03e61e,
0x114c1c121821e1f81f702e1f525804d62614961f5fb00019717e17012c10a09509061e61c5ff16e00e03e0ca25654e05c6226254a253e1c20e70286241480bb14c1491c121b21e1f810202e1f50705fb0001cc19717e12c10a090180441039440,
0x10950904b006b1f14df02c0f901012a0f701512818512c4b21090440584ac4ae21821e0fe2241f702e1f315005c25603e21b14c5fb00017e16f13812c12910f09509044146224b5ff03f00e0d30ca18054e62003914b23812d05c04416e255252,
0x119744054c44118b18002103916923812d01d04416e25203e25605c28b05810910601114f10162925818c0ba04d62625c07014c14614921821b21e2241f81021f702e1f55fb00017e13812c10a09021a62803e62721b2241f500017e13812c10a,
0x114f10114c14614921821b21e0920fe2241fb1f81021f762a24e39f19e62b02e1f55fb00013812c10a0960904be61a2bc43f61b61561915c0750db05b01c07c0790760736183d41672031593971580001140cd5421790b204f53e2794a3453051,
0x11c121821e1fb1f81021f762a4a224e39f19e62b02e1f561f62c2245fb00017013812c10a0900bb00904d0b618c34134245510b01208b00545333f25d1761100f533c04042d44e44f54c44118003923812d04425203e25605c28b058109106011,
0x14ac03e4ae62d61f62c4a224e39f19e62b62a1f702e1021f51f814c21821b21e0922245fb00013812c10a09045545318c25d3f404055c55244f2e54413f75ff05300e14d0d30ca18001954e62003915114b23812d05c04416e25525214c146149,
0x10074f34fb00022b1e51b517c16d16515d0ab09062b4ff19e1c339f03f24e24b00020b17516e1290ef10c4fe53704006f00206e06a03a2d423a04924318624105346814e0d012a01901510715012818818501122212c05c4b210904425616f058,
0x100022420f0930612d20fb12c02c0151f012a00015a13610307d2d406a04900224106e03b4b023f1fa03c63112a01512c0441281031f90001f11b519719516f15d12910c0cb0c00bd09100706e00203a06a23a02256f18f0001f11641590cb0bd,
0x10920251b21ae0365550b40b11b317400022b17c16314110d0321b20250361ae18a5550210b40b118e25052304d03d1c325824902834a0e742c1480cd0181681441b31740002251f117c16d16310d0ef0aa09509208f01110910105801928b150,
0x139f19e62b0cf14d5fb0001771271140be0921bf6050324a224e39f19e62b5fb00022317112b1145612fb0440f222200f0340f10fd2c74ca16d16a01d25316f0f31f210d01210e00017c17215913f0c30a90690e702842c1c30d30001f11780ef,
0x10252c71b118a6360090bc4451f71b33f425825003d24924e39f19e62b00022917c1771761631371140a905d63652318a18d1f71be24e39f19e62b00022b22517c1771631140c40950500d400b03f0ca52f00e14f0ef0532ce1871811be4a224e,
0x14764780eb2cc2cf00e42234b0e70b70ce18814f0ef02803d00b6371c324a2590d31f71be24e39f19e62b0cf0ff25216e21910e00017c17817011409246655216d1f74a224e39f19e62b0ff03e21b6391505fb0001b517c1711381140930921b2,
0x117c17715f1371140a906105d0510310ef00e46852342b14b0cd1be24e39f19e62b0002231cb17715f11408f08e0610510313f400918c0b60212c72c60f300017c17716d1370c30a905d0311b20252c71b118a1b300017c1421370a905d23c419,
0x11b519719517c16f15d11410c0c009108e14f4a40530180ed1454aa01d03217021803e4ac2532381be1563971584a224e39f19e62b14a05828b2005fb0002241ef19616f1140a93f400914755401864114601d16918d64024e39f19e62b000223,
0x119e62b1855fb00019716f16816315d1140c00910630070251b21ae0360260b40b10001410e30d90320090b80b303d02624f1b617205d01e27e17904f27a05156a1974216325024ab1881be4a224e39f19e62b0cd14825b06f1745fb00022b1d5,
0x11481450184b264706f15639715825505828b20014a00022419717c16311409505010246902d23e1f903c6462431865020531881851f72551000d014e0191500002241971631140c00950072d406a04900224106e03b4b023f1911f74a224e39f,
0x124310103b4af1f71be4a224e39f19e62b15025510905828b2005fb00022419717c16316115f11403422209104400564356308c1684ca01202110c63b6360b418e25052304d03d1c325824902834a0e71f71be24e39f19e62b10e28c14e019150,
0x164a4aa64b6486471be4a224e39f19e62b06f2555fb0002241ef19717c1631140950531860ef02000e1810eb0001ef1540bf04f2180320394aa1be4a224e39f19e62b5fb00015315111404f0442fe4ac21b2180324aa0eb00e6480ef05314e019,
0x15fb00022419717c1621140c01076494af23e03c64d1f710905828b20000022419717c1631140206461861054ab05301114f10164c24464923f1be4a224e39f19e62b06f15025510905828b2005fb00022419717c1681631144ac044218237032,
0x162b0001f111409108e0322cc4f418b1b13ea0250b81af03d02624f1b617205d01e27e17903404f16c27a63005119706b0182226326440444ac1821b310e25b06f17414a15023d2461f91fc02d1f864e1f72424ab2451be2554a224e39f19e62b,
0x10250b81af0b303d02624f1b617205d01e27e17904f19706b31056f18618302064f4ab24524223f03b1be4a224e39f19e62b1b310e25b17414a15025523d2461f91fc02d1f864e1f75fb00022419717c15f11442156a5021480cd1be24e39f19e,
0x11f225524210503c1f902d10201110710905828b2001f723f1460b70ba00022417c1621140900330321860530202444ab64f6511be4a224e39f19e62b2552455fb00022419717c16211404422231103416916c2cc6304f401865018b1b13ea009,
0x13190150f70001b51070bd07905e3500051100910400344b416b08f01d35316f03e2542241563971584a224e39f19e62b14618d04d1495fb0001c91b519817b16f13f11409023a03a63304906e03453c3ea16b18b01d35316f03e25422412e652,
0x10ba01d35316c10b03401209208f08c00508700f1b410f0f41563971584a224e39f19e62b1465fb00022b1b517e13311409005901b02c1f30f90400100f50f200017b10705d05a1824ac02004412612c00019716f1290bd07a18304902023b128,
0x103402109208f00508a01210c18a5346591100406584fa24e39f19e62b1fc1460001b517b15d13311410c09005d05916c03435309208f00535018d04d0ba0b414900013309006b03201b05d24f1b803d0261ad0b80b20250091b20b60364224b4,
0x11cc1931711290ef08f06205104f05d1b824f02603d1ad0b80b20250091b20b600022b16d1440db03101512d6560444ab25403e0f816f01001d0fc16b22265a1461be4a224e39f19e62b5fb0001f11b517b16f15d11410c09005d05901d16c168,
0x15fb0001cb19312a0f008c07a2fa1b20b70254221b10b51b32d604007100206902219404918400022d1d71cb1b119317d1050c90c50be0a900901512d65604425403e21903200019317112b1290bd07d0442544ac03e2190320ec21e00e536000,
0x105c14514b0002271710a908e2e01b20b14c260910f0f465f1950222471f006d60703c03a1fd1fa23c19402d04910610318401102047824010523d4e04e260a15118e05c04d14a1471440cc1bc1f521757221a1c110a05821d1fe02e1be126129,
0x104e13b1c65290291a61250e304a00d31f0760dc20115b3971562a219813226639a23122e22b00014c1461100d10ce0a604924f03d05d53e1b70b200022d1cd17516b0e20114bc10514f03b4412420002251b616f15f12b0bb06503e17025501d,
0x10130034db0e20810722ec00d4e936e0dd0775d55d459201c66422b22e16519826639a23100014c1461100d10ce04902f17a20901f04809709d00609501b2a815d09905b32332150a41e11e01429025e12005e57b2880551ab0241a74083e72a4,
0x13c30bf03766601b15e59905b1c711307c0290130034db0e50e20810722ec00d4e936e0dd0775d55d459201c1652010c023326639a23100014c1451100f10a50490572760c804e00a22f0be0002071d31480371cf3d104e4285991c711307c029,
0x10701f366965c1fc1b410f0002241f117e16d12910d10c0c40c10bd09403106e34e03a12a0156564a666910f00017e16f1571431331290c10bd07d03618a10b02101208f08c0001430c106901e0d001958a14f0ef0001f217a0eb0910963814d2,
0x10002211ab11711009d19831c02304e16327601c0570dd0e600d2b40c70be13226639a2312843a02340001d314c0d10a304b03a55d2f84b056f24106b1f104900202c23a06c1ef66a09000508e18d2551005020d01504f924312802018605314e,
0x11600790760735a532166d50a29041e05e11e4080142a426125e1202a25a01ce1c511c04e01622f22c1300370bf00a66c16515b3971560c01320001d314c1451100d104b02f17a20901f04809709d00609501b2a815d09905b32320115b397156,
0x16700e50e25d400d66f1371310161320c011b1240002392371ab14c0e70d10a509d07607304d0151380293661d01c70002391d41b91ab1490f30730273fe11328a0274f00de11b1211240002392371a30e70d109d07604a0150271130de3fe667,
0x107502e00315607c39705b15b2724c150a15c0845fb0002391ab1170a509e02e16766d3ab5a50730850040810131133784db2ec36e5fb0002392071ab11709d0490380271cf3d104e22b22e0002391d31ab1460760271cf3d104e22b22e037666,
0x10dc11e36e5fb0002391ab07604c0270376666726700bf00a0c103837d1240e20e53dd6711200412632f205f1211605a51640dd01c1650df07332166d02e6752ec36e6740dc11e5fb0002391ab07604c03702716201c62b1670001140a501c167,
0x11b110d0cb0bd09106305314e24301903b1011074af24156f0491881850001b110d0cb0c00bd09106307632101c66d1650001ab1171100a709d0174da0de6760273961130da0132f228e08105f0041600735a532166d02e6754db2ec6740e50df,
0x11880ef0001f21550bd04f03e16e25645e05c14614c0002231731370c109005d05503f25966834a0e700e14f0ef67a0eb03918002067928c10905828b1501f71be2000002241b11751551140cb0bd1014af01924414e05356f1860206790001f1,
0x101942c67d34a1480cd01815214c05c67b1f71be1472580002251ca1b11551140cb0bd10067a01942c67d34a42b14b1480cd01867c67b1270f708701556125423922412e1f71be14718c2580001ca1b11981140cb07905f0570391800eb02000e,
0x125705803e28c2566802004a224e39f19e62b02e5fb0001ca1b119716f10f0cb0bd67a15014f05c4b214c0180cd58a03f1091c33220281bf0321822180ec67f1f71be4a224e39f19e62b02e1472585fb0002251ca1b119716f10f0cb0bd10067a,
0x154b01846616d0342532ce0324972d204421916e2552521be2004a224e39f19e62b0f410f1472581271815fb0001ca19717e1701431331140be05f2e901521812d0320442192526814a224e39f19e62b02e5fb0001ca1b119710f0cb0bd0794ae,
0x110f03162014f1be2000001f21cd19711409008d04f0442374ac03968414f4ab1be4a224e39f19e62b02e1815fb0001ca19716f10f0be1bf0323492184a224e39f19e62b02e1472585fb0001ca15615310f09563a63762001910101160c4cf62e,
0x119710f0be09610101101910614d4410536864cf54b01846616a02108e18000564a2530902ce2e004468321916e25525268504918718418112768267e06b0fb00202c12923a06c1ef1be20002e0700f41f314766918c10f5fb0001ca17e158143,
0x112609016b0154a625412e68904923b12a03a2c820002e07018c1521015fb0001f11ca1b117e15710f0cb09601d1260206826881850001f11ca1b61b119710f0cb0960114cf10615144105c18625505368518720002e1521015fb0001f11ca1b6,
0x116a02108e00509016b22266a25505c28c05810860d12b1f803a4a324123b19318404919719419168a1f72004a224e39f19e62b02e66918c10f1525fb0001f11ca1b117e15714310f09625505c03e28c16f05801d10816a01102110608e441005,
0x10002241f117e1571531431140c10bb08b12866a0204ab4a61be4a224e39f19e62b66910f5fb0001f117e16f1571431331140c10bb46f23708a64a00550208e0cd02101816d16a1460001f117e1571531140c10ae09108b01d21b65e03e16f01d,
0x117e15714310f0960222e544168f1f860c1062001831920001f11b217e1431140644a354c1971941f724e39f19e62b1f860c20000017e1431140cc0641820204ac4ab04425403e16f01d16b22268d68c2551501be4a224e39f19e62b66910f5fb,
0x110f1515020d018605314e0002231f117e1571431140c109409108b08e02100534b09016b0001cb1340c108f01d16a01d02116f08e03e00525409016b60b68d68e25505c28c05810801169018368b10115220002e14766918c10f5fb0001f11ca,
0x116d07e02e5fb00011310f16f01d03e16a25402104466b16b22223818168d68e25569318605314e02d0191020ff1f74a224e39f19e62b5fb0001f117e1571431140c109508b06203168c23801d04416e25268d4a614569201814c41f05c1be669,
0x116b68d66910f0002231f117e16f1571431140c10bb01d16a16f02103e08e25400504409016b22223868d68e25566910f0002241f117e1571431140c10bb08b4a25fb00016d12a1143f75fb00020f1f019717007e3f85fb00022320f1f0197171,
0x16916870ba1563971580001f11ca17e1431140bb2c819203a02212a4a04622e53f344124405363714d0193ec33314501d18e16a0701f71be24e39f19e62b0002231f119317e1751571551140c60bb0a909521b03e63916f01d16a02108e005090,
0x10cf3f301963424418714e0ee05318618318012669c6946911f71be20069824e39f19e62b14718c2586870ba1563971580001f11ca17e14311446f16d08a01d00516908e02169b21803221916e25269a69969824e39f19e62b14725866918c10f,
0x139715814f69d0001ca17e1431140bc3f34a32411931970492c823c0701f724e39f19e62b18318600017e15c1431140bc0952e54a323c2c903a64212a0f716901522401d2e904416e2522384ae03905834728c05c14614c0180cd00b0d403f637,
0x117e14311403469216d14646614854e2e022325316e2550446850f41be0ba66918c10f1272370ca00e0ea03968414f15639715818102069f1880ef69d0001ca19717e14311403968418168219412e04901523b12a03a69e1831801266870ba156,
0x108e16b0054a666910f00019817e1571430c10ab01925554e03e14516f01d16a02108e2e000516b4204a62246a021b0ca03200e2160ea23703968418112702069f18814f0ef69d66968718c0ba0f410f1be15639715869824e39f19e62b0001ca,
0x108d52f1871811be69824e39f19e62b0001761271140be0954a666916b16810f00019817e1571430aa01814814604d01d4971686a216f03e25514a10f24e39f19e62b6a125412942012c01512e2240f400022419817e17514311407b16a02101d,
0x11881850701f724e39f19e62b23912c01512e0001ed19817e1431140c009507b0d04210190ed14d0001ee1760ef0953f34622440531f724e39f19e62b1851880001ed19317e1771551140c00a909508d07b54b0190ed14d0002231ee1cd0ef095,
0x163a02056b0196a73ec6a633325914804d4976a36aa6a412912612c01523912e0f410f1be24e39f19e62b6a100019817e14311409507b2166a503902056b6a96a81be23912c12601512e00019817e17614311409507b1974a34402e53f3244053,
0x109508f07b5235901483471c300e0e80281bf03221869824e39f19e62b1be0ec00017e15613311409508e05f4984976a54800200f410f1be6a125516e2194ac69824e39f19e62b1800ea0392380446ab00019317e1551431140bf09507b216039,
0x14a019323d0493e01941f724e39f19e62b0001ed1b117e1771140cc0bd0a909508d06302118d5230b408d51056209103416d16a01d16f63914a1440186ad3390f42393471c300e0e80281bf03221869824e39f19e62b1be0ec00017e156133114,
0x11be15639715869824e39f19e62b25c22225200019417e15611409552318d0b40214ca08d5620fb5746af03416d16a01d16f63914a1440180f410f1c30281bf03269824e39f19e62b1be0ed0002251b117e15913312b1140bd09508f08d063050,
0x11fb45327919358b23d0510493e019719419100022b1ed1e31b10cc0bd09506327e05d04f1fb45327919358b23d0510493e025019719419103d5742490fb34a6ad1486b018302012a1276ae0ed00e4b20e83220281bf4bc0323471822392180ec,
0x10fb6b325003d24952334a14b1481f720024e39f19e62b0701f325c0f712a0ed1c30280e71be00017e11409508e07c0505746b22403e025c12723c03a1ef02c1f312a00022b1ed17e10709507c0630fc59001000017e08e05f05d03227e05d04f,
0x11070cc09507c05044324e14439f1c301819e0286b562b1be6951f81fb4c560c28d14c05c1500191031001751b425c1270e70ed0002251b517e0cc09507c06405004f27945305127e19705d0221fb3f354c60c1066b406900223c06e03a1ef02c,
0x16b706900223c06e03a1ef02c0701f312712a0ed00022517e10709507c0505233424b424e6af39f1c31c019e0286b562b1be6951791f504f48658b24023d10427d3e04bd6b46b627905119719125c1270e70ed23c03a1ef02c1f312a00022517e,
0x10a908f07c07906306157317124958e03f0bc25a0001d91ce1cb1771651431090db03105c57258f1fe69563900022317112b0950634ca2c65612240f410f0f001000019817e13f0a907905f05d28d60c05c1f81502e50191061003e02400222c8,
0x122519317f17716515e1551090ef0bf0a908f07c07906306124446867d64b0cd34a01825814704d6bb18d1b20210252c61891b00b40f06b90100fb6b41b41011fc02d10401124324858b0f712722400022519817e17716515e1551541090ef0bf,
0x10ef69757612e56b0156bd24310a01125216e1c01c302800022517f17016515e1551090ef0eb0bf08f0790630613f40091475540180cd46824467d64b52318d64030263663f1740406bc22404447812d1270f71011fc02d10401123d24858b000,
0x117716516013310d1090ef0ab0a909507b05f05018d6405233021740002251d917c1771651371090ef0a909505d0500311b658e05d0b925152318d1b20210251891b00b45101b416a09103416d00022b22519717e1771330ef0ae09507b050053,
0x10b40001cb1b117d17c16114113710907b06305f05d03258803c34219424627c04950f23e2410b106f0001d71cb1b117d17c1601371090dd0b307b05f05d03250f1af2466456360b16c063f3001b30406bf0fd03416d01d1fc02d00022519717f,
0x10406c30fd0340001ed1cb1b119717d1611411371331090bd09507b06305f03201b5883421f948602d1911fa45358b23d0001e51cb17d15e1371090c90b306305d0320071fc55502d1fa58b23d03b6c23011ae1731b80256451741b30b11b2036,
0x10710001801761631381140ca0c508f07b06306a00245306c34250325d17607104063625003d24e39f19e62b1f76951f51f81fb00019717d16914113310a07b03201b34258827c45303c41a18f02223e19403b3e06c406a00206c50325d176071,
0x13152c823c0f903a01012a1270f76c706c00206a1be0710fe16d0001c91801761631381140cb0ca0c508f06348052f2ce56b1851012192522e54af03e60221b63914a01814516f56333f33c1f71be69824e39f19e62b0f51f42241c206c00206a,
0x162e63960c25601105c4cf20014c0002231381140930900656c814918e56a04d0ba24e39f19e62b45325d19103c2476c91760001cb1801631381140630324863421f724e39f19e62b0001d71631140b30320ed0534211880cd0202443161832e5,
0x16b36410184b41446950002231b517e17715f12910f0aa08f06105f05d05102018312804901523b12a0001b515a0bd07904918323b02003a1281f10156550f70001b51570bd07905e65565b1f40f54f90001f118017b16f15d11410c0bd090079,
0x109103416d16a01d6cf3f463701916f15214c6964ae24e63405839f10210919e02d4af62b2001f76816950ee14e0531860201280f42f856f06b4df1ef24104923a03a12b6ce0fc0100f80156564ab0001f11b519717e16f12910f0ef07b06505d,
0x141d2a439d3fd0a36d212411b2a20002391ab0f10e70d107606d04d0170271130de01300d4db6770002391ab0e707606d04d02701718903602142216934b01d14417001803e14b2560002261cb16f14308f03104d0bc18d0090210b408d510562,
0x143f6d420620902f12011d3e70142252bc36939911941d1ac22a39d3fd3ca0a32a20760790002391ab1170f10d107502802101043357c4c64be0001db1af1811150f10d107703b0214330373ff27722f26c04e2bb22d3e70132bc04a1cb1ce119,
0x140805e4ef25f0482902752a219800023a1ab1450d10ce0810162c413166703742835e6664d01c73a56730290e50e200d0de0271130134db6d56d309415d0dd67807607932108100408501b15e66d0002391ab1171100f10d109d01757c59f5b0,
0x116b0fb03402c6331f01f212e2240001cb19817c15a08f0310090b80b303d02624f1b617205d01e27e17900022b1da16d0af03104918324102065112812e0002241b517c1140bd07e6121ce1202a43e75642a122521f36939939841d1ac22a221,
0x111409507b03100206e06a03a2d423a0001b216316115900710063401142b10146810202d23e1f91f72000001f116611408f04f03f04f27a6d90511fc19702d6312461f81f724e39f19e62b25b06f1740001f117c1641591140bd0314222ff34b,
0x108f08e0311fc02d65c1026a301142b1016df1f724e39f19e62b1b410624100019817e17516116011408f07b03f0310261b81ad4c202532b27d1b71b26de6ab1f71b40001b319817e16111409507b03165c6ab1b424e39f19e62b00022b19817e,
0x12005020cd0001f119817e16811409108f08e0311b80264c21ad32b27d1b702565c1b203610b2cf47242234b16b2224b623a4f967a1276e02430532442411061f724e39f19e62b2241484215020cd1be1b419123f0001f119817e168160114091,
0x102d1fc00022c1f11e210d06604f03f56f12706b01500212923a06c4a669266918903642218e04d6a165c32524603c6e26dc1f724e39f19e62b12e1485020cd07010f1b40001f119817e11409108f08e03163414e42b05346824310503b6e123f,
0x169824e39f19e62b5020001f11801411140c509106606103f0310111006e43126341b810202602d1ad27d1fc1b702565c1b26a104d05c14914c6e31b41f720024e39f19e62b14814b5020cd0001f119817e11409108e03124146832b101107102,
0x11f71be69824e39f19e62b0cd2cf10e4221480001f119717c1731631140c50be0bb09508e06104f03105c15263401900022520f09309106116e4ab47b12e23701564a12912764b03a47d4f918523c04924347e05324114e4680191011071f71be,
0x15020cd06f0002281f117c1631140c509108e06103146b12a06a6466dd2d402067a6e81f71071010111005020cd18624305314e6e714b20042214806f1910001f119717c1731681631140c509108e06103147123c2cc41916e2fe4ab4f8181127,
0x106103146b4ab1271be69824e39f19e62b0001f119717c1411140c50be00901512912703a6db6da12e0001f11cb19817c16415b11408f03112901503a12723c67a0496dd6da12e6e919103c1f71481072576dc14c2414681010111006e714b200,
0x12252231f117c1631140aa09509241912a4b06314f90206ec6eb06e00206a02219705127a04f6d932524618f6ea17406f25b0406e64221f769824e39f19e62b1480111006dc50214c0cd18624305314e6e714b2000002281f117d1140c509108e,
0x114516f0f10f701d2c618e16a1be2000f31f206f12e22423925216e03221969824e39f19e62b0002231f119817c1701631140c64404410001f119316315f1550cb0bb07b00921b03e63900022317116f11414c63505c1f71be24e39f19e62b000,
0x16f223f19114d03c05323e2442411f706f25216e0002231f117c1701631601140c50630310111014cf6a60bc41f1480094220b51be2000ed0002231ee1421140c50630310114cf10154b6a60e70536022441066f006b00206d2fb0f212600f015,
0x11011522434414680531f72000ca0ee32d18064a0e70eb2180321bf69824e39f19e62b25a03f1c20280e81be0002231f117b17716315f1371140a906105d05225003d6360b71f724e39f19e62b00017c16314111403241923c12704967a6dd2d8,
0x11cb1b319317b16115b1411371140c50bf0a909507b06103101b47f03a0401296df01512e1f724e39f19e62b0001b319817b16115b1411140bf09507b06103149f02212a4a046225c0404492471691fb03c01d60c14b23f14601105c03b2e542b,
0x104410b0216f62cf08e4226f81f71be69824e39f19e62b56b0001cb1b319317b16115b1371140c50bf0a909507b0610314226f70001cb1b319317b16115b1371140c50bf0a909507b06103101b03a47f34804046c0446f61f724e39f19e62b000,
0x125503e21b0324802160ea03968414516f04d01d18e16a6f91be15639715869824e39f19e62b56b0001cb1b319317b16115b1371140bf0a909507b06103149a49c0404842554ac2180324801bf0e70282491c303d3f40b80090b604d25303618c,
0x101d25316f6fc0bc0091480bb56b0001cc1931140bf0a909507b0312544b203e05801825528b14a6fb2001563971581480001cc1711531140bf09563a01902041f1802ce0392192186ef6391be2590002231cc1711531140bf09500e0ca49654e,
0x10001b319317b16115b1140bf0a909507b06103149a49c04048518c02118e54e0ca00e49652f4802ce2196ef1f71be69824e39f19e62b00022319317b1711531140c30bf0a909508d0616a53f94800202160ea12614a03901501823912e146044,
0x123912e04416816b6ff0001b319519317b16115b1140bf09507b0610311c35230284aa1bf03221b03e6fc1be69824e39f19e62b00022517116f1531140bf0950314a405801825528b14a6fe14516916f04401d22416d6fa6fd20015639715856b,
0x144d0094866c94532e51f724e39f19e62b1851820bb1482590001e51cc19317d16315f1371140c00b30a907b3477004ac25370116e6ff56b69824e39f19e62b0001b319317b16115b1140bf09507b06103108f53702112604010c18a0156df6f6,
0x110170670514b0cd4220182580ba1471be2001851880001cb1ca18015f1140c50c008f46834a0002251f11cb17515f0ef09506103f53402d1051021f724e39f19e62b0001b518014111406203102118c16904d01d1491460001cb0c50a90900bc,
0x128b14a50202842b24f6371c30d303d3f40b80094221f71be20069824e39f19e62b18e0bc14904d1851821881010001cb1c915f1140c009603106a00202206e1976eb05165106f25b18f0002241f11e31cb17c16415f11408f03110063401142b,
0x119204402212d12a0f74a04620701f724e39f19e62b18518200019317e17716315f13f1140c90c00a908d56f06b60b34d6ce1892fe12c0364ab04465c6e51b404070827a17804f1b827e05d3252467054af01121b1090324ac0580186dc1bf255,
0x10183160d00cd00b24a0d203d56a0b70b47090d11011521f720024e39f19e62b18e14904d1850001cb1c915f1140c009663c48e5521f769824e39f19e62b18518225200022917c1771761701631140c90c00a909308d0616b91290fb03a5742c8,
0x101963414e0531881822002eb06f18a10c0001ed1b517c16314213f1140c90c00950612566ef6ee16e0002231f117c1631140aa0950924536c925d1760001801631140c90324536c925d17604070b70a1f81fb25254c60c6ef0112564cf05c14a,
0x139f19e62b12e0002241b11981751631611551140c908f04f6dc03c24523f00016316211408f04f03f2d467b23f19103c6dc67d0cd01814a0002241751631551140c90bd08f04f25464e03e6ef00017c17116f16311448e63f25263d6ef63870e,
0x108f04f03f0710020406da06d0696df03a02256a23c19412948204901518718412724e39f19e62b12e0002231b11981751611140c90be09508f04f14f6df6e50400710026da06d06903a02223c19412956a04901514818412701871115014a24e,
0x111408f04f03f03a47d47b1f724e39f19e62b23c0001b61931801411140c50a907b03167a10019101903c42c6dc67d1f70001b11631551140bd09508f04f03f67a10019101903c42c6dc67d71442b7131f74211be7120001b11981631551140c9,
0x11140c908f04f03f4aa0eb03200e2180ec1be69824e39f19e62b00015611404f65c6ac1b40407171fc02d10270241942234b16e4ac04456a18523c2374820490391871841811277161f769824e39f19e62b4211be71242b0002231b1197163155,
0x124e39f19e62b1c30280e71be12e2240002251c91981801631140c909508f05004d18e1480210181681440001c90c30aa08f71571a7190001b11631140c908f04f03f2370390441814ac71125571869824e39f19e62b4211be7190001b1197163,
0x104f1792796c90514531976411484406a725c07004071d1500ff2e501924414e05318818556b0392390ea0ed0e81c30280e71be0002251c919819317b1631140a909508f07b05012c44c0150f744971c0bc18d14848600952345370d25d1f73f4,
0x10b81ad0093fa0bc1f724e39f19e62b4aa1be18064a2551750001ce1c919317e17117015311409507b04f03114a0186ef14516f01d16d0342522220001941351140a908f01866114a57263921c2182ce0392532381be0ea0001961140a908f050,
0x107b06105d0510314806a752f6a803f24a03d0b772125a72269824e39f19e62b4aa1be7192550001c919317e1711701531140a909508d07b04f6a76fc2596a604d1be0002231cd1c919317e1711551531140a909508d07b49a5692490d303d3f4,
0x116d04055348e7241f724e39f19e62b12844f2186392e51850002231cd19317d17717116315f1140c00a908d07b06105103125d45304048664244d0fe0101f724e39f19e62b0f60151282e51850002231cd19317d17716315f1551140c00a908d,
0x11f700022417d16415f1140c00a903104f27a6d970817404053442216a14601d14514824e39f19e62b18518823d2461fc02d1f81f700022417d16415f1140c00a908e0313f425800903f0bc25a0001ce17716d0313f418c55c45548645325d224,
0x114c4cf05c72828c0581080ff01123f10703b1be69824e39f19e62b18518818f23d24660c2001fc02d1f81f700017d16415f1140c00a90316cc04012c4ab65104425403e16f01d1460187274ac25514a1be69824e39f19e62b18218823d02d1f8,
0x10ac0900316cc04002d6db1f81f70001f117d16f16415d1591140bd0900790312566e760053641f1be2000002231cc16011409108f07b04f4b02526eb47006e23a00260706a02219705127a04f6d917406f25b0405346f234b41f5023f30d0152,
0x105828b2000002241ee1140c00ac09003147e0492414691011070d001163410210c02d5376cc04071072b1f710905828b2001860ed2436ce12c1854ab1be18809203422204425403e16f4ac25518269824e39f19e62b16c0002241ee17d1140c0,
0x11fc01165c1016a14b904d4b41b41f71be15639715869824e39f19e62b10914900020e1b517e1140aa0900314b006e06b4df72c0f90100fe0f70346ce01522212c4ab04425403e16c16f1f71be1851881281504ac25518269824e39f19e62b109,
0x103303102108f53710c18a47e04072f0492414691011070d00116341021f81f71851284ac25518269824e39f19e62b10905828b20000022417d13311410a0c10c00bb04f0310346332246dd64e06f1f20002241b217c16316113311407d02d102,
0x146d4fb05125d17604019672f2d41f718812816b4ac16e18269824e39f19e62b1f91fc15004924103b18500022417d16316115d11410c0c00bb0aa6695370b610c00947e1f716816b4ac16e69824e39f19e62b0001b31b21801611551140bb0aa,
0x117c16111410c0c00aa0630b573147e7331f724e39f19e62b1820491850001b31801611140c00bb0aa09153708b08f6593160186500ba18814416b4ac16e18269824e39f19e62b1100001801140c00bb0aa09103253710c08f4f53166500ba731,
0x124e39f19e62b18812816816b1f225b06f1741860ed0002241ee17d17c1140c00aa0310342246334b003a06e00206a02219705127a23a04f04924618f24173203b1f769824e39f19e62b18512816e16b1f225b06f18614d2430002241ee1d917d,
0x16eb6d964432502d2461f818f1f71851884ac18269824e39f19e62b25b06f17414800017c16f16516415d1140c009108f08e03106e00203a06a1290220151971270516db27a63304f03424618f22403c65223f7356d91fc1f960c02d7301f7200,
0x10aa70e1526e705c25663471010523d20016e0001f117c15e1140aa0930496dd2416da03b64671203c7376dc1001480cd01901815214c05c2566ef7362430ed14d18518814416e06f0001ee17d17c1140c00aa03102219706a05100227a06e04f,
0x106f00017c1140c00aa0312246560346ce6336db73a18769824e39f19e62b18518812816e16b1f20001f017c1140c00aa03170e1526e74ae28b10205860c1092564af7101f720069824e39f19e62b16e10703b73914e2440001f11f017c163114,
0x118a0532566f473a71018518812816e16b0ba0b803d0b773c24e39f19e62b00017c1631140c00aa71b56f1931840d304972614923a04d68d6a110d06b0120024b410f0707380ed18605373b15639715869824e39f19e62b18518816816e16b10e,
0x120018518800017c1140c00aa63303403a22423a4b305804906e06b4ae53c3ea14c4f40181f71be15639715869818512814416e16b1f20b803d0b773c24e39f19e62b23d60c1f873d20000017c1140c00aa08d04924172f03b65305c14c71c243,
0x11be15639715869824e39f19e62b18518814416e73f23d02d1f81f70001641140c00aa0323e018742b05315014d6500cd01818518823d60c1f82000001641140c008f08b0323e018742b05314915014d04d6501480cd73e60c23d1f873d0ba73c,
0x11821280001cb19518016d15d13310c0c003153712608f0150210f710c18a65a5340f504072e0584ae14c20018512816816b4ac16e18269824e39f19e62b73f23d02d1f81f77410001641140c00aa0900406cc4b46564ab04d6541497400ba0b4,
0x134d66a6ce12c4ab0446e56370097260bc04d6a133165c1b41750407431480187427411fc02d23d1f81f71be18518812814416816b4ac16e18269824e39f19e62b73f0001641140c00aa0f70154fa12600553708a08f01242210c5341100f5185,
0x11094af10703b24101504912923a1f720069824e39f19e62b18518812814416e74400017e15d1581140c00aa06104924123a03b66a23f65c03c1fc1f969824e39f19e62b18512816816e16b7441b400017e15d11410c0c00bd0aa03163206b06c,
0x11140c00aa0610310cd70601815214c2564ae6ef0586341091004af10703b23e3252793121b824902603d1ad27d2501b702565c1b21f71be20069824e39f19e62b1b40001f11cb17e16f16315d14411408b0610310cd4686b501815214c4ae058,
0x125d00018016515d1140c00aa6e54ab01874572e02d0581021080ff7481f71be20069824e39f19e62b18518814416e00017e15d1140c00aa0314ab66a6a47477461be18812814416816e16b7444b415639715818569824e39f19e62b00017e15d,
0x115d1140c00aa0ee6411484e16370186e714c2564ae6ef0586341091004af10710203b70d02d23e1901f974a1f71be20069824e39f19e62b18814416e74400018015d1140c00aa73414d18305304924419303b02241a23f1914fb03c185188744,
0x14401fb57554c60c0f02446b53e018100f0530d15760f214d00b57842c5906500cd5631693164ca02118e25a25004d03d0d21c20ba0b70b456a7494b425c10f0f407004074b1f720015639715869824e39f19e62b18518218816816b73f744000,
0x10cf0001c917e17b15e1140c009208e17904f6c92794530511975740fb59025c04070d64114801814c63705c6e72566ef63423b19324414e0ee04905324024310574c74473f16b16e1441be2001851880001140c00aa27904f45305127e19705d,
0x114601d16f0fb6ef5742524a070a74e0ba0b41f724e39f19e62b74d23d24419323b04924018563414e0532431052000f410f6371881be00017e17b15e1140c009203271e04412c71f0150ce6b570c00b42c14b1480cd12874d23d244053243188,
0x105324318810520007025c00017f17e17b17715e1140c008d03116c01d72016d2ea2c90b618d00904d3f414701812874d23d18724405324318823b04924018572624e39f19e62b0001e61e117f17b17715e1140c008f08d05d0315624ca72016a,
0x11be00017e17b15e1140c00920ce64100b1480cd00022317715f11408e06105103d0310442242520346ef16c25601d05c14614c7500fc01012d0f701512905103a0fb1952c85740224a01f724e39f19e62b12874d23d19323b04924018563414e,
0x174d23d0ee24423b04924018563414e0532431881052000f400017e15e1140c009216f01d63d16d18574d00017c1381140c00930921f45747514a075274f1f724e39f19e62b74d23d0ee24419323b04924018563414e0532431052000cf637188,
0x11591370c90a906105d18d70c2c76a11b202548e5521b31f769824e39f19e62b18274d2441930492401851b401914b2526ef2566e775563414e05324318810520000017e17c15e1140c06f463f6427540f70152fb0f200f1f20f37536371be128,
0x160c2524af6ef10114b2560196e775525c1f724e39f19e62b18212874d23d24419323b04924018563414e05324318810520000017e15e1140c070418b0186a114770c74d0001cb17e15f1140c009608d02249f61c18d25c00020f1cc17e17b15f,
0x10c90a908d05d4c827c45341a18f0221911f960d02d75a2591480bb1f720024e39f19e62b25d0001cc18015f1371140c90a906105d4534c81f81fb25d0bb1482590001cc18016d13710a0c90a905d49f55c0f702246261c25918d0bb7587561fb,
0x11140c90c006105d46870c5024476370d375c1be24e39f19e62b18875b74d48645325d75d2001f700018015f1371140c90c008d06105d19160d0221f818f00020f16415f0c906144948672645370d1f724e39f19e62b25d000180177163137114,
0x162b18812874d17670d48645325d75d7601852001f700018017d15f1371140c006110703b01123d54c2e50001b515f10d0ca06163750272646804d70c0cd70775e70444848645370d75d75b1f71be20024e39f19e62b18874d25d00018015f137,
0x134114516f18c18908b56333e4550053404861ef08745302c00f70d25d1f40f51f71be24e39f19e62b09216d2240f70fd0f10fa0001801631381140c905e5024696370d372604d70c70770434070309012612c0340150fd0f775f1be24e39f19e,
0x108d06105d05149f12a0224624a025c04044616955301d6cb1491461f724e39f19e62b0002292231b519317f17717116315f1551140c90a909309008d06548942b7052380e714a7170440282490187201c30d303d04d7043f40b50b80bb0090b6,
0x10c90a90960616f463f64204076422404412d12a0f775d2000002231c919317f17715f1140c90a908d07c06105104d7577266420b46b91290fb03a5742c81920224a00701f724e39f19e62b75d2002240002231c919817e17715f1591140c90a9,
0x11ef1931140eb07b05303d24f0b844600972655400017c17716d1370a908d05d0316f463f64248e5520404627650ca14742b01876325234714b2564ae05c1fb05875d63460c1091061000111011521f720069824e39f19e62b0001b517f177114,
0x11541140bd0aa04f0eb64a00e0e70cb02800b1c30d30cc76901816d14601d1be22223716f71025200019417c1631140a908d6f476763f0fd03424e39f19e62b00017c1771631371331140a908d25304463923921857769824e39f19e62b000223,
0x124e39f19e62b23d1f91fc02d1f81f70ce15000022417c1641331140bf09005073a05314f0190d000b0c976b18602012703901523912e64e15005c0ce14c01874d14476a25671012c23725200019417c16311408d73a67d64b74d00017c163155,
0x119703456f2244f918365167d02024418164b64a71976d05c28c0584ae14c01874d14420069824e39f19e62b22223725223d1f91fc02d1f876c1f700019417c1140aa08d63016c19703456f2241836514f902024418705314f0190d000b0ed0c9,
0x119e62b23d60c1f82000001f11ed17c1771641140bd08d07975d4cf5ff3ec14a01865908b01210d3ea0b806a03d0020b706b6db6316ce4f90cb67d00e1810eb64a71920024e39f19e62b12c22223710e06f23d76c00019417c11408d04f63016c,
0x117418f23d24660c1f876c20076e0ed1c30280e776f1be00019417c1140bd08d58f05c4ae76d14c69824e39f19e62b22225260c1f820014f1880001f219417c16411409005001814a6534cf3f40110ba03b1016db24414e3e06ce0534f924e39f,
0x112e0f80530390151871811277721c30280ed0e776f76e1f902d24623d1f876c25b1f71be24e39f19e62b12c22223700019417c11408d64563f76716d01d16c0fd72077117301e17804f27b0511960221943e014f77024e39f19e62b12c1b325b,
0x115b15611409501b00902219406a04900223a06c33b7201441f40710180404b26b132214f21812812e0f805303901518718418112715639715812c2372527730e70ed0001941140c70be08d05025d0516c127a16c04f72003b52077114f245347,
0x11be0001b119416015b1141090cb09508f08d05000952318d0b40214ca08d5620fb57410f0f404007100206c03a24e39f19e62b1c30280e71be0002251b117b15b1591361140cb0c509505000912a50303a06c0020710406b123922200019417b,
0x177706a02218323c1940203e003b18814f24569824e39f19e62b25223d60c1f82000c90ed77418f0001f219416411408d0506c11f412e0f802c0f95750151f012a77616d16a01d25616c6ef72014a14401812c2222527731f902d1f71c30280e7,
0x106c1ef7790406cc01814a4cf01110114e3e06ce0534f97787740ed12c22225277318f23d02d1f760c1f820000019416411408d05065765a1f16cd03a23d02d1f81f76ce0001b517b1641571331140bd09007915001905c0d058f00b4ae0ce14c,
0x10001b519411408f08d04f75d7604cf3ec5ff14a01877b4f90cb67d00e1810eb64a71977a23d1f720012c22223725277300019416411408d06b6314df06c1ef0407796cc02d1f81f76ce4f923d0001f117b16f1641331140bd09007906b6314df,
0x11f72006ce1500002241b517b1631331140bd0930900790635624ca0fb0b457472619204d0227574a010f0f404075c16d16a01d2e516c0fd0d34cf3ec5ff72000b14a1471440cc0181f720024e39f19e62b77377c6ce18112c0cb00e0eb64a237,
0x115869824e39f19e62b12c22223725277377c0001f11b519411408d04f4b31f119165703c65a1f91f71be15639715869824e39f19e62b00020e1b519717b16f16315d13311410c09005d65765a1f16cd03a23a0492414af02d101105102019634,
0x117b16f1631331140bd0930900794df06e04003a35206c1726470261011b801105d1021fb02d77f0f925001003d0fe2540ba0b70b103403e72d16916c16f0f701d01524374d12805364b14e77e05c28c10953d14614c77d6ce18164a1f7156397,
0x12c81920224a007004075c15216d16a05c01d25616c0fd6ef72014a1440187812e56ce24418714e1c30530280ed0e77801f71be24e39f19e62b12c22225277377c0001f11b519411408d05c77e28c1090584ae14c20069824e39f19e62b0001b5,
0x116d1400c518d0215231890b45100401f402c0f912e5750151f012a7761be24e39f19e62b12c22219423c0910002251b61b119417b1771371361140c509505000975c04006a07077377c0fd16d01d16c72014401800019417711408f08d00a776,
0x178363701914e0532402431be24e39f19e62b12c77319423c78214716a16d01d16c72014415205c2566ef25214a0180001f119415e11408f08d12a5740150fb0f85624ca10f0f40001b117e13f1360cb0c507918d04d0217261890b40001c9177,
0x110524000016f15e1140cb0bf0bd09509028c05c0586344ae14e14c0537872431054f978878220069824e39f19e62b2372520001f119411408d2ce64a4f81811be69824e39f19e62b0001f11511140be33c57512a03a06c0021f4071040786785,
0x178a25214f1887891942400001b619415e1140bd08d7847831c30280e71be77314f7892566ef14a25216a16d01d16c7201440180001b61b119411408f08d05000b0d20d067b63423905c4b228c0584ae0ce14c20015639715869824e39f19e62b,
0x10001f21140bd04f78b4b21923227740e721812e64a03901518112715639715812c23725214f1887890001b61941140be08d3224b278b0e721812e64a03901518112778c24015639715812c23725214f1887890001b619415e11408d67d71978b,
0x162b12c22225277377c1887897900001941140bd08d0d000b7810ce0001b517b16f1631331140bd09007903d15001905c0d058f00b4ae0ce14c78b0c978f18302078e10603b78d69824e39f19e62b25224514f1887890001b619411408d67d719,
0x10ef21921c0397882ce0ea0e71be2001563971587931271811870001140be08d05019277404964a18418179279023700019411408d7864a004075c78516d16a01d16c0fd7201471440187911c31930280490c90e718378f0201f71be24e39f19e,
0x139f19e62b4aa1be4220001cb1b519317c16515d1571531371140c70c50a909504f03f0312462e247325b1b304047e6df2451f71be24e39f19e62b1921440001f21b31b21981931751411271140c509508c07b03101814a4b276805823918814f,
0x123a24004918471921b0324aa7941be18169824e39f19e62b14414714a0180001b516f1140be08f08d1764f604005d6de3251f70002291d519817b1651140e109507b03104f6d927a1fc0514fb02d19710202247606a2cf47017425b10e1f724e,
0x122419223a2400490002291cb1b51b31981931651531140e10c50a909508f07b04f03f0310406df25d7124fb2467977966dc79524f03d0b224a00903f0ca42256a0bc25a00e48249849652f15216a05c01d22425616f04403e4ac793127187192,
0x179312719223a2400491844aa7941be18114414714a01879814d0531870001f11b51140be09508f08d4897051f779314714a52f4aa79469824e39f19e62b1be1871810001ce1b51801711411140be09508d08c0310406df25d7124fb246797796,
0x14cf2560d30ca3ec05c42b0d11011521f720024e39f19e62b79312718104918471979414414a0180001b51140be09608f08d2cc79610e04079a72125304479924f03d0b224a0096dc03f42256a0d00bc18e25a4820196a652f69824e39f19e62b,
0x179610e04072325304423e79547e03b0ca42256a18e24500e48249879b49652f79c79814a1471440181f769824e39f19e62b79312718719223a2400491844aa7941be1810001b51140be08f08d45172645270d4627661f81fb54c60c5ff01100e,
0x10aa03102219706a6300021fc1f906e02d03a10263301152e06f1f21f719223a24004918471921b0324aa1be18169824e39f19e62b16b01d1460001b519317c1751361140be0ab09007d06304f00e0ca49654e0002231ef1cd0ef09508d04f2cc,
0x125515079e52f1f779312718723a24004918471921b0324aa7941be18169824e39f19e62b14614979d0001b51140be09508d0406df7a00001b31b219817b1611551140aa09507b0310b573147e1f724e39f19e62b1830001b31b2180161155114,
0x10a909006105d65a02d0f21022d20fd0110341092240584ab4ae16b16e1f71be20069824e39f19e62b12724004918414c0001f11b519317b1140be0aa0900655307a110701110202d65a79f0f22d20fd03416b01d22412e16f04410003e4ac019,
0x10ce14979d1017a20001b51140be0a908d04d18c25945b76624e39f19e62b16f01d10654c1f71fb1f860c0111012000001d71cd1b519317f1551140ad0a909607b06170434075b24e39f19e62b09003416c01d1460002291d718015f1371140c9,
0x123a1920491841811f71be20069824e39f19e62b7930001b51140be08d70425934044c7a524703c23f1f81fb03b09054c60c1060340116cb4cf3ec25503e16c16f01d1f720079312724004918471921b0324aa7941be18169824e39f19e62b146,
0x14ae18618312614914c02001874d16e1441f720069824e39f19e62b7a70001b517c1140aa08d06502219706a6300021fc1f906e02d03a10263301103410922412e05816f06f1f24ab4ae03e7a316b16e7a614f1017a214c79d21b0324aa794240,
0x148e1fb54c60c0116cb4cf2183ec6397a916f01d1490ce1461f720024e39f19e62b7937a70f37a80001b517c11409008d06521b65e03e6d825569824e39f19e62b0002241b519317c1711140bd04d0ba2596db77014f4bd4af1092410580496ce,
0x162b7937a86ef21863914a0187aa0d40d17ab0001b517c17111408d06506403f25a63c44548e1f81fb54c60c5520114cf0d33ec00b1f720069824e39f19e62b7937a80cc1476ef21863914a0187aa0001b517c17111408d0650417042592c6446,
0x109508f0650632f86f36db2d86f256a02d18e67d5361026a86a60ed0114bd7ac0d17ab2186ef6391f71be20024e39f19e62b7937a77a814a0187aa0001b517c17111408d06503f63c63e55248e1f81fb0194cf54c60c1001f720069824e39f19e,
0x160c1091007ae15223916d05c04401d25625316f7ad14a0187aa7a81f71be20024e39f19e62b7937a71b325b0001b517c11408d0656dd7167126db0d06da56a67d4cf5366a80ed0114bd1be20024e39f19e62b06f2390002231b519817c1140bd,
0x139f19e62b7937a70f31071017af0002231b517c11408d06467c0181681440002231731370aa08d05d0554ac0445522241f769824e39f19e62b7930001b517c15513811409308d0612492e203d6370b87670096f455463f21c48e1f805801954c,
0x10e70287167041c30d30bb7670096f42c655463f1be24e39f19e62b0f30001b117c1631551371140bd0a909508d05d0e70287167041c30d30bb7670096f42c655463f7b17b048e21b21803221c2d41f80584cf54c60c1091001f71be20069824e,
0x117c1631551140a908f05e0532d86dd2c663f7b37930f306f00017c1631611551371140bd0a909508d05d0442544ac7b116e7b348e1930492403e014d7b00194cf20069824e39f19e62b7937a70f31017af7b20002231b517c16315511409308d,
0x11017af7b20002231b517c16411408d01512d0f60440102240fe7b57b61440180ce4963ec14e7b41071017af2e97a77930002231b517c16315511408d2ff42256a34b0f25fc1c22e500f76848e0f10fd0f724e39f19e62b0f30002231ef1b5193,
0x114e0d00ce14625316f0190187a915014a7b91017af7937a70001b517c11408d2530446392392187b77b87930002231b517c11408d47342256a74d04918e41f0190202416a86a60ed14d18603b3e024623d18f1f71be24e39f19e62b7937a7107,
0x116f03e2540441091464ac05801825528b15014a1f720069824e39f19e62b7937a77ba0002241b515511408d0c964b79114e3f30191f71261862410491830200001b517b16f1541331140bf0bd09509109003918064b0200c974d23900b01d044,
0x17a44530fb2c90100f70156ce18312616910654c1f71fb1f860c0111012000fc03416c01d1460001b517b1371140bd0bc0a909609007d06105c25614c6ef01816e1440002231140aa08d77b4af14f1017bb24104903918318012602074d16b01d,
0x176175f7bf0207be1f854c60c1066cb0111011f724e39f19e62b7ba2e97a77937bd14925605c14c4cf3ec0ce2007bc0001b515511409609008d7582590407667ba10654c0111011f70001b517f1140c00a909608d06118b70468f574259040766,
0x12440531881f76a67bc1491be7c00001cc1b51551140c009008d12a7576a704075f55324e39f19e62b7937ba7bd25605c14c0d300b0cf0197604cf3ec0ce2003f32440531881f76a67bc1491be7c00001cc1b51551371140c009008d259758553,
0x17047c23f32440531881f77937ba7bd25605c14c4cf2006a61491be0ca0d300b0cf0197c03ec7bc0ce0001b51551140c009008d04025d46245312d48604455c2247c10bb24e39f19e62b7ba2e97a77937bd0d300b0cf0197604cf3ec0ce2003f3,
0x108f06202249f4a025c04075c75d2242411930f70440496ce56b2381831266fe0207c30d300b0cf0197c04cf1692563ec01d05c0ce14614c1f720024e39f19e62b7937a77ba7bd7bc0001b515511409008d04422412d7617250406a10ba18b04d,
0x11c30d37c675d7c52411930eb0490390151861831801261be2002e97a77937bc1470187c40001b51551140bc08d75c7657bd0f722404412d79375d2000002231c917715f1140c908d07c06105142b3e00d060c4cf10510200022320f1ed1b50bd,
0x13270362e01ad65c5691b417510f0f40407121fc70503b02d0eb42200910510200e1bf0b70bc4680cb02803d04d34b50200b42b6371c324a2590d31f71be24e39f19e62b1880200002231c91b519317b17815f1140bd0bb0a908f03d0e702871b,
0x10187c41880207c77a70001b515f15511408d6f57c622404412d0f77937bd75d2000002231f11c917b17715f1140c908d07c06103f4210d40ed3ec0d07c54cf1be2007a77bc7c40001b517715511408d06206b6314df06c1ef46f2cf22410b12a,
0x17937a77ba0001b515511408d0406e649e0111f724e39f19e62b4aa4211be18e0001f11ce1b519317b1531411140a909509106306104f03f0310100fe7627610400f64620157ca75d7607c97c81f720024e39f19e62b7ba2e97937bd7bc0cc147,
0x124e39f19e62b7930001b511408d46f2cf22410b3270361ad65c5691b41751fc04002d7051027cc00942256a0bc18e5fc42154e42b4aa3e80ca0eb00e0ed14d23a0530495ff2442411067cb1880207c77c47bd7bc1f71be20069824e39f19e62b,
0x162b7932427ce14614910514a25505c28c05810820014c0001f117b11409008d06202d6cc1051020400114df14f10106b1ef4a44b303a01812b14a1096ce65e6393221262532190e70200440327191822392187cd7ba7a71f71be156397158698,
0x103912701d64b67d16f0c903e00b25423912e0d04a44b201914f7cf1f715639715824e39f19e62b23c1851460ce1490ff24124403b1052427ce25505c28c05810820014c00017b11409008d06201d16b16f53303e2544ab4f91be69824e39f19e,
0x139f19e62b23c7ce14c14600011409008d06203a63312903401516b12701d67d16f0c903e00b25423922412e0d04b201914f23c1851460ce25505c28c14c00020e1f21b610f10309109008f53702110c18a47d0406df53003a12918001516b168,
0x110101110621b4410321807190534f87887941871f71be69824e39f19e62b7937ce1461497d20001f117c1140be09008d03416b63301d03a16f12903e01525422412e4ab1274f97d11f27d025505c28c0581051080ff1be20015639715869824e,
0x125b14f7d400017c1140bd09008d0bb0096f470455463f6f12240440f72380150392e96ef34716f05c01d63473a14e05323d1861801264f90207d320024e39f19e62b7931857ce14c1467d20001f117c11409008d01d16f16b03e52e2556a56a6,
0x17ce14900017c11409008d27b0513f619625057402203d0fb18f0b72d07b57672c663f12a0f722401561f2e963916916c34725601d05c7bd6340d01c300b0280c90e718312678f0201be20024e39f19e62b7931942421857ce14c1460ce7d20f3,
0x10ce7d27d60001f211409008d16b53001d12916f0156fc12e56a68652f4aa7027941871841811271be69824e39f19e62b79323c2421857ce1461497d27d614f0001f21140be09008d0587d128b15079e7941877d514f7d41f21be200156397158,
0x162b79319423c1857ce14c1467d27d67d80001140bd09008d18f75c02206a0020710405740fb01006c0fc03a03412a0f722456b61f6fe63916916c25601d05c7bd6340d01c300b0280c90e718378f0207d714f1be20079319423c1857ce14c146,
0x17d97d87d67d21491461be69824e39f19e62b7932427ce00011409008d7a448645306a0020710405740fb0100fc0342c906c22403a04412a0f72380150392e916916c34701d05c7bd63424414e05323d1861831801264f90201f720024e39f19e,
0x14997176f256a1c204d34b76872a5ff10644114d1800534f87887941871811271f71be20069824e39f19e62b7931942421857ce14414714a0187da0001f117b1140be08d01d16f16b03e53325514a79e10101110621b4410321804f8788794187,
0x17da0001f117b11408d2c67850876b95610fb5740f404007100206a7ca06c0d303a22400b12a0f70440cb56b23800e48024e39f19e62b79319423c0cc14414714a0187da1261831054f90ee2440531860207db1857ce0001f117b11408d04f040,
0x123c1857ce14414714a0187da0ef7dd0001f017b11408d2c67850876b95610fb5740f404007100206c06a03a7ca12a0f701522412e1c304402871f0e77dc2440531051861831264f90207db1be24e39f19e62b79319423c1857ce14414714a018,
0x119423c18514414714a0187da0ef7dd7de10524003b2427ce00017b15f11408d0502c67850876b95610fb5740f404007100206c06a03a7c612a0f701522412e1c304402818312671f0e70204cf00e24418714e0ee1be20024e39f19e62b793194,
0x14aa18412764b78f7df10503b1be69824e39f19e62b79323c2421857ce14a0187da14f7dd7de00017b15f11408d2c67850876b95610fb5740f404007100206c06a03a2241267c612a0f71c30e804402076802871f7940e71be24e39f19e62b793,
0x103a12a7680e77e17930ef7dd7de14a0187da23c7ce00018017b11408d04049971742256a5fc18e52f5764aa12779e64b78f7191f71be69824e39f19e62b7931942421857ce14414a0187da0ef14f7dd7de7e000017b11408d04f56a48270252f,
0x10eb08d0532c67850876b95610fb5740f40407e222418312612a0f71c304402076802871f7940e77e17de0ef7dd1be24e39f19e62b7931941857ce14414714a0187da00017b11408d18f75c02206a0020711941c30281be0f722404471f14406c,
0x10cb78f00e24e39f19e62b1940cc06f12712a0eb4781857ce63f22404412d7937e31440187da0f700011408d07c04f1804410395ff0ef0ec00022320f1b615308d05404423971f57600e69824e39f19e62b7931440187da0e80281be000153114,
0x114a1440187da18523c7ce7931be20069824e39f19e62b00011408d27b04f05117819601e02217324618f6456f47671c30280e77e663f22404412d0f71be24e39f19e62b7931947ce1440187da1b325b1747e300011408d07c7670d36f400b631,
0x102d1f91027964761f70cd0e71bf16d2cf10e23c03a2d842216a01d14556a1c224e39f19e62b1487e81922400001b219317c1571531140ec0a909512e0150441294ac03a4192d842256a18e48254e42b0ca00e4807191c20e77e47e556b7e77e3,
0x11c214824e39f19e62b14601d1457e80001b51b117d1140ec0c90bb0a96d904f3254fb6dc14f7e927a0511970222401921f70cd0e714625b17423c03a2d806a47042216a01d14556a1c224e39f19e62b1487e80001b219317c1571531140ec0a9,
0x139f19e62b14816a01d1457e800019317c1140ec0a907b03c6db6dc78f1911810227ea1927eb06a23c47003a1291260cd0e71462d842216a01d14556a1c224e39f19e62b1487e800019317d17c1140ec0a907a02072924118471b0490cd0e756a,
0x11bf14616d42216a01d14556a1c224e39f19e62b1487e87ee0001941140ec0a907b42b65101924414e42c64b78f12812e18101532d12c7ed0cd0e71bf14616d01d1457e800017c1140ec0a907b2d22d00f80157ec46a16d2cf10e42256a1c224e,
0x112e7ef7e80001f11140ec0a907e07b7057176ed04042216a01d1451487e80002281f119317d17b1140a909107b0310406d05344f902d1051021016e701914e42c64b78f12812e0fd18101572032d25212c1f71be2001563971586980cd14b0e7,
0x10a907e07b65c6ac1b47190e756a1c21487e824e39f19e62b00022b19317e1140ec0bf09507b3121b827902632527d1b71ad65c3276ac1b47f06dc42c1f70cd1bf7190e714642216a01d14556a1c224e39f19e62b1487ee56b128152661253044,
0x17f37170407ee42256a1c224e39f19e62b1487ef16a01d1457e800022817d1140ec0bf0a907b7057170407f21fc02d1027022457f11526612531840442e912812e12b1f77190e742216a01d14556a1c224e39f19e62b1487e87ee7ef0001140ec,
0x10401f72000cd14b0e742216a01d14556a1c224e39f19e62b1487e87ee7ef00017d1140ec0a907b7f042c1887f40cd0e756a1c21487e824e39f19e62b7ee7ef00022817d1140ec0a907b7f04e124510747e24004918448002056b1f70e7126015,
0x11b21847f26ac78f1882451f77190e77ef1b47f61527f70001f21140ec0a907b1846df78f14f2456e504425315066105c14b0e756a1c21487e824e39f19e62b7ef7f60002271140ec0a907b47e04918478f6e610701110063415005c7f5705717,
0x119e62b16b0001b319317e1571140aa04f0314c21b827902632527d1b765c1b20361b01ad3272380446e56dc42c7f81b47f67ef42216a14601d1f70cd1450e71bf56a1c21487e824e39f19e62b0001140ec0a907b0261b81ad4c202532b27d1b7,
0x17fb19204924223f1071f72001450e756a1c21487e824e39f19e62b12e18400019819317d1621571411361140ec0be0911000116e720014b7e80001140910650616e542c24547242218b6a41f70cd1487e80910342240444ac16e71969824e39f,
0x11411331140be08b04f03102219206a04900223c06e19703a05163306f25b1f204046e1f724e39f19e62b0001e31d91b317d16115714113611407d03119702205106a27a00204f06e24603a6d903c6da17406f25b79f1fc1f904060c02d705102,
0x10444ac71969824e39f19e62b42c0cd7e80e70001f119317d16f15d1571441331140ec0be08b1f253363314903a71b23c24604904f34c27a1967fd1f70cd7e812e0342240444ac71969824e39f19e62b1840002291f11d919317d17316f161157,
0x10001f119317d17316f1651611571431411331140be08b04f0311740406d94fc32524603c2481f724e39f19e62b0001da17d16514314111403132524605d03c27e2487fe23e03b7fc24f03d0b842200918b0b61f756a1c214821b0321bf034224,
0x152e06f1f253318e42280123e03b1f71be56a14812e0910342240444ac71969824e39f19e62b18442c0cd7e80001f119317d17517316f16115d1571431331140c10be08b04f04f27c27a7fe7fd80012e0342240444ac71969824e39f19e62b184,
0x17fb7fc24223f1078027ff24305342c1f72000cd14556a1c21487e821b0321bf12e0910342240444ac7190e769824e39f19e62b1840001f11ef19317d16f1571331140ec0c10be0bb08b4f20226dd19206a1fc04900202d23c06e10203a7fb633,
0x107d03132523e4f224603b0226dd24019206a04900223c06e03a63306f1f204053708f42210c1f71487e80910001b319517d1611571551421361331140c10bb07d03100206a06e0226eb4f279f06f03c0401fc1f953760c02d66919210210c049,
0x11931140ec07b0401f247d63303a23c1f724e39f19e62b0001b617d15714113611407d0310b803d00924f0b605d80027e8053251f724e39f19e62b0001d51b317d16516115714113611407d03127a04f7fd0001d91d51b317d161157141136114,
0x10e71f720069824e39f19e62b0cd14814b7e80001140ec07b2468066dd63323e06f1f203b7a124004980780414f2458037fa18412902003401518022412e64a48004456b56a1c21487e814416816b74d4ac16e7f97190e769824e39f19e62b000,
0x18091be24e39f19e62b1487e816b74d0001941140aa07b04f4fa4f26557051f40f50404df1ef03a6ce2f81fc06b4f902d10167b6511051020194cf6e718342c24414e02078f12e12b64b1810152fe12c80874d16b1687f921b56a0327191c21bf,
0x119517d1571551421361331140c10bb09107d0314fa4f26557051f40f50404df1ef03a2f81fc6ce02d19406b10165110267f0194cf6e718324414e02064b12e12b78864a01523712c1f720014b71942c0ef00e0e818c04d72656a4210cd1c3028,
0x125b1f21f769871956a4210cd1be1487e824e39f19e62b1920491840001b519317c17315d1571361331140be09107d04f06a00202206e4f203c03a1fc1f963302d06f1f21921020400497fb53724223f10708f80442210c1f71487e80910001b3,
0x10536e525422412e64a48004456b80a4ac74d16b16e69871942c0ef0cc00b0cb00e0e818c04d72656a4210cd1c30288091be24e39f19e62b1487e80001140aa07b04f04f27a4fb0511970226d906a1fc1f900202d06e10203a7fb63352e17406f,
0x104d72656a4210cd1be24e39f19e62b1487e80001b519317f1771140c90bb0a906104f80e7050cd4221487e80001f11b51801140c50910317fb6e60001f11801411140c509106103f0317fb70510704053380c80780b184129020243034015180,
0x113311407b04f6dd71b7126db80c10581006a4702d806f04080f80712e04412612c42c14617042216a56a4210cd1be24e39f19e62b14822303416d01d1457e80001f117d1771571331140a907a04f4717664751f716d42208e02116a01d14518c,
0x11140a906204f04f27a4fb0510001e51e11d91b516515d6514cf6e724414e64b64a0402375032d212812e0f801581103420014b42c0ef00e0e816d08e02116a01d80d14518c04d72656a4210cd1c30288091be24e39f19e62b1487e800017d157,
0x180942216a01d80d14556a4210cd1be24e39f19e62b1487e822281200017d15711407b06204f71b19218f02219781323c06a03a6d94702d817425b14642216a01d14556a4210cd1be24e39f19e62b1487e81051fc02d1021f700019317c165157,
0x101512981600017d11407b06104f81023c06a03a1864702d805304014e80e6e781522281220014b1c342c0ef00e0e802880942216a01d80d14556a4210cd1be24e39f19e62b1487e800017d15711407b04f7057170408146dc1460ef00e0e8028,
0x139f19e62b1487e823a12b12e0151298161051fc02d1028171f700017d17c11407b04f02068518641905304014e80e6e720015639715814b42c0ef00e0e804d7261c302880942216a01d80d14556a4210cd1be24e39f19e62b1487e812b12e128,
0x170547b0408181058178160ef00e0e802880942216a01d80d14556a4210cd1be24e39f19e62b1487e800017d11407b04f8131974f96816856d941917425b15639715804d7261c36dc1460ef00e0e802880942216a01d80d14556a4210cd1be24e,
0x17880ea2440530ed71f0ce00b0c90cd7e881a0001f117e1681140a907b1b80263122791ad32527d1b702565c1b26a11b48196dc14601d80d04d7260ef56a00e4211f724e39f19e62b0cd1481457e80e81c30288091be00011407b04f7884f9237,
0x10150b45230d124e39f19e62b14b18e04d25803f0d41c30288091be14871f0ce00b0c90cd7e881a0001b117e1140cb0a907b07904472012e78601512602075924003b23f1910b45230d124e39f19e62b14b18e04d25803f0d41c30288091be148,
0x162b1be14814b7e80001f117e11407b2396f004412612c81c19202219705127904f1796c924719003c81b71f0ce5231c302880924e39f19e62b1be14814b07025c3f32440531f70d100b0c90cd7e80ed81a0001f117e1140a907b04472012e786,
0x100b0c981a0cd7e800017e11407b12c56b0150390f86ae5900ea0ce5230d100b0c90cd1c302880981a24e39f19e62b1be14814b7e818881e00017e13311407b0151260f802059074d16b81d7880ea5230d100b0c90cd1c302880981a24e39f19e,
0x112c00019417c1140a907b18f02270d06a7750405230d100b0c90cd1c302880981a24e39f19e62b1be14814b7e882012b01512c00019417b1561140cb07b01b23903904456b0001951931510bf07b23904403971f56b16b22281f18881e0ea0ce,
0x11c302880981a24e39f19e62b1be14814b7e812b23a50304082022212e01512c00019417b15611407b01b50f1af3f32466456f463f1b31f70ed0b15230d11c302880924e39f19e62b1be14814b16d01d1450fd7200ce00b0c981a0cd7e80f8015,
0x160c02223d1f818f70d18106a03900282406c50307104082312e09101572022212c2000ea0ed0ce5230d100b0c90cd1c302880981a24e39f19e62b1be14814b7e88200001941140a907b2413f304970d19406a8227751f70ed5230d100b0c90cd,
0x10fe46025382174d0ea81a82600019317c11407b6f470f0407603f37610ff24450257718818523982104482516d71f01d1f76981450ea0ed0cb0ce0b45230d100b0c90cd1c302880981a24e39f19e62b1be14814b7e88200001140a907b1943e0,
0x139f19e62b14814b82016e16b74d08e71c82625803f0d41c30288091be0ce00b0c981a0cd7e800019311407b50f2466516f40b11b203618a71c25803f0d40ce0b45230d100b0c90cd1c30288091be14814b7e86ef2394ac16e69824e39f19e62b,
0x182852324e39f19e62b14814b16b82018a24908e71c82625803f0d41c30288091be0ce2000ed0d100b0c981a0cd7e800017b11407b19402204906a2410023f318f23a06c6ca5030710408274bc2392184604ac2538211f76980ea0ed5230d124e,
0x16f48290f801512c8281b203618a71c8260b40b125852303f0ce0d10d400b0ed0c981a1c30288091f71be24e39f19e62b0cd14814b7e800011407b1943e002223d18f6ca06a6c500218123a06c0395030718240400ea0f83df60c6c612e01512c,
0x119604f02217819401e3e060c17324623d1f818f6456f482b17425b1b320012782a0ed4211be0d100b0d256a14824e39f19e62b0cd7e800017c11403256363f4ca71c10c18a1450f782a0b418e14904d0ba1487e800017c14211403250f3f3246,
0x10cd1be7e812a82a0001140ca03219304970d24023d3e082d41a1f960c02d27c1fb1f720012712a0ed07125d04082c6b50d100b0d242156a14824e39f19e62b0cd1be7e882a00022a11403200206c06a03a02223c1940001b61590c700b05127b,
0x182f82d19505127a34282e25d17607104082c6b50d10ed00b4210d256a1be20024e39f19e62b0cd1487e812712a82a0001140322403e004954c1931f71270ed82d19505127a34282e17625d07104082c6b50d100b0d242156a14824e39f19e62b,
0x118903665c6e51b432572924671203b1f724e39f19e62b12a42c6dc14678f12782a0cd42216a01d74d1458301487e800015f15d1541140c007906304f1c35230284211c21be24e39f19e62b0cd14814b7e88300001761140953e060c23d1f870d,
0x110014e01942c64a78f34a8311f71be24e39f19e62b0cd14814b1457e80f712712a82a83012c23700019411409518960b03665c6e51b40403256db2461f724e39f19e62b7e812712a82a8300001f11b217f16516415414111409106b67a34e60b,
0x10d10cd2374f910514f12782a1f91fc02d1027fb15005c15214b7e81018341f700019416311465c03625010b03d01242308c00508700f1b410f0f465704006f6dd7128331f103a23a04924183209180f4227206dc16a14601d74d18524364b053,
0x11f91fc02d1027fb15005c15214b7e81011f76db83512783014f83412a82a00019417e11418960b03665c4226e51b416a04001d06f74374d6dd64b04923f24424103c4af14814512a12d8302221090584ae25269824e39f19e62b20064a0c900b,
0x180f7051100f50408366db8354f91057fb15005c14f10115283422214b7e80f712712a82a83000019411406b67a34d83300980f4220bc18e04d3316a165c6e51b417514812c1090584ae25269824e39f19e62b20064a0c900b0d10cd2374f9105,
0x16e51b40408381fc4f902d6db23d1f81f71be24e39f19e62b1487e812712a83004483712d82a0001f11641144fa16b00501d08a16a08f01242210c5341100f524e39f19e62b1481457e80f782a8300001b518015d11410c08a00501208f10c4fa,
0x183004483712d82a0001f11146dd06f04923f04024103c8382f81f94f902d1051027fb1f712712a8396e583a04483712d82a7e88300001f11140650d152300b42c6370cf1be24e39f19e62b0cd14814b7e88300001f111409204d7266a163765c,
0x11f583e00010a15683e00009816583e0000a41fe83e00020c1bc83e0000ec69583d00010f34a83178f14f83c12782a14b1487e81be00011404006f80f6dd16a04901d24174d03b4f902024318605314e01910110783b6e583a8391457e812712a,
0x12054db84183e8460002391ab19f1180f102701704620541b41e26184600023119f1820182a41ce40804e2ec22f6d603750a22d11e04a0142a12a283e8460002391d31b71ab1450f10d108107707315b8450001aa39784200009b20183e00021e,
0x10002391d31b71ab1450f10d10810736d650a84983e8460002391ab19f0f10d10270176d650a8498483fd40883e8460002391fd1ab19f1820f10d10290e24d000d0de0271130dd01301c08107907650b3213230990932a801f17d39e26f04617b,
0x184d8460002391d31ab1450f10d10816d641e50a11e0145a040841d84c84d2a283e8460002391d31ab1450f10d108107711c01657d11a12083e0001ab1450d108107420504650a5082ec84b41c5211ce04e56e13513201612511c8472a284683e,
0x11450d10ce0816d641e50a11e57d01411c0161358503fd4082a41c91cb31d3e784f84d6d72a219883e8460001ab1450d10ce08120504650a5082ec84b8460002392311ab19f0f10d102720504650a5082ec84b13501611c84e3fd40841d84c2a2,
0x11ab19f18114b0f10d10830758502753ca2623de36b1200001ab19f14b0f10d10830750740dc66766e5b02c423003713083e0001a31450f10d10820dc66766e5b057a53823003713083e8460001ac1450f10d108257c56c25e207851198846000,
0x140819822e12f8588410002321ab14b0d10ce36941d1ac26240885701485523126d39a39e26626f85485313103711b1308522a21980001450d10ce84a29028a05e2618560002311ab19f14b0f10d10830758503ca2750413de122014855000231,
0x107c4283d13b80032bb43408407211611308357e07743f01c0dc31c1cf22f04e59f22e0bd12f22b0c88410001d31ab1a31460f108103c03930511357e43f01c0dc0c831c22f3d30c104e59f2c40383e71371342250a136a3993961ac22a2620d9,
0x11150f10d10b907739e26d26f8572c411b01685b85919812f8580001ab14b0d10ce6d641e50a11e01429012005e57b2880551ab0241a62a404a1c91cb1a731d3e785a3d30c12c403813713411c2a219822b85885983e8460001ab14b0d10ce084,
0x10242902634081a61254ee2a404a1c91cb1a731d3e72b731b2660e439a66523185e22b12f8582a219883e8460000d10ce00357f07257e59f85d07701c58c2ad2c430853825e20785c19885884184600014b0d10ce2a657b1c92b331d0001d4181,
0x102385f0001ab1a31820f10d107784f5a21c702919902385f00022f1ab1450f10d108107384f29059f5aa1c702919902385f11b1210001ab1a30f10d107604a6775d55d400d0dd01c8410001ab14c0a50760496d641e50a11e01425e1200411a2,
0x11a31811460f10a50774d835b3bd61907c07343500308407257e07701c8410001ab1a31811461150a508107504985a0c13d33f286011b31e22f04e22e12f0001d31ab1a31460f10a507685a0c13d33f286286086111b0142611201631c7029199,
0x185f0001ab1a31450f10d125f0484ef27586284d84f0001d31ab1450f10d108157d8548668631631c702919902385f83e0001ab1a30f10d107707c4d800335b3bd0725d55d45924e92c486511d01486431e22f04e12f22e07701c8410001d31ab,
0x11ac26240801485785511b01622b12f13726d39e26f23139a26686a0001ab1460f10d107c4d80033b33bd0722045d55d45924e90465b02c413601686412f86911c86707701c1631c702919902385f8410001ab1a30f10d18688541c7029199023,
0x11c702919907701c16302385f8468410000f10d100357f07257e07701c25e8410001ac1460a508104956c57c85420725e53886c8460001450f10d153a26285785511b86886b23126d39a39e26626f13786a1c702919902385f0001ab0f10d1369,
0x116302385f8718410001a314b1460d108186e2c457a87053816302385f0e186f83e8460001ac0d107c0035930725d55924e907701c16302385f0e186f5388468410001ac14c0d107c0035930725d55924e92c486e31e22f04e12f22e86d53886c,
0x11450d108103b22f3b643f03705711923027839d4bf0a35cd1990e500d0e186f0dd87101b15e05b07c00307207701c16302385f08484484100023914b1450d10810144286774db07c3e511308343500343f0840723d357e07700d0e186f0dd01c,
0x100d0e186f0dd01c16302385f87183e8410001a314b0d108126157d05e56e61204e87425f43f0483e529027587308416302385f1c50e186f84d87183e00014b1450d108101422f0375672301c70e500d0e186f0dd01c16302385f8410001d414b,
0x112f1320161378770771c50df00d0e186f0dd01c16302385f87183e8410000d108186584d12011d01411c01686013287616302385f0e186f8710001a30d10812906773cc3cb22d13101457d03756e1cf22f04e87443f2ba87584d8720771c50df,
0x139a2660001a41450d166d50a2083f02a809932350b0810131133a54db5080e500d0e186f0dd01c16302385f87126d39e26f03823139a26613387883e8468410002391a40d10272906773cc3cb22d57d01403756e1cf22f04e87443f2ba87511a,
0x107701c1630238410000d10cd1ac36a3fd3ca87987b87a23139a2661378710001a40d14081ac05e36a26125f3de04829027587111b87813723139a26687a00023a1a40d13cc3de2902758793cb1cf04e23022d0371c586f87113011b878137231,
0x124a0b857303d30223e58f10612718110e1742168818438400001d919717c1791601280bf0be09503f03124c88000016a39f87f0002111a087e00021687d85f0000d107c4d80033b33bd0722045d55d45924e90462c487c13611b8788710e186f,
0x103c23e18110e83f84384000017c1791631601290bf0be09505303f03f2590d204d00b1490ce0001c917909003f25303e04417022201d5242190002251971531431280c30ab0a909506722282152425316f71c6030ce00b2580d20b603f00918d,
0x11fa24803c23e12788184384083f00017c1791631600bf0be09505303f66101871c18a8846360ba1fc02d84300022717c17917116310d08b03f03214a0186ba14516f88371c88410d01210c18a6360ba88223921851e57658f1062481fc02d1fa,
0x10002251ef1cb1801571410c109007b05350316b08e70402188833f0f533c1f40001cb1971801571410c109007b2e408b1b000503608f18b0001801410c601925888403f60325957388625403e25514a6ba28d1c105802821d1c021a885174106,
0x10b50091c10b902803d1c324a25903f25818c14758f0f533c1f484083f8810001ef1ca18017915709507b06305303125503e6ba21a57757525423922483f0001ef19812b09507b06305b05321a03e57757525423922488925505c14c33c1f483f,
0x106305388d88e0001ef1710a909508f07b06305308e50371c16b0001c91971801570aa08f07b21d0585fd21e84083f0001ef17112c07b05301866114a5726ba84000017112b0a909508f06357266125316b0444bb57556388833f88b14501888a,
0x188712702023a1831062440001b217d1791631600bf09505303f88c0ba0001ef1ca18017915709507b06305321a88e57757588b23922483f0001ef19809507b06305b05357516d04401d25316f89088f33c1f40001ef1c919718015709508f07b,
0x107b06305316d44901d16f71c60318d14872657324a34203d25105d17748641a45382d06a1f00fa00202c06c1ef8911062442481fc02d1fa03c23e0711761f425d8818430001c91b619718017916316009508f07b05389188489389233c1f4040,
0x11d919717c17916008f07b0311485730180ba1478818430001d91ca1791650af08f41a82d1771f057302c1481ef0188930ba14789525d1f407124803c23e8962441068818430001b618017916316009508f07b0530f601589212e0001ef198095,
0x10fd0342c722216d04401d25316f10d89001271c10c18a63689989817410e0408978961062442481fc02d1fa03c23e8430001b617d17916316009508f07b0530fd03476722216d04401d25316f71c60325918d14857330289817423e881843000,
0x125704401d05c22416d14a64071c01825918d14857330289b17458f1fa24803c8818438400001c919517c17916516315909508f06305d25203e04421b22488d63f63871c10c18a6360b41fc02d8430001c919517c16315910d09508f06305d032,
0x108f05303e25216f04401d25722416d05c44914a71c01818d14872657324a34203d25105d17727c45341a06a82d00225d17607104089c58f2481fc02d1fa03c06c03a23c8818438400001c91b619517d17916516315909508f06305d03e25216f,
0x189306c12a00282d06a41a45325d07104f04017717457325903f2580ba88489e04989424803c10624124423e88184300017d1791631600bf09505303f41a82d25d07104017717489889d12d12a0f789a10624803c23e0001b617d179163160095,
0x130217425b1f20f30408a103d24a03f25818c0ba8841468438810001ef1b317d1791651610c70bf09509006305303f04918382d02012a1278938a00710001ef1ca1b31801790c70bf09506305382d1f004902c23a1ef0711f40001b31801580c7,
0x107b06305389025316b04433912c52089601512712b02003a23a1832eb04919402219605127b89817406f25b0408a10001ef1ca1b317d1791651610c70bf09508f06305316b45e3390fe0fa52089602c12742d02023a18304919402219605127b,
0x106f1748438810001d917d17c1791651370e30cb0a905d0fd2c703416d01d16f89071c18a6451b217350f01e0b117889904f5203398a489610624423e1b31740001d51c917c17916116009508f07b05325389004416b2228960001ef13409508f,
0x18a517425b1b38a323e2442411060001d517d17c1791611600c70bf09508f05364557318a18d8818430001d91791650e30d90c40af21b03e88d16f01d16d8a60001d917d17c17916f1650e30cb0a909508f06305d64018d30257364558963f1b3,
0x10538918968aa8a00710408a98a38a224618f89f0d00196680ef24514f18810624124423e83f0001f217d16009104918382d02012a1270001b30c70bf07c00b0442522248a78a671c8a817301e17804f27b05119602219404918302012d1270f7,
0x124410603b24514f0ef83f8408430001f217d15d0c707b16f6c189014401800e0d30cd0ca58a1c423e58f3398a489624410684383f84000017f17a16010d09508f07b0530cd58a0188a11478918a089683f0001ef1b31800c70bf09508f07b063,
0x11044e124414c05c1508ab58f10603b24514f83f8400001f217d15d07b16f8838901b251e71c02518118a1ae3e063655589e2460b18a98998988ad52017410e1b30408ac18824123e14d1fc02d10421d05810a4e13398a414c05c1508ab58f896,
0x18430001b61b119517d17316015910d0c809508f05d05303e25216f04401d22416d0001951731380a944916d31901d12916f89189027a27c06d14714405141a00201825d1f40710d30cd8ad58a25a24b89e04919206919518f8ae8960ef24123e,
0x117463f0f704084300022b1d91b117f17d1771651370a908f08d07c2514c905d27c04f00022b1d91d71b117f17d17713708c07c4c848627a04049f7673f68b018d04d1471440180b80d30cd03d58a25a24b24889e03c19518f23e1fc02d88183f,
0x10228b103a23c1941833e002012d12a1270f78af1fc02d25714c10405c4e115014d8ab0ef18824124423e58f10603b24514f8438400001f217d15d24689f8a958a83f00017d17c1611600c70bf09508f05303f76730264517301e1788b20181b3,
0x11b117e1370cb09508f06305d05b0530261af0b21710250095731b00b48818430001d91cb1791651400db03525a04d8a818d2c727b1af1b205102517425b1b30001e31c917c1651370db0a905d8b38b01440180d30cd8b427b05125b0401968a0,
0x11b40001ef1b319517e1731650bf09508f08d06305d05301e17117958e8b70bc25a04d18d1b20210251891b00b47860342c60fc0f60f08b81940491751b40001ef1c91b31b117e1651370a909508f06305d0534bb8a489612a5740fb0100001ef,
0x183f8400001f21ef1b319517e17316508d06305d1798b75420361b40001cb17e1791651431410e103503101e17117958e8b70bc25a04d0b418d10d5100210122c608d08a0f00915624bb0343398a48961270201838b98b01471440180f410f175,
0x117e16508d06305d1940497861832fc03451056308e10b08a02101218b10d8bb0b566312c53e0b925104403d23924a2593e803f64b00e16b18c0ba0d20c901d88400b21a16f0d003e01966825515005c1490ce14614c8ba0ef18858f14f10f881,
0x117e16508d0631947860491832fc03451056316908e10b08a02101218b10d8bb0b566353e0b925103d24a25903f64b18c0ba0d20c988400b0d01490ce01966801822212c15014a04405c2542578bc18858f14f10f88183f8400001f21ef1b3195,
0x114914c01825818c0ba14710f88183f0002251f21ca17e16508d01d51008e16b10b02170401218b10d8bb0b566353e0b925103d24a25903f18c0ba0d288400b0d01490ce01966801815014a6ba88e89625312d0ef14f10f88183f0001f21ef196,
0x10bb04d8c08bf16d0920342220448960fd0f78bd8be0ef24124423e58f10614f83f8400001f217e16008d16f89001d31614918e0001ef1ce1c90ad09508d07b06305300508e08a02101218b10d8bb0b566353e0b925103d24a25903f66815005c,
0x102012a1278c31ef02c0fb0001ef1b31331050bf0950630600533398960001ef13309507b0630600530b28bb00910d18a59001271c09008a01d56316d0fe10f1458840cd18e0bc04d1480001c917e17916513808e0d088401966815005c14c604,
0x10340f410f1f318e0bc04d1488c258a0cd83f0001ef1c91b317e1651330bf09508e0630530b28bb00910d01208a5905628c418a03471c16b0f410f1f38840bc04d1488c258a0cd83f0001ef1c91b317e1650bf0aa09508e06305304923c18303a,
0x12450ef88183f0001f215d6b80fb64b0104780f78a470416b22258f8400001ef1cb17e1340c50bf09506305b0531830208b91270f78a48c68c58c288458a0cd83f0001ef1c91b317e1650bf09508e0630538bb10d0b201200942208a5905628c4,
0x18c714823e10f8c42411f389624410688100017e1791601330bf09508e07b0535628c40348c80f000f08900556308e08a02101218b10d8bb0b50b20090b903d24a03f25818c0ba8c758a1451480cd8c11f310f0f48b523e24424110603b18814f,
0x156210b08a1062440001cb1601431330c509508d07b06805f05705388d70416816f02156308e03451056210b08a01218b10d0f410f0001cb19717e14413312b09507b06305f51008e10b02101218b10d8bb0b50b20090b903d24a03f25818c590,
0x113312b0c50bf09507b0538bb6630b925103d24a03f1492580183161444228810001cb17e1791651430c50aa08d0318c016d04d0340ba5624224ca0361062440f410f0001cb17e16014313f1330c509508d07b05f0538c004d0ba16d422034036,
0x166353e0b925103d24a03f2580ba04d18e8cf8cb23e8c42411f38962441068810001cb17e17916013312b0bf09507b0530fd8ba25303417088d2cc01d7048ce1690214221890b48cd8cc23e0f48ca8cb8968c42442411f31060001cb17e179160,
0x109507b0530ce62160325983f0001cc1971711600ed07b04f0fd0348ba16d25701d05c25316f14a71c6030180ce25862103f25918d8d08ca89612702024124423e58a0ca1c10280e800e58f10683f84000017e1601330bf0bb09505304f8bb0b5,
0x107b05f0318bb0b50b20090b903d24a03f2580ba8d38cb8d20342d23392fc25417003e2556ba21a2375760391828d110623e0eb58a0ca1c10280e800e88183f00017e1601330bb09505304f8c08c204d10624423e0001cb1c917e1791601380ad,
0x117116012b09507b05f03f03289e18f0498a023a8912418962441060001c918017d17916009508f07b05389f18518f0498a023a8930408d50ba10624124458a83f0001cb1ca17d16009507b05f05303f57330017423e8818430001cb17c179160,
0x10b40b18d530017410e1b30408d718e88404d8d633989623e0eb58a0ca1c10280e800e58f1068d40ed18605324483f8400001f11cb16013309507b0531fa88603c24650f1af8a871c88d14a5726ba10623e8841b31743000b18400001c917c179,
0x18da8d458f1061860eb0e858a0ca00e0ed0532448c983f84000016015d1330950532556ba03e21a25458d0202fc1271061860eb1c10280e800e0ed0532448c983f00016015d09507c05371c51f8a80361af1b250f24688718250157651e21a8d8,
0x11d51cb17c1791601330c50ab07b05f02d1fa1fc03c05d24627c84300022d1d616509103400556308c4ca01200013f1330c50ab0690671b250f0b152424688230010e89f04018271c8d750157651e0ce25821a16f62103f8d225918d8d9339896,
0x125d1f40f50b50400098d518c0ba8df24123e3390001d51cb19717d1791601330ab07b03f03516d03401d33b88f8a041a25d1f40408de18e88404d24123e3390001d51cb1c919717d1791601330ab07b03f03610c1b28dc50f0b40b18d510e000,
0x10001cb19717e17917516b16513308b07b03f10b01251010d08e8bb0b202142200918c0ba10f0001cb1ca19717e1791651330c507b0358bb0b50ba66353e04d18e18b2510b903d8810001cb17e17917516b1650c688802133f08e33c5038a041a,
0x116b16015313308b07b05303f8a041a88925d0408d50b518c0ba53e8841490181458e08e33392410b98dd25103d23e8810001cb19717917516b16013308b07b03f01208a10d5628bb0b20344220098c25900188848e28e110f0f40b903d339881,
0x116015d07c05314601d42b16e25516c03e03421a2542245012fc1278e524a2590cc62143000b0d11528db1860eb0ca0e800e0ed0532448c983f00016015d13305314601801d66146021a16c12c57603401523922412e8e458a83f0002271cb175,
0x124423e0eb58a0ca0280e800e88183f0001cb1981931600a907b05304f0190408880f30b52c68e153e70414903d01824a2590cc66162143000b21a0d11522245018da2fc1270f723e1860eb0e858a0ca00e0ed0532448c916b0908e688183f000,
0x105303f0f200f8d50f30400888880050b58e108f0ba53e70488414923e03d8810001cb17917516b1600a909007b03f0190f200f8d50f30400888880050b58e108f0ba53e70488414903d01824a66162143021a6600d115257601589623912e106,
0x108d07b04f0ce6218ea2591488eb8e78e60e80ca00e0ed0532448c983f00016015d05324a8e96214300ce8ea6615722530448e858a0ca1c10280e800e22216b09083f8400001cb16013407b05304f14a42b0188a410624400016013408f08d07b,
0x104f64b12803901523712c0001ef19415507b04f01d16e16c03e0342542240001981711330ad03260221925503e2540448ed16f01d16b2221c002883f0001601551340ef0ad08d07b04f6020322554aa4ac2381c002883f0001961711601550ef,
0x11fd4fb3184fc25d1b50408f20b403623e25003d88100017d16d16015d15714314113607d03302219719206a81304900223c06e03a6d963317406f25b1f224123e25003d88100017c16d16015d15713607d0318ed2530001961601550ef08d07b,
0x104f23f6dd03c0493ea23c06e03a63306f1f204053710c8f308f6a40214f416801d16f0348ef8ee1460180cc24b00b57824123e1860cb0bb18d22412901512e0448f11480e98f00ec8ec0ed0538c924488183f0001cc16015d07b03f03a47d23c,
0x116801d16c0341860532448c90ec8ec12e22414614900019819516015d1571330c309008d03323f6dd03c0493ea23c06e03a63306f1f224123e88100017c16015714313607d03305c25614a65d0180e81c002814883f0002271cc1930ef08f062,
0x107b03e25621905c03228d21e5ff1c00280e983f00022317316008d0548ee8f71468f50111011520190d08f412901512e0448f118d1480bb10614d0e98f00ec8ec0ed0538c92440001cc16015d07b8f30b910c0095375300408f608f6a40214f4,
0x10b803d24b5780cd8fa8ec88183f00019517d16015d13613307d07b8f36a418a4f48f70b803d62f25803404d01d8ee16f14914603e01825514a8f912901525422412e0448f11c00280e98f00ec8ec0ed0538c92448f888184083f00016015d08d,
0x10a907b03a47d23c1fd4fb3184fc25d1b52500360b60090b803d88100018016d16515d1571410314206a20f422412901512e00019819317e1430c10ab07b66953710c8f30401860ec18c04d25a8f60b600956a8f84210e90ed0532448c9129015,
0x18ec0ed0532448c983f88100019816015d07b23f2d403c0493ea23c06e06a03a4706da0408fd42216a14601d24123e12901512e8fc0b60090b803d56a24b4210e918c04d25a5780cd8f81458fa8f00ec8ec0ed0538c924488183f00019816015d,
0x12448c90ec1c00280e98ec88183f00016015d07b23f2d403c0493ea23c06e06a41946b24123e88100017c1701601431410c507b0338fb0344ac16b16e8fe8fc22412e1c00288f00ec14518c04d25a0b60090b803d56a24b5788f84210cd8fa0e9,
0x18f925404416e25525223e0ed0532440e98ec12d06e03a23a0494f91278c924112a90188183f00017d17016015d1438fd47b0409003271b003642216a46616e2554aa4ac2532380448ff0b60090b856a03d24b4215780cd8fa8f88f023e0ed053,
0x10696564c32541708f914a0180cd71c57814918e25a1c00280e983f0001ce1c918016f1601590c30bd05423f6dd03c3ea06f06e03a23a8810001b217c16515914303323f2d403c06a3ea4700408fd0b842256a03d16a24b01d4215781451480cd,
0x190700019518017b16f1591551431290db0bd0bb0b10ad06900b53766916b1680001951801551430bb0aa06914a8f90181701460001600ae08d05453735122265665e25421b03e16f01d1280200001c919518016f1591551290bd0bb0ad0a908d,
0x10cd23e1860ed0532440e90ec8ec12d23a0494f91279018c924190983f00018016015d14308e4228fd56a24b4215781480cd90616a23e0ed0532440e98ec23a0494f91279018c924183f00018016015d0ae34f3316560ba25490503e14516f01d,
0x11ad9089059072e41b110c03690b90a9094fb25d04090323e1860532440ec1c00280e98ec12d06e03a23a0494f91278c924112a90190283f00017d16015d1430330b30093e90b48810001d51801431400338fd10c56a90724b01d421578145148,
0x101801d14931690604d0cd25857862f24b03d0b80bb1c00280e983f84088100017d1601590c50bd07d05403416901d02131618e90604d0cd25857818962f24b03603d0b50b80bb90c1c00280e98ec83f84088100017d16015d1430263311720ba,
0x125a04d5781480cd83f0001c908e0540402d03170fe03422212c65e21b90f16c16f01d3161c00280e983f0001c917d1601591410c50bd0ad08d07d05425503e8f900017317116008d0540404c490412c21965e03225421e8f95ff14a16916c16f,
0x108d07d05465e22221b03490f16c16f1c00280e983f0001601370bd0ac08d07d05421990503204021b10e90f01216f10c01d9103169069110ba00990e18b10d0b690d0ec1c00280e98ec12a12d1280201279011860532448c983f00017d16015d,
0x19111450cd91408700f0fe6570101f20f94df1b40f49121f106e03a23a0491284f902012a1270f79018ec1860532442418c988183f00016015d62f03d2580b83164f418b66a16b16e16801d9139061c00280e984088183f00017e1601571370bd,
0x184388100017c15d15914303300b1fd02d3185341b524203b9150360b60090b803d84388100018016d15d1410310442226a24fa1ef00508702c66900f1f310f0f40f712d0f20fb00017e1430c10ab07c06060b2fc6a265c25003d24b18c0ba578,
0x105d0546312f806b02d91853b06f8c910724203b91584388100017c15d1591430bd0334fa16b00501d08a16a01266942210c91711014814518c0b60090b803d24b5780cd0ba91188183f00018015d08e05d05905402d2f853b3ea10724203b915,
0x10f688183f00017e0bd08e07b07a0541fd05d02d1b62f857163123a06c03a06b1f14df02c0f90109161f304091b91a12a0f78c910703b91514518c2500b60090b803d24b5780cd0ba91184388183f00015d0bd08e07c0549190f500018015d08e,
0x11f200017c15d1431360bd07d03391a6da0409174bb42216d16a1460b60090b803d8810001cb17d16d15d1330bd0ae07b05b0314bb69216d14c46666116e2552536560446698fc10f14814518c1c00280e90b60090b803d24b5780cd0ba91112c,
0x188183f00015d0bd08e07d05465616e22401d03491e1481450ba91124b5780cd1c00280e90f691d01591c92083f00015d1330bd08e07d05404091b91f0fd0b60090b803d24b5780cd0ba91191d01591c88183f00015d1360bd08e07d05463391a,
0x110724203b9150ec18c2500b60090b803d24b5780cd0ba91184388183f00015d0bd08e05465591b1f424203b91512c2e99220ec00018015d0bd08e0542d891a04091742216a01d16b92191d12c0151481450b60090b803d24b5780cd0ba91191c,
0x18c988183f84300019715d08e0543271b016a03646653516e2552534ab0448fc14b14512718121e0324f81c002883f0001f119317e1430ef0c10be08e06204f0311fd02d05d2f81b656f57160604092391a6ce18312c0202e912812e12b9228c9,
0x16da04091742216a1460b60090b803d8810001cb19817d16d15d1570ae03106e9184192d804016a91746653516e2552534ab04414b92560d21e0324f81c002823f03b9158f01870ec1279240b60090b803d24b5780c900b0cb0cd18c0ba9110e9,
0x108e07b05306e91803a6331f204091b0fd03416b01d92722412e92692560d21e23a0328f00494f81871841279240b60090b803d1c00c924b18c0ba02800b5789110ec0e90cb8c923f24203b9150cd14814584388183f00015d08e05406e91803a,
0x10360211b008e53f50304092a3398810001ee1cb1b519719317d1791571551531431381330c107b03105127b1965732fd48f17425b8818430001ee1cb1b519719317c17915515313805f03166157246021a57723922484083f0001ef19819312b,
0x11b219317d15314308e07b05327b0515731962fd17425b42e04056388f18e88404d23a33916b8818430001ee1cb1c91b51b219717d1791531380ab0aa07b03f03171c18a8840360ba0b40001791430aa03f03224a03d03f0b925800904d0b518e,
0x10001ee1cb1b519717c17915a15305f03101512b2fb03a2eb19605127b5732fd17406f25b1f204053f1b00360b50090b903d24a03f25892d92c33946016b66157225304492914814558a0cd23a1c10280e800e0ed88184384083f0001ef1ee1b5,
0x11ee1b51b217d15314308e07b05324a03d03f53e2580b518e92d0360215751b008e33c53f5031f404092f92c1682220f803a12b01512c23a8810001ee1cb1b51b219719417d1791531430ab0aa07b03f05127b1965732eb2fd17406f25b881843,
0x103266157284000017112b0a908e51103c2ff2fd23f03b9151810531878c925b0001d71cb19717d17c15d1410be0a908f05f0b403692f63f0401f40fd33c03457516d01d93003a0f812b2390158f022212c92e14814558a0cd23a0ed83f0001ef,
0x104003a42d1f40fd12b33c03433901557522212c04425393316d01d14814558a0cd12718123a04918424203b9151c10280e800e0ed0531878c992883f00019717d15d0be0a908e1b83011ae6458b60ba1b317463f0001e31d817c1651370a905d,
0x103404f5113019362461ae03c0252fd17425b1b304050308e33902116b16893523f14558a0cd23a18b1b29310538c904918418718112792824203b91583f00019717d15d0be08e8a81b827e00022e1791650d90c40af92f93451125b2e5196190,
0x11551531380aa03f28d05c60d1500ff23f03b91584300022515d0926614605721c123721a0280395010e80eb22423984083f0001f11980bd08e0528f09292399371c10280e800e0ed0531871278c992883f00017d15d0be08e19642e05156327b,
0x10280e800e50293a14b0cd8c992883f00017d15d08e92b92c2fc18616816b0001ee1cb1b519719317d1791571551531431380aa03f30104f1ae27b0250511b219692c8dd48f92a2fd17425b1b333916b2fc18600022d1ee1cb1b519719317c179,
0x124a8e303f2588c20cd14800019717e17916513813308e08b07b08a56301218b10d0001441380ab06993693b2fd1741b304050308e02118b93c4601293398f001512818216b1682fc02093321a93950193824203b91514858a0eb1860530ee1c1,
0x11860530ee00e50293a14b8c91472580b20b80090ba94158a9280cd14883f0001ca19719315d08e03f25824a04d03d0bc0b98810001cb1790361970516f027924691518605307025c93d8f00ee00e50293a14b0cd8c99280001d615d15508e07b,
0x10ba14724203b9151b425c93d94158a1482fc0eb1860530ee00e50293a14b0cd9288c988183f0001ca19715d08e04919218402202019718205194027904f17954224719093e8e346016b93325304424203b9151451c10280e810f25c93d2fc0eb,
0x10b20099410001ef1cb1b519719417e1791410bb0ab07b04f03156208a03401293e10d0001441330ab06905f0570251b21b054251017908e04f02127954005119702223a1920491840202fd2471901828e33398f022294203d0b80b200925818c,
0x114b8c910f25c93d94158a9280cd14883f00019715d08e5903392229465634ca0b414510f00019717e12b0c508e07b03246093325304400019719313712b08e27904f2470511970221901798bb5429441920491840201823398f02220f410f25c,
0x19292371270399392399481c10280e80ee0eb00e50293a92814b0cd8c983f00015d08e04919218402202019718205194027904f1792471905428c293e9469450b242200994718e04d9432fc24203b9151450eb1860530ee1c10280e800e50293a,
0x10ea8c924203b91594922423925412601512e88183f84000019819315d15212b07b27b05130219619046117425b8430001b519317c16e15507b05703105127919704f0221792471905428e125c18b0b20099410001cb17e17917516b0c70c6031,
0x101931415205c24203b91594993a00022522319816f15d12b0bd07b1970516f019518f94a25c07004094b8880880b500500908f03d94102124a25909016918c0ba6214308ef01d8840ce1460ca01800e4ce1c40e905802846021d1c021a032216,
0x123903416b2248810001cd19819517d15d1431290bd0bb0aa09105103150200e0d30e903f62f25804d0bb0090b924b8400001f11cd16e12909105103124b03d5000b818b4f48c994901d14616f88183d00017215d1440bd0900cb89614e3eb4bc,
0x10b80bb8810001f11cd1290910510340b591f0365300b49506a494e03416b01d14914601814a94d93a25616f21965e0322382171810eb03994c12644f01524203b91594912e22423900019819315d12b07b10c90791704091f0b803d94f8c912e,
0x11fd02d05d2f81b663157006b4df23a06c1ef6a404095325003d94f10703b91512a16809191f9528c912e12703416b2248438810001cd19815d1431290aa09107c05103108a00501266910c91711000018016d15d1430c103101b94f0ba03d04d,
0x114a01895593a25621965e0322170eb8c924203b91594912e12795100019819315d15412b06e5714df04011023a1ef6595300b195491f95209103416b01d94e1491468c910703b91512e22412712a16f93a25684300019817215d12909007c051,
0x18880b50090f394102167c24a25909016918c0ba4306218ef01d8840ce1460ca01800e4ce1c40e925505802803e46021d1c021a0322160ea03995612a0f79518c991594922423925483f84000019819315d12b00e5020cb0d03eb01931415205c,
0x15309580910346a44f416b16844f01d95516f03e25595205c14914614c8c924294912e2242392540e81c00281c128c0580ff60d21e95723f03b91584384083f00019819315d09006e91803a6331f200017c15d15714313607d03349f94a25c040,
0x110703b91584300022e1d715d42150241814e0d01c103e01957225715223825383e8400002281f119609108c00e50249614e0d01524cf05c14a0189590ff28c0e860d05802821e1c19578c923f03b91594984384083f00019819315d94f953040,
0x104924203b91512b01512d88184300022d1b119617b15d0c30bd0a90790330b62f900905d1ad0b11b688100022d0e003334b4c40bb31195c31025b23f03b91522304495a1440189498810001ed19317c15d0c30bf08f0792462f804f02d27e1fd,
0x114414718705360a1ef03a23b04918324212b0151264e221e05828c15105c95b8c914a10703b9152380cc12d04495a84383f84000022e19317b15d0c309108c0054fa3500fc31801008f18b6553481f41b51100f504057195e8c91070f803a23b,
0x118904002147b34b0b50bb95f96014418705360a03a23b04918324212b0151264e221e05828c15105c95b8c914a10703b9152380cc01894912d04495a84383f84000019317b15d0c309108f16a3523480404df06b67a10317802d95c1b81fd949,
0x115d09108f3271ad21957103e04017047b01d34b18a16918d96125314418705360a03a23b04918324212b0151264e221e05828c15105c95b8c914a10703b9152380cc01894912d04495a84383f84000019317b15d09108f0251b21ad0365711b4,
0x191a0b803d24b03f0d350248023b1840530491861838c924203b91594988100017c17515d1530bf0bc0aa0912ff18a18d95d9620f801512660a4e04e221e05828c15105c95b14a1440cc0188c910703b91594912d23822304495a83f840000193,
0x188100019317c16f15d0bf09105102096418296696516e25801d04d16918d8c923804495a14614996300019317c15d0c40910510e902800e1c00ea4ac03923883f00019616f1550511c04ab0280e900e0ed05318783f0001f119716f0be0514f4,
0x15020ed00e1c40e90281c003221e05828c05c2192559688c923f03b91504495a14c14996325b96788183f84000019317c15d0bf09105103f24b25803d04d0b80bb3110d395c50231000e1860ec0209669658c923f03b91504495a14996325b967,
0x10bd0910794df06b04067a35210317802d95c1b81fd8c99496ce24203b91584300022e1c91b119717b15d1030c30bd0ad09107903221e1c005802828c0e905c00e2552160ea96603923884083f00022719615505104d0bb25831103f95c0d3310,
0x11076ce24203b9158430001ca1b119717b15d15b0e30df0bd0790054fa3506553181f41b51100f50400925714f446016b95e95f96b18d0bb04d8c91079492531461499631ef03a12b01512d04495a6ce24203b9158818430001c91b119317b15d,
0x106b67a34f10317802d95c1fd95e96d0b30090b803d24b03f2580ba96c12b6ce0151831264e21870d30d00535020ed0c996900e1822180ec96a14c9638c910724203b91512d23804495a84388183f00019315d09105134f0711720400265718c9,
0x11501831fd02d1030116ce18724212b0f80151264e214e4e121e60d0ff23f10703b9152380cf12d88184383f0001c919617b15d09203396d0b395e0090b803d24b03f0d300b0ce0182580ba14794988100022d1ca1b119717b15d15b0bd07903d,
0x131331618e04d0bb97096f8c99491501831fd02d1030116ce18724212b0151264e214e4e121e60d0ff23f10703b9152380cf12d04495a84383f00019317b15d0920053504fa18d0fc04d31801018e08f18b6553131f41b51100f504057195e8c9,
0x110723f24203b91594912d23822304495a88184383f00019315d0922d04f418b18a91a31123f03b91594922388100022d1ed19617c15d1590bf0bd05f0332d031618e04d0b50bb0001c917c13508d05f0341b20252e01ad0b15711b410f0f4040,
0x10001ee1cb1b519719317c17909003104918423a02003a12812b0152fb92f1861f20001ee1cb1b519717c17915307b05f03100b0d30ce03f01824b25814703d9720b89739710f86ce0151fd12602d4e24e021e10318714e60d0114e114d0ff0cf,
0x119518f94a04016918b88801d7040904603390fe0f812d2530441460b553e03d24a4301499760ba8842596215020ca0ce1c40280e80530ee96e8c996397495a24203b91583f88100019315d0602c67040f146000f0fe0f29750f312d238253044,
0x183f00019315d02018418204944f23a0001b51931580bb07b18202044018419704905119219518f94a25c07024203b91512d04495a4301860530ee25924a6215028c90ce0ba8841c40280e80ca96e96397483f00019317e15d0c61840492e8192,
0x103a27923b04f0491795415422471900929448e246016b16970402197825c10f0f40700408899799779760b566353e25118c0ba03d94188424a2591c41864306210280535020e80ee0ca1490ce96e96397425323812d04495a8c924203b915881,
0x105318602018404924203b9151288c90001cb1b117f15d09007e03c24763195c60696f04091a0b60090b803d24b03f0d300b8c923f12c97a12e02018412806c03a23b04924203b91512b0ba18c2588810001ca1b117f15d07e04103d1972c8051,
0x16d11ad0b15711b48c910725297a18404924203b9158430002261cb1b117e15d15b08f15201905c93a00022522315d09303c24763195c60695e04096d91a0b30b60099522174800c90cf97b18c0ba04d1490ce23f12c97a12e06c03a23b12b0ee,
0x101894912c97a0001cb18015d1590ad08f05f10d91a0124c410e04097e08b00508d09202103416916c01d17003e25697d34b14a14401897c94912c22225297a12b12e23b14e05318602018404924203b9151288c90001cb1b117f15d07e1b2025,
0x197f14e05318602023b1840498c924203b91594912c22225297a0f81280001cb1b115d07e42218b91795324b98125818c04d6591490ce22297a14e0538c91100001ed1cb18015d09001b31a57800b0d303f83f0001ed17917509304131734b144,
0x124258a1448ac1921840fd33b03416d8c042b14a0ca96525212e0ec10060a0cc21803923718110703b9150531870201831288c904d1470189492220f823a98301512c97a83f0001cb17d15d08f07b25603e97d17014a9800189824fa6551f40f5,
0x115d07b9454220b451098409103416f16d8908c010042b04d34b60a14a1471440cc01810724203b9159492222180ed05318758a0ec0391812370ca96502018398312825212e01512c97a8c983f0001cb15d08f07b93293419663f2fd97542d040,
0x11868c925212e12801512c97a25998683f0001ee15d07b04116902194594a0408890b500997524a18c0ba4306218840ce98594158a0ed0ec0e80ca05303996518718102023a1921839838c924203b9152372520f812e12801512c97a83f0001cb,
0x10201281ef06c03a6ce24203b91512b01512c97a84300017e15d0bd07b02d2f81fd63195e6065711890400369178c910712e18302012806c03a12b0150b991a0b60096ce12c97a24203b9150bb98684300015d1410bd07b0310e89656210200ed,
0x10f524203b91512c22297a00018015d0bd0900320261ad1722e435204010c98891a0b30b600994912e0150bb18d9861466ce12c97a24203b9159891870539870ce8c90001c915d09007b03103c24763195c06b95e4df5718c910723f0bb986183,
0x10b64fa98a00965598b1f40f504098c9891870539870ce8c924203b91512c22297a0bb98600015d09007b1b151d0254f494e1b218b91a1b394912b0f80150bb9866ce1870539870ce8c912c97a24203b91500017c15d09007b4fa6556591f4110,
0x112801512c97a0bb98614414a01898d94900015d0bd07b98810c0b401235008a0054fa6551f41100f524203b91518d98609203416c01d17003e25697d14e05318602012801512c8c914a25214401898d94922297a00018015d0bd07b95318c0b9,
0x160a23a1922180ec0ca05304903996518718418198f14a1440cc01898d18d0bb98612812e0f80158c910724203b91594912c22223725297a83f00015d07b10c51d01218b10d91a10e04098e25697d14e0531869896ce0208c924203b91512b0f8,
0x150125621a03e17001d14a16c0180346592cc08b10c0120094f418b10d0b691a8c994922225297a12712a99010e83f00017c15d03393400951155425b2e519619004042d51018933b0fd09102103416a8b001d25725316f05c88d8ac15110042b,
0x114e99200017c15d0c50a917001d4ce16c0580343eb2cc14a14401814918e0cb95200e2170eb0391820200ed1864e10538c910724203b91594922223797a12799010e0b524b03d0b89918408810001ef17c15d00e50249614e0d015297d05c93a,
0x103f25804d18e99414e0ee99224b03d0b80bb99194983f88100017c15d00e5780ed0d398103f0ce25801831614499394924b03d0b89910ee14e99283f88100017c15d0c503e17025601d97d16c14a0340182cc70494922225297a10e0bb0b5991,
0x11868c912712a99018c04d0bb83f0001ee1e61cd1b115d0ad03400508d4fa34e0f24a60101ef0f94df12c22297a0f712a99018b08f00017e15d0c600b23a03a57006e06b8c910703b91512712a99084300017e15d0df00c00e0ed5789810d3333,
0x10bb24b03d0b883f8810001e61cd1b115d03414e31a05399800b5780d333303f24b25803d04d0b80bb95e05195c19524702203c60763123a06c03a99606e06b99718e16a8c923f03b91594912712a99025c83f88100017e15d0c650195245d14d,
0x118924b03603d0b50b80bb95e95c24705103c19563102206b6074df23a06c1ef8c923f24203b91594923725297a12712a99025c9990b11b20251ad1b483f84388100017e15d1580e014e31a05300b5789980d314603f33301825814704d8c9949,
0x125621a14a03e01817035301d18c16816c6690340050fe0870104fa00f0f96574df1f106e03a99b1b20251ad8c994922225297a0f712712a9909950f410f1b499983f00017e15d0e000e0eb5025780390d023997d93a4d614a6d101814999a021,
0x103f91618c65c65935325001803d0cc24b00b5780cb00e0eb0391820200ed18605314e0d08c99492371271b499916c0340fe08c00508700f0f44fa0f20100f94df99699c12a0f799022297a88183f00017e15d09400e0cb5023ec0d093a50197d,
0x10c98ef00b5000ce1468c922297a12799099999d58a99e83d83f00017e15d09003f91618c65c65935325001803d0cc24b00b5780cb9491b499916c0340fe08c00508700f0f44fa0f20100f94df99699c12a0f799022297a88183f00017e15d054,
0x118c01d99f3531460189a000516c0870344fa00f0fe0f20100f94df99699c99910f0f494922297a0f712a99088100017e15d03e25617097d01d14a14425216c0340fe0100f94df99699c12a0f799022297a99d00017e15d08c2fc0eb18600e31a,
0x10bb25800903f0b924b95318b9a21496591104fa0f50409a19950f799022297a16801d14600017715d0ab09024b91703f18a2580213536591104fa0f50409a19950f799022297a16801d14600017715d0c50ab09003d0b824b4f403f6690d3258,
0x191718b10c02101235008d08a00509203416916c9a39a46591491101b54fa0f50409a19950f799022297a88100015d0900390eb18200e0200e91860c902898200b1c32590d32371274fa0f50409a19950f799022297a0ce83f00017815d09004d,
0x101d9a614a1440189a512799025297a9498c983f00015d0b99530090b40bb35008d18b9800054c30fe09225417003403e16916c16f12c25212a1104fa0f50409a19950f799022297a14414714a0189a594900015d0ac04d0bb25831803f25124b,
0x105f03d01919345304904f89d8dd1f902d24810458b01160c28d15224b2510fd2239a89ab8439a79a90002281e51c917d16e15913608f2409a70001b22439a70001ee1059a700006223d9a700016400e0cb5023ec0d097d93a50125621a03e170,
0x147b0204781804e003921723903204421e21925205803e28c1512569ab83f8400002261951801731590c50a903d4e04782170322d221e21925205803e28c15125605c9ac1f002c0f40f95620101f425d0fd83f8400002231c918017316e13608f,
0x102006918519412600204933901506d23b12a9af0f89ad0340718439a89aa9ab0002231c918017316e1371330c50a908f03d01919158b57460c9ac28d05c9ae1f425d2239a78439ab0002231c918017316e1591360c50a908f03d23c04903a184,
0x18dd1f902d1911fa07125d9ab84300022d18016815925382103e21621951e21d7e505810a01110302d1fa03c19002256b06918519400204906d23b12a83f8409a98439a89ab00022319317315a08d00b10302d8961fa14f0ef03c053190187022,
0x105c28d21e60c1009ab83f8430002231c91801731590c50a906403d18404902023c12603a4e03133482389ae05c28d21e60c10058b9b29b12229b02510710cc14414714a0189ab83f8439a700018017316e1370c508f08d01919304902282d41a,
0x123c9b51f902d1040119b40711f425d8439a90002231c918017717316d1591370c50a908d03d03312c44c6550f77264c83424864531931840491761f425d9a89ab0001b518017716d13710d0a908d03318404902023c12603a4e03133482389ae,
0x19a78430001801730ae0a908d08c0f957502c9b11f012a0711f400022318017315a13708d0f957502c9b11f012a9b69b308d02117016d16a01d14a1471440cc01825918d1480bb0711f40001cc1800ab08f4c827a31927c05112941a19503a82d,
0x121857656b5750f918502c0491f023b12a83f9ab00015a13712910708e05319304902282d41a17701e1720261b89b207117625d19158b1f902d1040119ab8439a99a70001801590df0639b624a0b803d2519b258b9b49b816a16d0cc14714a881,
0x125102d1710b19b22481011049ba58b0110cd14b9a99aa83f8818439a70001cb18015908e0635731710b19ba9bb1f902d24810458b01121d60c05828d05c91114b9b925a04d14a1471f416d8818439a79a98400001cb1801730ae0a908c946239,
0x19a90001cb1801730ae0a908f4fc27c0b605d00925042295203d0ba25a24b9119810ee31a0d205300b14f0d101915021a05c9331fd28d21e02d60c1031000cd14b8819aa8430001cb1800c50a908e0642444680530ef52358a1c424a57303d1f9,
0x19aa8430001cb1801730ae08f48056b0c957505300b0f91850ef0cb02c0499bb1f023b12a0cd9aa9ab00015a13712910708e4800c905300b56b0ef0cb5759bb0f918521d02c0490581f023b12a10a9bd0119be0cd0189bc1f416a16d9aa9ab840,
0x11031001101b50cd14b8819aa84300018016f1290c108e06401b4fc27c0b605d00925095203d0ba25a24b9119810ee31a0d205300b15014f0d105c4bc1fd28d21e02d60c1031009bd9c021a18a14b0cd03e02101816e1681449bf16d16a1f4881,
0x115a13301b50306c2240029c006d12a9bd9c221a03e01816b16e16814401d9c10711f49b70001801730ab08f01b00566935010c18a4fc31827c0b605d00925095203d0ba25a24b9119810ee31a0d205300b15014f0d105c4bc1fd28d21e02d60c,
0x101871c16b16e1681441f49b709108e08700f0889c50f583f9ab8430001801590ab0aa08f31a0e900b0280d11c04bc9c21009bd9c414b0cd01816b16e16814401d25417021b9c39b79aa83f0001800ab08f01b06c00250306d12a071000197180,
0x10210189c671c16b16e16814401d9c708700f08808e0919c59b70710f59ab84383f9a80001800ab08f9c11700001cb1800ae08f1c002865e1841c412b04925394103a66204400910a21e12912612c0b560c1062243198889bd14b0ba0344fa021,
0x12529b103e21b88d10101110302d1fa03c19002206919400204906d23b07116f14414a0181459c89a98439a89ab00018015a08f10367a02d4ab1c00cf1fa0ef02800b03c58a1c40d41909410220090691940b50020492248880cd06d23b0ba034,
0x11c91801590c50a906403d1840200494e023c23803a04412912612c4c325421e9b460c1009ca25a04d34b9c70cc14414714a0181459c89c99ab83f8430001cb18008f1f957302d1710b12481049ba58b0118818439a79a90001cb180179159063,
0x19cd83f00019317115912b1070bd09305b03d4fa31922212c00019415910705901c0f80100153191260204e023812d83f00019615912b1070bd09305b03d1840200494e023c23803a04412912612c4c32541709b410021e60c9ab83f843000223,
0x19d09ce0f000f08800535031808f18b9cc1fd21e02d60c1031000f51101b51f48818430002231c91801711590c30a906403d0330f801001531912903a23c0491841279cf9ab00019317115912b10709305b03d1800200394e021765e23912e044,
0x11657e544f57633c23812d0108b00fe0f103400f09008788878525203603e1b10b621d21b21802500925105888d1ad0b19b210a1019ba58b0119d12590bb9cb9c914a1471440cc01814516916c16f9c81f41b50f583f8409a78439a900018008f,
0x116d16b31888100022d1431400dd0330499ab0001b51b32d69ab00019317d1411050c90c50be0a900902883f0000ef0ed0539aa0001f11ef4689a90001f115f09504f03f02d84300010d10b0119a900006506305884000020f20d03c9a8000167,
0x117a0916349a900022420f0933028430001d916e1650af0312fa88100022d1d717c1430333118819aa00022d19617c16715f0c30bf0334719a99a80001cb1b519316d14113710d0c50bb0a909504f03f03101b31a9aa00009305303e03d881000,
0x10001551531290535749ab00017e1591070cb6799ab00010d0cb0c00bd0910636079ab00016715f0ca58f84000022609506367a9ab0001f110d0cb0bd09106358b8439a700016706360d8439a900020f16715f60c84300020f06466883f0001f2,
0x100022817112b6359a80002251f117c16d10d0ef0aa09509208f4e083f00015312b0c009303d5738438810001d91cb1791650af0316369a800022b17c14110d03262183f0001770ed04f04157883f00017905403f58a83f00017a05303f57683f,
0x110709507c0636098439aa9ab83f00017e15f15312b0df0bb09306503d58988184300017d1781651370cb05d0075718439ab0001f117e15f15b0df0bd0655708439ab0001f117e15f0df0cb0bd0655878430001cb17c16e16816513705d572840,
0x117b15f1591370c90a905d6e79a900022520f0930916be83f9a78439a900022517f1701651550ef0bf08f0790636bd9a99a784300022519317f1771651550ef0bf0a908f07c0790636bb8430001d91ce1cb1771651430db0316b49aa00022b17e,
0x100022b1d917f17d1771651370a908f08d07c89c9a80001c919517c17916515909508f06305d89b9a80001c919517c15910d09508f06305d0328869a800022717c17917110d08b03f0327869ab00017e13f1360cb0c50797579a900020f1cc17e,
0x100022519317d1551370ef0a908f07c07906305d5239d79e21480cd9f1a0563f8b012d2410159db1281881859fe16e1c39d91012489e71f91fc9d61049d51740409d200022517d1731701550ef08f07906305d9819aa0001791750930418b39ab,
0x18980d400b0cd018144a0801522412e044966a070e89d91012489e71f99d61049d51740409d200022519317d1731591550ef08f07906305d03d52342c9e21480cd9f19eb188a0563f9fd1c39d91011912489e71f91fc9d61049d51740409d2127,
0x12c6a0a9eb1880201840889db00f23c0fe0f203a2fb1291261c39d91011912489e71f91fc9d61049d50f31f217400022519317c1731590ef08f07a06305d1489f67b19f41f99d60f31500002251f117c17316813710d0ef0aa09509208f05da04,
0x1253a0b03e1041919e79e91019d50409d200019317d17316f1590ef08f06305d9d80ef14e00e0190c90cfa09a0b0fa02c1f20409ec1911019e79d528c0e89e59d49d921e21b2181c19d200019315912c10708f9df5230cd18d7676409e29f163f,
0x124819110a1011049e79d59d2a0c00019315910708f063a029f29ee1480ec0d001896a2539e314a04405c254257a0d0e89d910a2489e79e91011f99d61049d51740409d200019317d16f1590ef08f06305d67d9e80c90cf127a0901523912e044,
0x119619317c15910708f03d9e016997201d1471440181061fa1fd9d610322300019617c0bf0ad08f08d06405f0d14bc00b14b0cd00016f12b08e06403d9f19f218a18d71c88d253a048981c4a0e0fa02c2191741f203204021d1fc1f99ec9d49d6,
0x115910708f9f34782170320152190f603e9d025605c14a018a1325412e044a12a0c10028d9e5a0f00019317c15910708f03d25505ca1014b28d9e500012b08e06403d16ea10933a1116d0f80340150fc0f69d09f322325323812da0c100a0f000,
0x1a159d200019315910708f05d25065c9dd6a224b18c0ba9ef9119de946a131450cd1001b400019317e15713712b08e0640190b69e10099521c00e825a0ba9d9a069110ef0e90cb0189de0d20cf0cca141001fd2479d31fa9d6103a0f00019317c,
0x105c9d014a0cc018a1642022404496a0ee9d81881820201263190f70f9a171849db1ef19402c9ec1f30f4040a1528d9e5100a0fa0c9d200019315910708f25605c9d014a0cc018a160fe0100f008700f657a0c10028d9e5a0f0f41ef02c1f3040,
0x14ca08d56116a04401d25316f1441470001d91931721650db08c07906905f0579f34782170322192e06d104d0bb95e0b11b23124c21950222479ea9d305c1fd1fa28d21e9d69e51061030cc14414714a0f410f00019317e0cb09308f08c064256,
0x11011049e79d5a1906b4df25c1b410f0f49d20fb1ef12903a1f1a1814414714a00019317e15909308f08c9fc04d944169a0049f1441470f410f1b425c0fc01000020f1d917e17b17716515f1591370c90c808c05f05d0318b70bc25a04d18d021,
0x108d0790079f9a050f701512e8b00449d21441912481f91fc25705c9e91019d51039d61fa14a01800019519317d16808f08d0790078b6a1b0b46b98b004402212d0f724119344f9db1851c39fe9d92181c103e9f5a1a25705c1f99e99d624810a,
0x108f08d51d18a16a9e0a119729f322323812d1f10fb0cc14414710621e1fd9d610325605c28d9e59e714a01800019617c16710809308f08d9fe2181c112803e9f501525312da1d25705c9e91019d51f91039d61fa9d214a01800019317d16808f,
0x108f08e0790b60099e19521c00e825a0ba9d99ef9110ef0e99de0cfa131fd21e9d62479e51039d39e70cd00017c16709308e9f347821765e12701512e044a1f25605c28d21e9e59e7a1e040a1c14a0cc0189d206c12903a1f1a18000193159093,
0x11c10001cb19317913f12c12907906905f0570531280159fe0f72181c12c703e9f556310d6384ca01271c10c18a18e9f10b404d9f28980d425700b05c0cf9e301910a1019d51fc1f91039d62481faa2117410e9d20cd14814b14500017c159093,
0x11f1a1800019315909308f0b50090365909440905610442539f5a238b79410d40cb00b05c21d0cf9e39d401910a1019d51f91039d62481fa0cd14814b1450f410f1b400019317e16809308e07905f18e4ca04d56125804403f2381c39ed9d9218,
0x11ef19317e17908f08e07906305f93f1478a48c212d9460441010ef9d81f99d61049d50001ef19719317e17912b08f08e0639dd24b0b89ef95e9de312195a131fd02221e9d62471909e51039d39e7a2406b4df040a220cda209d20fb1ef12903a,
0x18dc4ca10c18a18e9f10b404d9f289817410e040a271451489d21012489e70ef9d81f91fc9d61049d50001ef19317908f08e07906305f0b5009036590944090561a26a238b71b410f0f42489e70ef9d81f99d610421d9d410a9d5145941148000,
0x12481911fa9d312c22225214414714a1b400019417e16508c9fe1c103e2399f5257044a1a05c8be1b410f0f414aa1e018a281f99ee9d61880ef2481049d89e79d515114e0d0100a2512906c03a0fb1f1a189d200019315908f0f763f8a456371c,
0x101d17003e25605c28d9e61fd1fa9d624723e1901f9a2a07012c222252a2914414a00017e15908f08c0bb6d195e0b11b23124c200022d2261e11d717e16f08f8b70bc25a04d18d021189a0103416a8b001d25316f03e25705c9e91019d51039d6,
0x1040a2c14a1471440189d2222252a2900015908f08d10c2d001218b10d9e19720fe03416c01d17003e25605c28d9e61fd1fa9d624723e1f922225210e0002231c919417c1660a908d6cd0101840f906c9db4df00219406b022195a2b0fe03416c,
0x19d30001c91651430db08e03110c8dc18e9f10b404d9f28981fc1f99ee9d60ef2481049d89e79d514e100a2217410e12c222a290cd148145a2e00017c15908f24b767a03a049f90fd0348b025303e25705c9e91019d51039d61911fa9d3a2d06f,
0x100015908f1819e80390cf0ef0ec00b9ee0d4a311039d61911fa9d3237a290cda2e00016515908f17158e898941148248a309440f414510f5900fb9ec1919d3222a291b4040a2f9d2a2e00017916515908f17158e9f20bc9ee04d9110cd148248,
0x11009d510421e9e61fa9d61f923e00017a16608f06c66a00212b06b9f89f765c95e2509529dd1c01870ee25a24b18c0ba9d99d89ef9110e914f9de0cf4bca1321e1009e69d51fd1fa1049d623e1f9a321b4070040a2f14b0cda2e252222a299d2,
0x10409d212a06d1f01859db23ba331902471fa1fd1009d51049d61f90001c917d16608fa2d82114a0baa1f4f40186d902c9e1a211741f204f04027c31221605d95e0322500b81c09dd9d924b1c49d212a1f01852471fd1950221901949db23ba33,
0x108fa130d2018a0614a0d105c4bca2b3fa04d0bb95e1ad0b1312a3512a2471fd1950221901949db23ba331009d510421e28d9e61fa9d61f923ea340001c916608f1b10259da1b218b0209e11809728212d2a2d14a144a1f0fb01802ca211b31f2,
0x10b50b29d90400091c317494103f8980d400b0cf9e39ff9d212a1859db23ba332489e910121d9d410a9d51039d61fa9d3a370ba2580cd1481450181470001ca09308f9de0cba13a06018258147a36a3421e1009e69d51fa1049d623e1f9000166,
0x19d51039d61fa9d3a371459ee9110cd18e04d148a390001ef08f08e8e304024a17403f8988a48969ee0ef9d814ea381480cd0182581479d212aa332481019d51039d61fa9d3a370001ca08f9442220fb8219c021625393e0326ba8bb1c110f0f4,
0x19ee04d9111451480cd9d212a1859db23ba3310a9e91019d51039d61fa9d3a37a3900008f08e10c8dc9f10b49f217410e2481fc9d61fa9d30001cb17c1791651330c50ab10c8dc9f10b49f217410e0408a48c79d212a1859db23ba332481fc101,
0x11949db23ba339d200008f2530446ba2392189ed7e556b12a1859db23ba3310121d9d410a9d51039d61fa9d3a3714a018a3c00019308fa309445901b410f0f4040a3b22282125303e69712e0f801525712605c0ea0209e300e18714e0eea3a18e,
0x115005c9e91019d51039d61fa9d3a3fa41a3e000180165149a3e0001ce0cea3e000042146a3e0000ae14ca3e0002287679e29f99f163f0fd0348b017406f25304003ea2a252222a3d25705c14a144018a3c9e91019d51fc1039d62481fa9d3a37,
0x194123918c0ba24a2599ed88403f64b9e41880ef0d20c99d800b14e0d09e315021d05c9d49e910a1019d51fc1039d62481fa9d3a3ea41a3f0001658a123b41a9b225d0ef1882519dd24a1779f20ba88424825903f0d200b0d09e49d814e9e310a,
0x1100a4d0000949e6a47a4b00020f9d5a4a0000631fda4900022e1faa49000168104a490000669d6a4500010d247a440001d823ea44000160190a440000ca1f9a4400010c9fb0fb8e294416b1690217048bb8e110f0f4040a431740b50b29f2009,
0x100017e1290aca5112b03a23b18406c9db00219406b02219531221965c95e0322500b81c09dd9d924b1c4a0625818c0ba0701b4a46a4ca48a50a4fa410001ca17e16f01d65e16b22266aa50a4000017e16f1571431290c10bd07d21ea4e00012c,
0x1353a5321903218412b03a23b9db19406c00206b02219531295e0bb04da52070a40a3ea50a46a48a4ca4200017e1290fe0100346cd22212c65e16c16f18412b03a06c0020700f94df23b9db19406b02219531295e0bb04da52a50a46a48a4ca42,
0x11591070c605d08f35300516c08703400f9ce0fe6570106cd2221269d09fa0c99f01c021a217a540f91f14df03a23b18406c9db00219406b02225b19531295e2590bb04da520f4070a3ea50a4fa47a4aa41a46a4ca48a4200017ea5116818b01d,
0x100012a07c07910d0129e110e04008b3170050fe09203408d16c021316353a139de0e90bb18d04d258a061c4a4ca48a55a40a3ea42a41a4fa4da500001591330f00c50793500059dc9ce1b51106570409e108f18b0bb18da4ca55a480001cc194,
0x11260209f39de0e99d91c0217a40a4ca55a48a4fa50a41a42a4d00014312a0bd06902200219406d6553190711f4a460001800bd07905e0401f49e1a5618ba5722247812a0f79f39de0e92170bb04d258a061c49d91c0a55a4ca48a42a41a4fa50,
0x1258a061c49d91c0a55a3ea42a41a4fa50a4d00012a0bd01210e08b0406593150fc0f9a55a3ea400000c50a906b05f05c0323510051f04fa02c0fc0f9010a593509dc1f41b51100f50409e1a130bb18d04d258a062390390ea4cb1c40f8015a58,
0x19f30bb18d04d258a062390390ea4cb9de0e91c49d91c021715001914f9d8187a5ca44a4ca47a4ba48a4fa41a42a50a4d00017c12a1b10252d01b3040a59010a5b16c3530094f41b218b10d0b6a5a0f8015a58126020a139f39de0e92170bb04d,
0x19dc4fa3513194f416b1299d103a06d0021f41b51100f5071040a5d15006901902214f23c1949d89db187184a5c23918d0bb03904d0ea2584cba13a069de1c40e99d91c021a217a4ca40a4da55a4fa46a42a41a5000012aa2d0444f49e09e1a13,
0x10924fa03400013513305d0590191849db65623c31903a1ef02c2240fa0344fa09100566916b1680f51f4a6107110c35018a036110a60a5e00018014313f0aa0220691940029db06d23ba4600015a00b219a5f000170032a50a5e000127350005,
0x10b80bba4fa41a420000340150f812d0100440fc222a6331912903a23ca6425403e16c16f01da6235018a0360f51101f4a61071a60a4000018014313f0f801065e0fc222a636556561849db0f51f425403ea50a5ea600001b5180171135019005,
0x1040a55a6900017ba63a6731912903a23ca6435016c16f18d35304d0ba0b400918b0b6a68a611f41100f5071a3ea42a660001809dca651b5a66a4c00018014312765e0150f816f01001d0fc16b222a50a5ea4000013407905da0624b2589dd04d,
0x113303ea60a7400017308ba7300001c169a710000c416fa71000172012a6ba70000069009a66a6f00003101da40a6e0000ab10da6d00006c0b6a6d0000364f4a66a6da6c0000aa9e1a48a66a4ca6a000143a21a4ba4fa6a00008e10ea6a000068,
0x1182a7ca7d0009e0a66a4ba47a4ca75a6aa7b0000bf4aca60a5ea7b000155044a79a7a000195222a78000194254a77000198659a72a70a3ea76000
]

private theorem sym_edge_mem : (0, 42) ∈ E0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem proof_ok :
    (origClauses E0).length == 658 &&
    runWords 12 4095 64 stop proofWords (initDb (origClauses E0)) 658 false 0 0 = true := by
  decide +kernel

private theorem refute (f : ℕ → Fin 3)
    (hE : ∀ e ∈ E0, f e.1 ≠ f e.2)
    (ha : (f 0).val = 0) (hb : (f 42).val = 1) : False := by
  have hP := Bool.and_eq_true_iff.mp proof_ok
  have hLen : (origClauses E0).length = 658 := Nat.eq_of_beq_eq_true hP.1
  have hdb : ∀ i < 658, ClauseSat (asgn f) (dbGet (initDb (origClauses E0)) i) := by
    intro i hi
    have hicap : i < 2688 := by omega
    rw [initDb_get (origClauses E0) hicap]
    have hi' : i < (origClauses E0).length := hLen.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact orig_sat f E0 hE ha hb _ (List.getElem_mem hi')
  exact runWords_good (asgn f) 12 4095 64 (stop_good (asgn f)) proofWords
    (initDb (origClauses E0)) 658 false 0 0
    (initDb_ok (origClauses E0)) hdb (by simp) hP.2

end PEqualNP.Outside.L_lib_28027

theorem PEqualNP.Outside.L_lib_28027 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 11), (0, 42), (0, 81), (1, 33), (1, 57), (1, 63), (2, 3), (2, 27), (2, 38), (2, 90), (3, 6), (3, 18), (3, 26), (4, 14), (4, 17), (4, 32), (4, 51), (5, 26), (5, 30), (5, 70), (5, 71), (6, 11), (6, 81), (6, 94), (7, 30), (7, 42), (7, 70), (8, 37), (8, 53), (8, 60), (8, 76), (9, 54), (9, 55), (9, 79), (9, 86), (10, 13), (10, 23), (10, 24), (10, 62), (11, 50), (11, 93), (12, 27), (12, 38), (12, 40), (12, 86), (13, 39), (13, 56), (13, 82), (14, 15), (14, 63), (15, 20), (15, 43), (15, 51), (16, 24), (16, 44), (16, 58), (16, 87), (17, 53), (17, 63), (18, 38), (18, 68), (18, 81), (19, 21), (19, 46), (19, 64), (19, 73), (20, 31), (20, 57), (20, 67), (21, 54), (21, 55), (21, 69), (22, 40), (22, 41), (22, 66), (22, 75), (23, 28), (23, 76), (23, 91), (24, 82), (24, 91), (25, 42), (25, 45), (25, 70), (26, 90), (26, 94), (27, 34), (27, 45), (28, 32), (28, 51), (28, 61), (29, 37), (29, 63), (29, 78), (30, 46), (30, 85), (31, 56), (31, 72), (31, 82), (32, 53), (32, 76), (33, 59), (33, 72), (33, 80), (34, 40), (34, 75), (34, 88), (35, 64), (35, 73), (35, 74), (35, 84), (36, 37), (36, 53), (36, 63), (37, 92), (38, 83), (39, 45), (39, 49), (39, 62), (40, 77), (41, 73), (41, 74), (41, 77), (42, 47), (42, 48), (42, 50), (42, 52), (42, 65), (42, 66), (42, 75), (42, 85), (42, 88), (42, 89), (43, 57), (43, 63), (44, 45), (44, 59), (44, 92), (45, 87), (45, 90), (46, 69), (46, 71), (47, 68), (47, 79), (48, 68), (48, 81), (49, 56), (49, 61), (49, 87), (50, 84), (51, 67), (52, 74), (52, 84), (54, 73), (54, 77), (55, 65), (55, 89), (56, 67), (57, 72), (58, 59), (58, 72), (58, 82), (59, 78), (60, 62), (60, 88), (60, 92), (61, 67), (61, 91), (62, 76), (63, 80), (64, 71), (64, 93), (65, 69), (66, 74), (68, 83), (69, 85), (70, 90), (71, 94), (77, 86), (78, 80), (78, 92), (79, 83), (79, 89), (83, 86), (84, 93), (87, 91), (93, 94)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let f1 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28027.swap (col 0) c0 (col v)
  have hf1 : ∀ e ∈ PEqualNP.Outside.L_lib_28027.E0, f1 e.1 ≠ f1 e.2 := fun e he => PEqualNP.Outside.L_lib_28027.swap_ne (h e he)
  have hf1a : f1 0 = c0 := by simp [f1, PEqualNP.Outside.L_lib_28027.swap]
  have hf1ab : f1 42 ≠ c0 := by
    intro heq
    exact hf1 (0, 42) PEqualNP.Outside.L_lib_28027.sym_edge_mem (hf1a.trans heq.symm)
  let f2 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28027.swap (f1 42) c1 (f1 v)
  have hf2 : ∀ e ∈ PEqualNP.Outside.L_lib_28027.E0, f2 e.1 ≠ f2 e.2 := fun e he => PEqualNP.Outside.L_lib_28027.swap_ne (hf1 e he)
  have hf2a : (f2 0).val = 0 := by
    have h01 : c0 ≠ c1 := by decide
    have hne : c0 ≠ f1 42 := Ne.symm hf1ab
    have hval : f2 0 = c0 := by simp [f2, PEqualNP.Outside.L_lib_28027.swap, hf1a, hne, h01]
    rw [hval]
  have hf2b : (f2 42).val = 1 := by
    have hval : f2 42 = c1 := by simp [f2, PEqualNP.Outside.L_lib_28027.swap]
    rw [hval]
  exact PEqualNP.Outside.L_lib_28027.refute f2 hf2 hf2a hf2b
