import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28033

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
  (List.range 96).map aloMask ++
  E.flatMap (fun e => (List.range 3).map (fun c => edgeMask e.1 e.2 c)) ++
  [unitMask 3 0, unitMask 10 1]

private theorem orig_sat (f : ℕ → Fin 3) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2)
    (ha : (f 3).val = 0) (hb : (f 10).val = 1) :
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

def E0 : List (ℕ × ℕ) := [(0, 48), (0, 56), (0, 62), (0, 87), (1, 11), (1, 29), (1, 35), (1, 83), (2, 24), (2, 82), (2, 84), (2, 88), (3, 10), (3, 18), (3, 39), (4, 23), (4, 59), (4, 61), (5, 6), (5, 15), (5, 41), (5, 55), (6, 12), (6, 68), (6, 77), (7, 19), (7, 69), (7, 70), (7, 73), (8, 10), (8, 45), (8, 90), (9, 37), (9, 45), (9, 50), (9, 74), (10, 16), (10, 19), (10, 20), (10, 24), (10, 51), (10, 53), (10, 72), (10, 73), (10, 82), (10, 85), (10, 89), (11, 13), (11, 20), (11, 58), (11, 69), (11, 73), (12, 25), (12, 41), (12, 43), (13, 22), (13, 35), (13, 65), (14, 26), (14, 34), (14, 65), (14, 95), (15, 23), (15, 31), (15, 59), (16, 45), (16, 50), (17, 26), (17, 39), (17, 49), (17, 69), (18, 28), (18, 32), (18, 85), (19, 90), (20, 91), (21, 44), (21, 46), (21, 47), (22, 57), (22, 63), (22, 75), (23, 63), (23, 64), (23, 75), (23, 76), (24, 49), (25, 42), (25, 77), (25, 94), (26, 84), (26, 91), (27, 31), (27, 36), (27, 43), (27, 67), (28, 33), (28, 70), (28, 80), (29, 44), (29, 47), (29, 81), (30, 37), (30, 51), (30, 53), (30, 74), (31, 42), (31, 55), (32, 39), (32, 69), (32, 70), (33, 37), (33, 51), (33, 85), (34, 56), (34, 58), (34, 79), (35, 47), (35, 57), (36, 55), (36, 61), (37, 80), (38, 46), (38, 63), (38, 92), (39, 72), (40, 64), (40, 75), (40, 83), (40, 93), (41, 54), (41, 92), (42, 43), (42, 59), (43, 54), (44, 62), (44, 87), (45, 80), (46, 48), (46, 60), (46, 66), (46, 86), (46, 87), (47, 66), (48, 52), (49, 72), (49, 84), (50, 82), (50, 88), (52, 56), (52, 60), (52, 79), (53, 78), (54, 67), (54, 76), (55, 68), (56, 95), (57, 66), (57, 86), (58, 64), (58, 83), (59, 94), (60, 92), (61, 67), (61, 68), (61, 76), (61, 77), (61, 94), (62, 81), (62, 95), (63, 86), (64, 79), (65, 75), (65, 93), (70, 90), (71, 78), (71, 84), (71, 88), (71, 91), (74, 78), (74, 88), (78, 89), (79, 92), (80, 90), (81, 83), (81, 93), (89, 91), (93, 95)]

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
  db.length = 34 ∧ ∀ k < 34, (db.getD k []).length = 64

private theorem dbSet_ok {db : List (List ℕ)} {i v : ℕ}
    (hok : dbOk db) (hi : i < 2176) : dbOk (dbSet db i v) := by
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
    (hok : dbOk db) (hi : i < 2176) :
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

def evenMask : ℕ := 0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem evenMask_bit : ∀ u < 576, evenMask.testBit u = decide (u % 2 = 0) := by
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

private theorem lt_bound_of_testBit {P u : ℕ} (hB : P < Nat.shiftLeft 1 576) (hu : P.testBit u = true) :
    u < 576 := by
  by_contra hge
  have hle : 576 ≤ u := Nat.le_of_not_lt hge
  have hpow : Nat.shiftLeft 1 576 ≤ 2 ^ u := by
    change 1 <<< 576 ≤ 2 ^ u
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
    (hB : Nat.xor D (Nat.land D F) < Nat.shiftLeft 1 576) :
    AllFalse a (Nat.lor F (unitNegMask (Nat.xor D (Nat.land D F)))) := by
  set P := Nat.xor D (Nat.land D F)
  obtain ⟨u, huP, huv⟩ := witness_U hF hD
  have huB : u < 576 := lt_bound_of_testBit hB huP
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
      else if Nat.ble 2176 id then false
      else k (dbSet db id C) (Nat.add id 1) false 0 0
    else
      if Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 576) then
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
            by_cases hcap : Nat.ble 2176 id = true
            · rw [if_pos hcap] at h; simp at h
            · rw [if_neg hcap] at h
              have hidcap : id < 2176 := by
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
          by_cases hunit : (Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 576)) = true
          · rw [if_pos hunit] at h
            simp only [Bool.and_eq_true] at hunit
            have hpow : Nat.land P (Nat.sub P 1) = 0 := Nat.eq_of_beq_eq_true hunit.1
            have hB : P < Nat.shiftLeft 1 576 := by
              have hle := Nat.ble_eq.mp hunit.2
              change P + 1 ≤ Nat.shiftLeft 1 576 at hle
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
  (List.range 34).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))

private theorem initDb_ok (cs : List ℕ) : dbOk (initDb cs) := by
  refine ⟨by simp [initDb], fun k hk => ?_⟩
  unfold initDb
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp

private theorem initDb_get (cs : List ℕ) {i : ℕ} (hi : i < 2176) :
    dbGet (initDb cs) i = cs.getD i 0 := by
  have hb : i / 64 < 34 := by omega
  have hm : i % 64 < 64 := by omega
  unfold dbGet initDb
  have h1 : ((List.range 34).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))).getD (i / 64) [] =
      (List.range 64).map (fun j => cs.getD ((i / 64) * 64 + j) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  simp [Nat.mul_comm, Nat.div_add_mod]

set_option maxRecDepth 16384 in
def proofWords : List ℕ := [
0x11580001f818117e0f10d50460ec29600021a0e92960002020e62960001f00e32960001ba0e02960001b40dd2960001420da2960001360d72960000940d429600007c0d12960000760ce2960000640b929600003408b2950000ec08829500006e,
0x100e2a71e00292a62a506e0ef0f51520001e718718117e0f10d50b104604c26615404201710e1080001c718708705403b2412400540411e21dc0001f718115f0f415604c01715d10601800e15c10b0410241df1dc0730290021e307806e0ef152,
0x10301c41c100018f15711f0d601815d15c04c0411df1dc0291e305428a07605200219207201e18d03021015604301723814e03a1c41c12a815815204026123d06e00020a1e718f18718117b0f10b104605228a19205401e076070002075024109,
0x11e71811801151090f10d608504601815d15b04c0411e01dd0001c51810f608f01815d15b04c0411e01dd2660290422a610e07800e00210907306e0ef0f50001871810f10d408f04601714f10603a00e1c510b0001570d808905104323a20e03a,
0x121018b0432a920614902f20a05723b23803a1500172601520402ae1c11c40001e718718117b1151090f10d608504623b0572aa20920602f14a01614b14603002d18f18c01e19107005200228b0782a60292ad15501726115915306e0f51c1000,
0x12a704015f1592ac02410b00018718117b0f10d505404614a02f01620614b1462aa03002d18f18c01e19107005200228b0782a60291e004c26604210e00e15414e1062af1c106e0ef0f50001e718718117b1151090f10d604601614b14703002d,
0x123b2380172ab2611591530402b20700021c51c207502410910600e2b12b00f50ef06e0001e718718117b1151090f104603a23b23905704320a20702f14901620e14b14703002d18e18b2a82600001e718718117e15b11f1151090f10d5046152,
0x105428b07605200219107101e18c02d14601618d14b03020f0431e220714a02902f2ad20915505701723b23814e1531592610001e718118015811f1151090f100b14602d01618c14b01e03019120f05204328b20714a2a602f0292092ad057155,
0x10001e71871811801151090f10d504802f20714904301620e14b14703002d18e18b01e19207005200228a07705424103b23f0411e31dd0291df04c26715404201723910d10703a2ab2b41c51c206f0f61530001e71871811801151090f10d8048,
0x115c04c0411df1dc0292b726704210d07700e00210907306f0f00f60001871810f10d408d04803b24123f0540411e31dd0001f51811610f603b24123f0540411e31dd0291df04c26715404201710d10707700e0021090730242b515306f0f00f6,
0x12b606f0f00f60001e718718117b1151090f10d504801815d15c04c0411df1dc0001c71810f408d03a23b23905704320a20702f14901620e14b14703002d18e18b00020715b11f1151090b200e10d1060420172671560001c818708705301815d,
0x11e718718117b1151090f10482100432ba20601e02f19220a05205728a23b2382b703a0291502bb0172b92601581520001e718718117e1611591151090f10af08505301e19207005200228a0772b70292bb2ba2b91c51c20242b8260158152040,
0x129e2a02a329829729b2a42a100022422204401614b14a03002f20f20600019011f11508114a02f01620614b2aa1460302b402d18f18c01e19105228b0541e20292ad1550171591530402bd10607607000e0021c41c110a0742bc0f60f006f000,
0x100a27d0ca27627304b04827b26f04f22903619e19b01f1961940c20340261b31b01cc0220512141b418818204905601d1da13e1380280131a613a0211ab1841aa0470460b30b00080ac01428826d1410f70b704a0fa27728205a28f29d2a229f,
0x11b31b002218201d18604726c05b2861cc18729e0002211e21bf1a50c703b0461aa0b00210081ab0b20f70b704a0fa2a10001a60c30440281da12e0490122141302982a000012806b03221816505501907f07900307e05321a03321e0830c9059,
0x12c41240111290c929e29729a0002211bf1320c70440341961b301f02219e1af19404b0260ca0c100a0c502e1fe1ce0c912401112929e29a0001e61bf1320c70090be0bd05b02e2871fd2990002211e410f04b19e0ca01f00a1961940c2034026,
0x112903321a05307e0032c727304827e27521e0832772c02972a329a2a200022421409d04412c2c101b03221817016505501907f07929d0001fd09d00e04b19e0ca01f00a1961940c20340261b31b002218201d13801313a2c22c31cc1870512c5,
0x10440221b418205601d13e1380132c926c05b2861872a32970002211e20cb04404f27b22904b03619e19b29f0001d91bd0ba0471862c201d13a1370001a70a907004405b28626c0510471891862c201d13a13701313e2c40561241b41810112c6,
0x10c12c504b02619d19401f1b11961ce0001e61bd13412d0b901f1961940340261b31b02cb1cc29e0002211e20b90440331290c801100a1240c429a00012d11003b00a0c30c40262c41cd0512cb1b303419619301f19d0cb29e0002211e51c00b9,
0x12cc2d12ce2ca27d21d28205a28f2c02a400022421204401313e13705601d1b41810221af02619301f2d01b30342cf1ce18921d27d2972a329e0002121e60b90330c82c500a0cc1ae0c104b02619d19421d27d1ce0002121e60b80c800a0330cc,
0x12a30000c80ad0552710800480032760840002161fd1ad00d01313e13705601d1b41810221b31af0340261961931ce18901f2cc19d04b2ca27a04f26f04827f2760592d22c82c028205a28f2772972a329e2a400022409d0442cd0cc2c404b051,
0x12ca27004827405927e19d0b704a0fa29729b29e2a10002151e51c01bd1ad0442702ca0482d127405927e2d60002151e61bd1ad00d05321a07e03300321e0830592d119e2c504b2d51892a20002151e61bf1bd00d01313e13705601d1b4181297,
0x10512c42ce0002211e510f0b90440080b30ac04701426d1412c405118718429b0001e510f0aa02f01f1961940340261cc1b31b005102218818229e0001e50c70b90ac18202201d2d51380132c91840470b30080ac1b301403426d1411962cc01f,
0x10140c214100a2c60ca1b104b03419e1981952dc2da0b704a0fa29729b29e2a10001e51bf13210f04403b00308307e05905321d21a2a200021512e00d2d901d2d51380132c90b30080ac0141412db2da0b704a0fa29729b2a10001e510f0b9044,
0x12dd2d42c717101b27817305c2d31440150f129c00009d0442ca2dc2702d704827d2740592e02cd2dd0002151ad04403b00d2df03327e21e2cd00021412d04403b2d52c51892de0001bf13210f04403b13801301d2c91880b30510081cc0ac026,
0x10f50001e71911871861811591151090f10460231be1bc05003b26223e0001df18215f0cd0141410ac05b00826c0b30b10470461ab1a829b00021d1a91a10c201213312e0460281aa1a72980001a10c606b2d804b2d727d05921e0330cc0c92e1,
0x11f304402c17f17c0001931471070a604422e17f03701c1f317b02c1ee02b1a11770001931471070fd0c002a1e710103700d1f51050001471080fb0491c502403a2aa2380432bf14602d18f18c01e19107005200228b0782a60292ac1dd15c06e,
0x11552ad1e00001871810f608f0890510070a509700d00610109e0000fa04902702300d1010a502a0070a709d0970450062340a20381c702517a01c2e91a21750202e82e723011f09b04d01016211d0001c91991930fd0fb0d909005b04903722e,
0x122405803d20b2021ff06422000020d16d15211601e19107005200228b0782a60292ec18c02d1fa05806c0010620312131530350402241d303d02720b2021ff1cf2b306e0ef0f50001e718718117b16d1391090f10e908f04600110600e0172a7,
0x10302bf00019115911f11b11508508105323c0572e620a20702f2ee1fa02d18c01e19107005200228b0782a60292ad0411d015e15b02701825f1d21572ed2e50f506e0642200001e71df18716d1521090f10e90cd08f04603106221300103506c,
0x11150b008908105104815404c0172b90001c518708908705301715010703a00e1c310902407400207001e1c218f2f023c14b05701620a20714a02f1d002725f1d215114618b00017c11510c0e905300b00e1091070240171c515003a2381c1043,
0x12f42bf18f01e2f314f10900e1072f226115304015e15801815a2be2f118b14606f0f00001e718711510c1090f10e908f0480242ab2aa00018f15711f0d308905120905702f23b2072ab2f01c202407400218d07006f10610900e0f0000209159,
0x12f314c0301c218d02401e0740710022f72f615515214f01710910600e06f0f00001e71df1150f10e90cd0b308f08905104805228b19105401e0760700001f51e70b30082ad2e50292421e20001f61df1c50f10cd08f02f20920705704323b238,
0x11580182fa1531502f918c02d2f506f0001e71df1871151090f10e90cd08f0482be15a1570001e71871151090f108c04815a0182be15e1512f20171072f80f018c02d2f50001e71df1871151090f10e90cd08f0890480271d21d004002f26120a,
0x105300b01715010703a00e2391c31090430242101c203018d01e0740710022f72f615e0181571510001e71df18d17c11d0f10cd0b308f05300b03020f1c20430242381c303a23c05718d20a20701e02f0740711d00020272f725f1d22f604015e,
0x105003d22822503521203106300106b0581fb02d18b01e19207005200226328a0770412b71dd06f0f600022d20b1e71811691391211090f60480010301c218d02401e10907407100e0021072f72f22f60001e71df1c518711d0f10cd0b308f089,
0x117d1160f10cd0b308f08305300b14c2fd01618c14702d1fa2ee22503522705028305d1d60271d40401522642b91560412bb1df1dc0292fe20b2021ff1cf1482fa15a15701806422006f0f000022d1e71871521090f10cd08f08d04805d283248,
0x10a802b1ef1a002c02017b1750001050fd0bf0a402b1ef1a002c02017b17501c30118004422d1f40a10370061e709d0001931490fd0f80d90bf0230381c81a202502017917600014d0d90bf0a61530402fd2fc14c0162051480001e71df1c5187,
0x12340450a00a72e90062eb1e809e02a10510200d30530223112009c04d01016111c0001c91991930fd0d908e05b0490070a80970450062330a130101c3043031040a40001991931490fd0d90bf04c02303722d1f304402c18017d000193149105,
0x118b14602d1fb05806b00106323d0310572122601520350402251d403d0272481d606e1481cf1ff20220820b2b300022c1e718718117b1391090f108d0460012340380450a00a70062eb09e00019914d0fa04902301c17a1750250201c71a3038,
0x114d01e01618b14600010c0d30b307f0092640500412271dc0350292251e32ee05428a1fa07605202d00219218c0722200001e71db1811521161090f10b40091e305402928a0762bb05200215619207201701e14e18d03a0301c41c114d2a8016,
0x10001931491050fd0bf0a50020782f72a61e20291dd04126305022803521203106300106b0581fb02d30a30928305d30820b1ff1482ac0f506e2b300c15a1572ff01806422000022d1e71871521090f10cd08f08d0430241c107503000218d070,
0x103a23d2381c405704302425f2101c20400301d414b0270162092061d014900017d11d1180e50d30831d102f2fb3000f020300c03d06e2250020352f72272f605024728300022a1e71df1c518717d1391090f10cd0b308f08304300b01c304303,
0x11160010292a62ad0001f71c518115f0f108f00106b06305803120b1ff02f30e18e01e07307000206e00c0f620403b03d23e2242121bb0410350232642281bf30d1d52471471fb00022a1e71c518718317d13910e1090f10cd0b308f04300b001,
0x125f1510401d40272091d002f31120403d2242120352282e53100f50ef00c07807506f30f1fb1471d524700022a1e71c518718317d13910e1090f10cd0b308f0430011c130e02400017d1180e50d70d308300106b06305803120b1ff00020f123,
0x114d1c131202431423d05725f1510401d40272091d002f20403d2240352282e53100f50ef00c07807506f1d524700022a1c517d13911b1150f10cd08f04300c01714f10803a00e1c310900015b0d408505101714f10803a00e1c310931223d057,
0x101e1fa18b14602d31306422028300022a1e71c518718317d1521090f10cd0b308f04303b23e1bb0410232641bf05022703522503d20302f1d12f50f600c06e00231524728300022a1e71c518718317d13911b11510c1090f10cd08f043007030,
0x104123e03b2430540760020f506e22007228a0521920001e71db1871831691521090f10cd0b408f04626105704023c15103a3141c330a0ef06e00c0f603b23e1bb04102323a2641bf04305020f22703003514d2250162ee20820514831618d070,
0x11050fd0f90d90bf05d0491d102f2f52032ee03d2250352270503190f600c3181fa02d18c31728324722000022a1e71c518718317d1521090f10cd08f04303b23e1bb0410232641bf0001e01831610cd02f1d12032ef03d225035227050264309,
0x10382320a631c0ff01a16c05f25700023917214f09904901f01816208f04d0052500940001cb17008b01d0070a90a404e00d16b0ff01a16c0a805f04525725424e00023919917209904910200d02a30530209c01011e02017630c000199193149,
0x11c518317d1521090f10cd08f0560382320a10450060a809900019b14f02a01f0452320a80380070a109800609f02a1000a931e04e16b01a16c05f25725424e03e31d24c04423022d1e800023919314f14809908b01f01d0070a409900d0060a1,
0x100b0411dd15a0290181df15e0001c61830f108f05028322705d0352492132ee0311ff22006206b00022b1df15211600407100201e2f70001f51e70b30af00b30018c14702d1fa2ee2fb0f006f00c2ef2852491d705d31a1152e210f00022b1e7,
0x10272091d002f20704323b2382f407300206e00c1080f03252bf14600017d11f11510c0e905104300b11402300f1bb10f03b2e20f40001610cd05704402f20920705704323b2382f42611530401092f100e2bf14600017d11f11510c0e9053051,
0x111c08e01000512309332902b19f11e0952570001721010bc09708f17d02c01c3281780251c80381a31761ca24b00017214b1491030be05f24416e03c01a1f116700023716710009704422c18003701c1f417c0001951491060a30402611d2057,
0x10f505618f01e32718b0ef07000206e00017d11510c0e904604300b02d1f71fb03f05825e06a06706000123606506311803903100f2202111b91140350232271be22505003d28324720c20320005d02f1d71d100022b1df1151090ea0cd057018,
0x10c329f29e0001d50df0cb03c02f20c20105803121206a0610350012262220660500392351be1b806002311a11400f32e25d06803f28c2591f81fb0001e81df1c511510e0f50cd05704c2671de0420292691e505e29406011811500023d22f1c5,
0x101213203216301907b00321808005516f12a18613a01313829d29700021d1fd0ae09e00d02e1260c501100a1270c729a00012e10f03b0221b11af03402619819529e0000df0cb0ba04f27b22b04b03619c19901f1980341b10221af1940260cc,
0x109f02a1031000fd0a324b0001720f908f05d04a02012032a0100a009a3350001721491030bb05d02502332a0202321a40453200a800709800624e0001721491030bb02502301f0212e32e418613a01313829700021d1a10ae06b0212e32e4134,
0x108704800301e18f0710300021c007300011d0d40af00b04323920e03a0301c51c200019115711d0d803522121303903106406100106c05820c20000020b1551391180030502623192bb1dc0001dd1c71610f40cd08d02c1ef32832b1753361e9,
0x100f23532e06025d06800023f22f1c51781391250f50cd05704c2671de0420292691e50002321c51870f501715010603a00e1c410a02433b33a23b0572600401d214c02701620a2071d114a02f3391f914506f0f000017f15513911510a0e70af,
0x105a29129f2a400022821210f0ae00f11432e0232361b803922203521203106406100106b0581f902d1f806903f33e11604229426a05e33d2ad2622261bd25928c20120d0001e81dc1c518711a10b08f0312120610350012220660391b8023114,
0x133134227f21f18318929f0002161d510f0ae0c803300a3320c602e1fd0511cc0c10001e513110f0e00552710810480032750830002141fb1af00d02e1fd0c605100a1cc0c133101f19d0cb19904b03627c22b04f26f04827d274183189279280,
0x11052540001721080f70bc08f04902103522221203903106406100015313912500233233003334221c05307c34121e05934334028005a29127905c1731701831892a22a400022310f0ae0a003622b19904f01f27b19d04b0ca00a0c8033332330,
0x124b09511f1220001c91720f705e0191750203282e802c22c1f32e70371e802a34709b11f0001d11951490fd0f709b05e04904e1690ab01a0070fe0a409700d00610209f0001d10fc09b0490210970070060ab09f04e02a1691010a432b00d1ef,
0x11c703802523417a04501c0a717c1a217500702c0200ab1ef1a104e02b25324d1c91f016703e03c01a25824616e11f1220a30fd10300023a1d117105e04a32817502c0201ef1a102b3291030fd34816e05f2441f003c23109304d005257254251,
0x133034227a04b0cc33203321c05307c34d27e21e08305934c01b3441832a200022321d2151e510f0ae0a108100333300021d0ae09e00f00d04827827305c33334027408200022321d21210f0ae09e0070a70990450062320a000019d14c025021,
0x104726c05b28805118718401d3511351a602812f29800021d1e30ad06c0430f800c04634f1a802113b0131851371351a602812f2972980000ac06c0431310320122c100012b06b0670080b40b00470461ab1a80f90b504a0fc2a10001a70c2048,
0x11c717510b08808305a04406029225d05e03f28e25b00023f2311ec17502407433b00200011d0d70af00b00701614514c02d33b18c02401e0740710020780541e20291e605e28c2891900002311e810b0f10d70830070f800c04634f1a80211ad,
0x10430240422381c310d10a03a00e15010806d0ee0f415c15f00019118b15909008a04403b24323f0540411e11db0001f518515d0f235407214c01e01618a14502d1f803f25a1910523553532690422651de10b04c00e15510706d0ee11711a000,
0x111a09005a0441f703f35625c06023603906906600106203122021111a0001c713a12508808305a0440011fa05835606a06700020f1c708808305a04400205228d28905e0541e61e302935719201e18d0770711df03000204c20f1c2075268265,
0x131405731220902f14801600020517d1190e50d70850830810511f703f35625c0690600012360650391b70231be05022822203535a35901735823c05725f1510402241d303d02720d20a2072042011d114a11411711a15915f1d524728300022a,
0x111910b08808505a04402f20520904305720f23d23a0303141c000020511f1190d408505102f20520904305720f23d23a0303141c002435d14d35c18b14600020517d11910c0e50d708505100701e18d0720300021c107400011f0d60b100723d,
0x117701c36117802525824c1cb11f1220001741471030db09705e03722c1f504402c17f17c0001971471030a60291e61e205e05428c28905207819100235d07402435f14d35635506d11a10b00e1070ee1de26904226504c1551170002051c7175,
0x11a401a03816a23304e04525324d1c90fd1030001d319d17014b0bd04a02017719f01c02b17e1ee04436102c22e1f51f203703c22f09104d00525124b09509016211f12200017214710309005e05f24416d03c01a1f216802b1ee19f02c02017d,
0x109705e02505f24416d03c01a1f216800023916510209705f24416d03c01a1f216802b1ee02c17d01c19f1750201a40381c736136225824c03e36434b0ab0a809b11f1220a30fd10300017114705e04a02a02c1ee17d02b01c19f175301020168,
0x119f36736634a0aa0073653631e802a1031000fd0a311f1220000fb09005e04a0381c734b36224f09b00017414f14710309705e0251a403830c1c734b36136224f24c03e22c25303704e1f516b02c01a1ee16702b09b0001d11711471031010fd,
0x10bd09708b04902101d02011e2e82ea1ed02c10400d0ff01a16d05f24603c36a2e723031d25625024d24a1c909011f1223690001700fb09709008b05e2ea1f01211c924a24d2500001701640fb09004901a16d16b05f04e25625303e3681a4020,
0x11223690001710fb09709008b05e01a0ff16a00d04e1040a902c3682e725500017414f1471030fb09705e0492e731f02c17e17b01c1791770250201c61a20382330450a60070a209900609d02a1010a400d0ff01a1ee16700023919d1000fb0dd,
0x117e09d04402a22d1e82e702c1ee02b1a41a117700019d1971030fd0fb0dd0c00490270212330380451c60a60250071790a409901c00d00617e10509d04402c02a22d1f41e836d1a41770201ed19f02b36c36625824f24c1cb03e36b09009b11f,
0x11710fb09008b05e01c17b17936f1770250201c61a23703710aa04e25524f24c1cb1661690001740fb0bd09804902109d02a0062eb0000fb0490270230210452330a60380070a209900019d14b0270242330380451c60a602500717909901c006,
0x10000fb09008b05e1f402c3631ed10502b00d1670fe1f203c09100509509012200017209a09005e04910102a00d09d0ff31e01a16c05f25700023917214f0fb0990492e80202e711e2302ea31d25024d24a1c903e37216636e09009b11f369000,
0x114f0fb0bb04c04902b1ed16802c01a1691040fe04e00d17d0ab0a501c0070a61781a01760980450250200062341c81a40a209a11e1ca24e25400017215005c0490a437100d0a20ff37401a37516c05f24603c09100525709537336912209b090,
0x10ff0fd0db0bb03722e1f404430317e01c17a0251c60381a31760201a102b1f103c16624601a3741ca24b0ff00d37800017216314f1450fb0bb0990490251c617a03801c1a31763030201a102b1f116603c01a24616e3741040fe1ca000172163,
0x100525609400023717016301d0381c61a302502017a17701c17e04422e0371f417c02c1ed37a16737910500d37837722f04d25124b1ca11e1210001cd1720fb05c04903722e1f404430317e01c17a0251c60381a31760201a102b00019514f145,
0x100023914f1080fb0a509908b04901f01d0060a137003800019d14f14b02701f02c1ed17c02b01c1781a11770250201c71a303834b0980070a904e25524f1cb03e37c1050a500d16d16a1670fe11e12100017114f09a05c04901d03c24609205f,
0x11a017702b01c1ed17b02c37f00023914f1051010fb0bb0a509908b04901f01d0201a017702b01c1ed17b02c37f1790251c637e1040a400d1680ff01a16c05f25824f1cb03e37c00023717116314f0fb0bb09908b04901f01d17e31f01c2e717d,
0x10fb08b05c04901d2e92e731f24a03e3823813832461f203c24538000017116314f0fb0bb09908b04901f01d01a1660ff02b00d1ee1040001061010990490ff01a00d3720a40a137e0381c60251791761cb24f00017414f0fb0a609904901f020,
0x112101037611d0000fb09008b0491ed02c02b3833870001711631070ff09904901d25803e05f37c24516c03c01a1f216800017116310209901d24c03e04431d17e23022d01c2e717d0001711080fb0a508b04901d38437d09a11e12100017114f,
0x11620000fb09008b01a16b16d04e37c2530001d117016309701d01c1781770250201c71a303834b36124f24c1cb00017414f1471030bb02502104e0a925500703e0a537c00d16d16a0fe3883861a01760980200061a40a238537b09016209a11e,
0x136035e25f1d215715110b04000e15210706d0ee15915f11411a00011909008805a0440381c61a302502017a17701c17e04436122e03722f04d25124b1ca03e38b38a0aa0070a20990061e809e02a1031000fd0a338912111e09a01037609011d,
0x121020503002f14c14900018f11b11908228a35705202928e1e605e29306025c25900023f22f18517615d0f328305d0502481be03d0232282251b703503935a0660630012121ec06b31106738c05820b20202f14935c2361fb14706002d25c1f6,
0x10f400022f18515b1190f30d508204423903a38f1c31c000015b1190d408205d28424705003d1bd2282250230352211b821103903106606323500106006a25d06805803f20c2032001fb1f802f02d14814511411a00022d17511910b08005a043,
0x100011f0d50af00c01e19007205200228a07739325b03f1f718b06d0f400022f18517510c0f304405228d28905e0541e61e302935700022f1f51eb18515d0f305228928d05405e1e31e602935719201e18d0770710300021c207502439114c06d,
0x101e1923930770740710f400022f20718511910b0f307f04400a19239301e07707100239518a02d14d14701639039439238e1df04c26826504210d10a00e15010806d0ee0f415c15f11711a00022d11909008a05a0440301c018e02401e075072,
0x114e01739606d0f415915c15f11711a38d00022d11909005a0441c439203a23d05720802f14900022f2071851571190f308204423d05703a20823902f38f14901614702d18d18a00020715711910b0b007f05720823d02f39214901614702d18a,
0x115915c15f11411711a00011909005a04401710814e00e2aa10a39500239718a14502d14d14706d0ee00022f20718f18511910b0f308708404405720823d2bf03a2aa1c439514d01639939800239739039438e2680422661df26004c040154151,
0x115112509000338c1ec15a05d04128426315c0002291de09003906623500106006a25d06805803f1fb1f802d14501639b3941b820c20614938e02302f2681bd1cf0420500272662631dc2601d304c04104015d15a15738c2851ec1d739a38d0f4,
0x11dd1751391250d100305d28524805003d2262230002291dd16d13a0502281bd0350232211b839f0001dd1511391250d100300106634503900015315113912500300106634503922103522303d24805d2281ec05038c26215a39d00022918216d,
0x11140ee15c15f00009005a0441d602705d1d21ec04038c15215d2a704c00e26610d04215915f00022918b1870e909004f02d1f91f805803f06b0683a239438e0f400023f22f20f1dd1851391250f30d104403f25d0690600012350643a000023f,
0x13a739d15c0f400022f22911a09004404126223f05003b1bf1bc0001dd18515d0d20650393a02371b73a302315c11300f3a510f2e220120d3a139d20400022f22911a0f30d10900441df3a304c2682653a43a139d35b20d2042011d139c11a117,
0x101710a10700e25e10e06004229228c26806d0ee1161190002301911590850830580440602922373a80390653a01b70233a73a139d0f415c11311900f3a510f2e220120400022911a09004404226a26505e04c1e51df3a615f11600f3a510f2e2,
0x104201710e1080001c718908505419201e39318d07707103000220f1c20750430242381c303a15001710a10706d0f400022f1911851590f308505204403f25a1f605202d19218c14601e01618d14b07103000220f1c20750430242381c303a150,
0x10022273a70350232201b700018515d15213d0cf03121106303500122106500015413d12300126a05e3581e50173ab10700e3ac3aa23c05725f1510401d30271d53a920a2071d114a0ee15915c15f11600f3a510f2e200011a09004404c265155,
0x11371330282980000ef0ed01929d00009509101529c00007d07901429b00007707301329700007106f01129a00006506100929900003503103f06838e00123706600022f18517915d1560f30011fb02d05839406a06700022f20d1851090f3044,
0x100022f0f30900800443a03a739d24721103d0312252133ae06515c00016b15d15415112309000124739d03d3a72250233af1b715c00016b15d1520cf09005a2a400021b2170532a20001f11ed04a2a10001bb1b703629f00014313f03429e000,
0x12e23ad00023322f15b0d509004402f2ee2032253be3af15c00020d15d1521190cf09019239301e07707100239506d0f400022f18511f0f30d50af04402d3941f838e3b12370393bf3be3b020c20320002f1481450f415c11300f3a510f2e23ad,
0x125a1f705803f06a0673bf20c20320014906d0f428c25e06029211900f3a510f2e20002301541511180d50900443bf20320002f20b05806c0010650393c23b13b025b1fa05202d19018a3c114d1470163c039228d1e505e0f415c11300f3a510f,
0x114d02439507500207101e19205225a03f1f618a0001e717915b11910a0d507f00701639114d02439507500207101e19218a05202d25a1f703f0670011fb06c0002101e717915b1190d507f00700300239507114d01e01619218a14505202d1fb,
0x13ad00023015b0d50900443be3c420302f3c706506d0f41133ad28c25e06029211900f3a510f2e200023015b1540d509004401e18d0710300021c207502439114c01618c14702d3c61fa0583c520b1480001e717915b1191160d5007003016391,
0x100022f0d50900860441903c105214d28a0163933c03921df04c26504228e26a3c33c910a15000e0173ac0ee0f415c15f11600f3a510f2e23ad0000900870850443c702f06b2033c23be0393c825e23706029228c06d0f411311900f3a510f2e2,
0x13cb14d0163993c015c3ad14e2600401511591df04c15415f00022f0900860443bf20320002f20504323a3c303929423738e3b03c220f3941fa03039818d18a3c10f411300f3a510f2e214d0163c039914e2600401511591df04c15415f3ad15c,
0x11df16b13a1513ac04000e1521073cd11600f3a515f1590ee10f2e20000900443c40393be20302f20805723d3c910a23700e0602a72922683cc2600401513ca0ee0f415915f11311900f3a510f2e23ad00009008704405720823d2bf03a2aa1c4,
0x129300023218515610904400100f11a1130603af2350f410f2e200023d18515213d04403f1f725b02d0521fb28c0583b006a0671e528d00023220d18510904400201e19007105200228b0780001f81e90b300705d28424905003d226223000229,
0x11200103d525624d24a1c909f1e90fe0001700fc05b04c19f3050201a40382330450a80070a009700611f09b09f1e90a41c924a24d0001700fc05e04c00f11a1130600232351b700023d1520d105502d1f839403f29225c0680600012370661e5,
0x12011d10001dd15315111a0e70031f103c38809100508f01812311d00017110709908b06004901d00509208e03c01812311d16101004d11f22f0200371f019f22d30c0440001cd1971931491050bf0a505b01d05f24516e03c01a1f0166305123,
0x114605202d25b1f803f3da06e0ef00022d2071e91dd1751571531511090e70d708905a0460050241c439103a23d05720801602f3903d920c0581fb14706a02d0011f706800022d2071dd1781751571531511090e70d705a0053a11d539f027204,
0x12bf03a2aa14e0173dc07635d1c410a14618b15215826000022f18b17e15f11f10c0d603b24323e0542bb1e20291e61de05e04c26926604210c00e15610800022f1f318b15f08d08a05105723d20803a2bf1c42f402407300218f07201e19018b,
0x125224c0961021e908e11b1600001740fc08c02019f1a402b3683660fd00d1ee1043de09700611f09b09f1022581f30371e90001741651470fc05e05b38a1751a401c3d730409625222c3611f303724c00017414914710505b02502105720823d,
0x13e23e11ee17c1201230a30fd1c924d25325600017010606004a02303c2451f005f02b16e1680002351670ff09c01c17a1750250201c71a300014e0d90bf0a53660fd02b00d1f01ee10403c3d71231200103df36122c1f303723009204d005258,
0x11f91e510f0e103b3ba22b19904f01f27b19d04b0ca19500a0260c834203327f21f3320002161e51d510f0e103b05c2912783bd04828026e0002231d61af3bc21c07c03334121e0002141fb1af12d0382340a00450060a70980070ab04e16a01a,
0x13e627605921e03321c3bc08207c00307b3b71630322180803e73320c602e0bb3b22880c005b2871fd1cd35213200022321d1f90ad06c0430261950c101f00a19d0cb19904b3ba27c22b04f26f04827d2740593e63e53e42730553320002231fb,
0x12870c00513b21fc0bb3eb00022321d1e50ae0a13e534327634e00022321d1e510f0ae0a10080b30ae0473b526b13f00021e1a902b0211ad34f0470b30080ae3b513f3e818401d1423b60f30b53bb0fc3511a63b812f0001f90ad06c0480433e5,
0x105104718718401d3ef2d500021d2151e51ad1a712d0ad2702ca04827d2740593ee0c20261cc19e1950512d91880002151e51ad12d0c70ac00a0ca0c904b03327e21e0002141c112d0393ec3ea1891861423b60f30b53bb0fc0000ae0a104805b,
0x127405921e1930330260cc0c90c32cd2c41cd26d0513ea2863f03f12dd1ac2d40212720791a80553b72e30462191651343500123e916f12a0f90b53bb0fc2d50000ad09e0480432c503327e21e05927d2d72dd0002151e61ad0c700d05b28726d,
0x11c010f0b500a0c60c102e0261fd1cd0001e410f0e30391a904602113313b0123b435113701d18404734f0f93f30001a70ad0690480433b812f1a601202113334f0460b30b00081ad0b40f90b53bb0fc0001aa06904801f2ca19d27004b04827d,
0x13e63f61993ba27c22b04f26f0482713e43e73320c602e1fd1cd0512880bb3b20c018705b01d26c1853f43ea3f33e527905c17317012b01b3f23ed0b51423bb3b60fc0f300c0ef00e10b02407306d0000d50a104f00819501f3f519d0cb0001e4,
0x10010681cf03f0271fb1f81d702d3db25c1be00f1131180660391b82351d326000023c1e917e15710b1090d70d008904605225b19003f01e1f718b0001e917510c0b327905c3e417317001b1423f23b63ed0f300021412d0a104804327d04b059,
0x111100f11311800023c18117e0d50d00860460291e61e105e05428d28a00022f1f71ea0f306b0583d920d3fb01614d3951f918a1451b81be1d326002407500017e15110a0d50d000c05723d20839102f1490002071190d408220c05802f06a3d9,
0x105926f3e60483e527927105c3e717317001b1423f23b63f83ed0f300c3ff3320c602e1cd1fd0001e51e41bf10f0a10450263421952df2dc0001e51bf10f0e104403b3fa3f93fd3fc2a610807807507200e0020ef06e23525c2921bb14e3f7106,
0x123c18117e0d50d008604414802f39820c3d93b006818a3b103f01e25b1923930770711be0391b82351d326039429224003b0f41bb25c00023c17e1570f30d004400a12b3f301b3ea3f20b50f13bb3b63ed0fc0f300021e0a104804b27c27d04f,
0x111800023c18117e0d50d00863ba22b19904f3f627b4000510001e51e11d510f0a10451cf02702f20c1d73d93b03da0683b103f1f802d3fc0750024023942a624324003b0f425c2921bb1be0660391b82351d326014e3f710611100f113118000,
0x107707125c2920391b823526024024303b0f41bb00023c17e15b0f30d50d004400a0073f12d40793b72191652d51890001e61ad12c2884040bb3b20c01873e505b01d27926c18505c3f417312b01b1423f23b64013ed0f300c4033fe11100f113,
0x10431cf02f02720c1d73d93b03da0683b103f1f81c302d0243fc07500240739424003b0f425c2921bb1be00f1131180660391b82351d326000023c17e15b0f30d50d004400702f20c3c73b006818a20a3b103f01e05728925b19223b054393402,
0x13b24040c01873e505b01d27926c18505c3f417312b01b3f21423ed4093b64010f300c4080ef00e3f710c0422662bb04c15615010801740511111700f11311815200023c1c318117e0d50d008d26c05b3f412b01b3f22881894010001e60a1048,
0x111510b1090e70d60d00af18f01e3dd18b00022f18b17e15f10c0d60af18b02d01e1fb18f0582aa20c20602f06a3d90011be0660391b80001571511151090e70d60d00af0030173dc10607600e0020f006f00022f18b15f08d0870510480090bb,
0x115111a0e70d006b0583d920d02f40f1f914540e40d20805723d03a14e0173dc0760702352921b81bb1be11700f1131181521d326010a1c400023c17e0d60d008d00814d2aa0162061490001571180d607f03f1f806802d40c23525c00023c157,
0x107507200241040b1c410a07440a2601d315225c2921bb1be11700f1131180660391b823500023c1c318117e0d008d02f41140f1f914500015715111510a0e70d60d004226610c04c00e1561080001c318b08a05106b0583d920d1b81be00020b,
0x11191090e90e70d60d03f93fd2a602d0781fb00205807006a40c00125c2921bb0660391b823507400023c20d1811571151090e70d60d00b300320c02f3b03d900124006803b03f0f41f800c02d3fa41320805723d03a14e0174123f93fd2a6078,
0x11c100023c2291811571090e90d60d022403503d3a124920205d02f1d61d04161be2220391b823500023c2291811571191090e90d60d03fd2a607800207001e3f918b02d1f803f06841518f2aa20c20602f1cf02725c2921bb07400023c181157,
0x100301838c0000fb08d08b02b1ef19f2e90203e11a30382340450a70070a009700612009c1c924a24d0001701470ff0600290213fd2a607800207001e3f918f03014b01618b14602d1f803f06839f3a120420114a41723525c2921b81bb1be074,
0x125f1510403121d40271d002f14801614600017d11910c0e50d708305104c15f1540180171581520001c517e08b0890f503b00c24306d05435328905225a1f70f010b0002311f51eb17815d0f10830540581fa06a02d0011f806900020f17a109,
0x100d16a0fe0001d309a0490271ef02c02b1f41f103703c22f09104d00525209603e33710319f00d0201e910212312002a01009d09a0061a30a10001cb16f14e0f908f05d04b02301b07201e32d00c07006d18b00017d11510c0e904700807335e,
0x10480450432ba1c51c202401e07307000210a07700e05410c1e133d02906f0f01e50002322071f71c51151090f50b30481712c701b12a3501653b707900009f06b00e2280503ae1bd0390233d400023d1dd1551230d10cf0550010070a90a504e,
0x10100a209c00609842142609d02a1020001d31711630f908b05d04e04901d1a402038511e1a00103883d810210500017116309908b05d04e04901d0bb3b24040c01873e505b01d27926c18505c3f417312b01b3f24094013ed1423b60f30000a1,
0x10e70d30af00f1181130600232371b900023d1560cd0593883861a01760201a44280fe00019d1711630fb0bb08b04c04901d03c1f112302b01019f11e0001631010bc05d1a237e3840a40fe09d02a10100019d17116314f0fb08b04c04901d385,
0x128b05407700242d20714a0001f31e915711a10b0d500b02d18c14501e01618e14c33a02407307014a20700015711a10b0d500803a2381c40430242101c22ba01e18c02d23d1f905733920920602f1d102725f1d20681f700017c178155139115,
0x115541404c4302bb15f15929200023c18b1810d009008d08905e2691e60420292651de00022f1c418b0f31bf0230501b822603933942b1ba03b26323f25d06400106c05820c06800020b18417816111805933a35414c01614502d19018c0523d0,
0x106e00c0f000e1090730244184322ab23b1cf05702720c2091d014925c0660391b82351d426100023c2291f31811801180d008905104300c06e0f000200e39510907314d02401641318a14500015715111510a0e70d70d0081051043151017040,
0x10232832621bd11411700022b1f71ea1dc15d0f105a42500c32d4352410f400017d17515e11510c0e90a128a0543f90780720001f317510c00c05d2491d603d0272021cf00022916b1160e900106a06805803f1fb1f802d3f928a054078072002,
0x10570081f802d3b11f906a00022f20c18515d15610b0f30392221b70350232271be05043711400022b1f71ea1df15d1531390f105a03d24722405d03528522800022b1e016d13904c15d26641a04215b1e02680410293fd2402a603b1ec1bb05d,
0x110002a00017116f0fb0f908b05d01b1f103c02b1211a130631b43c1f403723109304d31d25625024d24a1c911c1611001e70001700f90f808e08b01a0fe3e200d1f110503c02c1f01ed1660002351671050fe04911100f3f711510c0001880d5,
0x11ed1050a502b00d1670fe43f42909d1e708f11c1611ca24b24e00017216f1631010fb0f90f808f08e04902c1ed17d02b01c1781a01760250201c81a43833791ca0001721631451010fb0bb09904942938742a0fe00d42709100525524f09603e,
0x10450062340a200019b15002901f0452340a60380071c609802500617a09c01c01017e37b04423122e1ca24b24e1761a300017214a0fb0be05d04902901f0452340a60380071c609802542000617a09c01c01017e37b04423122e0371f417c02c,
0x114915715d00022f18b1851190f30e70d708c0820443a320d20100023f22f1dd18513911a0f30d104442500c0000a10450431f402c0371ed44137a0201e71ca24b1a11ef1674420a500d0fe24e09d0001721020fb0f80bb09a05d0490070a6098,
0x10442aa2bf23b1cf0570272611d404015244714d1c400022f20718517b11910b0f30e70d608908408104405723d20803a2bf14e39b01714d00022f20718515911910b0f308908708408104441201710a14e0243993fb2601520401d40271cf02f,
0x11820f308f18b35d44914d06d44a43010e10800e10a0ee3ce00022f1851190f30e70d60840810440291db1e004104c15b1550180171571510001c318517c0f308f0890271d41cf04002f26020944800022f18517b11910b0f30e70d6089084081,
0x144d2380433b021020c20620003002f14b14814501644b10f2e21c107200207406d3a726304144c43010e00e10a0ee3ce0f400022f1851190f30e70d608104442211911300f23711a0002401dd1230d105500104c1e015e0290181db15a0001c3,
0x10bc09b08f04944209700700019b1500290270371e81f302a02c34744f25432817524b0001721490f70bc09b08f04902124405f42916e1680002370bc09c05d0fd32b3461ef0001721080f70bc08f02141542206025d06803f3b11f802d39438e,
0x104405720a23c3923ab01621014d3c118a14510a15001710700022f20518510a0f30850520441ef02c32b1030fd45345032817524b2570001721490f70bc08f05d16901a04e0fe0ab00d45210203802a0a109e09845124e2541a20001721490f7,
0x103925e3d338e2593b03941fa02d45706d0f439200023222f18516915b1511191090f30d50440393ae2253b13b003d20c20320002f1480161f81470f400022f18516915111910e1090f308104423c0573ab20a20700022f20518511a0f3085052,
0x108f08c3233c702f28920305403d2f625e2251bf0603d23d42351b745845645525f04015315001710a10729300e05e10e1e61e343015402944c1db04106d0ee3ce10f2e215815b15e00022f22b1851690f308e04422503d3ae20320002f3c7065,
0x103c09200525825509603e45b1a31a002012312009c0001710fa0bb06001916a04e01a0fd0ab3e230741925625324d09e1e809c12300017014d0ff0fa06032a0a01f302000603745412009c23101004d34925108e11b16009e1e80001720fa0f7,
0x125825509e1e811f1220001d11740ff0fa09705e03e38b3680931a403c0201f019f36736634a0aa0073651030fd0a311f12200017114705e04a24a03e2e837216609e1e810210500d1010001710fa0c00bd0980490aa04e2eb1690fd36602b1f0,
0x124d24a1c902003e45d37246010510200d45e11f09e1011e80001710fa05e0a23070381a23e10202e81f003c24605f2e925624d24a1c903e45f16d16a16701a11f1220ff10500d45e1e81010001710fa09705e1a438a0201ed19f02b0a936604e,
0x123f1c50f508a0440aa00704e0a816b04501a23316730102b01c1ef17d02c3e310346209700612009c01019f17511e09e1c924d2530001700fa0bc09705d2e93e110530700d1011e81c924a24d09c1200001700fa0600490a23070383e12e91a2,
0x10f41b703932623611906606000125c06703f41c29428e05e1e50291e105424203b0f400022f1f71791610f508305404400305726123c04003a15114e00020517d15b08606029211905e00f26a11733d04226510d04c00e1561080ee10f2e2000,
0x128b05424203b0f400022b1f31e917d16916105104435f25f1510401d40271d505d24903d2031d002f00022b17d16911f1191150d405146535f23a14a04301620820514800018f17d11f1160d408105105228e28905e0541e51e200022f1f71e9,
0x12351b703922203521103106506241b25e20120d00017a16113b11a1090441190603262351b703922203521103106506241b25e03f2241451f703d01642e20d20420114a46946820f14c1c335402410b00e0ee07400207818f3d006d190259052,
0x126846d10714a20720a3ce1160001f71e91c511a0f105805204404025f15315845601701815415a04c2ad1e01dd0294673ce10700022f1f71e91c511a0f105204405e28e26805204225911703f00f29325d11900023e1e9189179055119060326,
0x11671470a309904a0fd4634620001700fa0bc06005d1e046604c26826504210e00e46e3241e10543d018c02d25a1f706814a06d0ee3ce23f24203b0f411600017917816111a10905804425f04005715823c0183aa15d15415304c2f226710e042,
0x122f2291f41e918117711a04400d3d61020001700fc05b04916904e01a0aa0ff2eb00d47116d05f24403c09200525825524c09603e47017545c12309c01046145a1e810108e11b0000fa0f708f08c02c17d1ee01c3e236101a1030fd000235197,
0x122f2291f71e918117711a0442350600391191b93260231bd05022746b1f905806b06520d1bb03b0f425e0001df17a16111a0440043a00623d43a144d3a72630411dd06029302925c06705e46703f28e28b25b0522891e10f410f2e2201204000,
0x111647706600125c0670ee3ce14a20720a0002311c517616111a0440032360390601b711a32600f10f2e200023b1611550570440623a04223d406711911303f00f25e23711a3a33a12630412401bc03b2424670540f410f2e220120420d474000,
0x10161450002311eb10a0f10d708300700f3aa11723c04205705e26525f1e604c04046415615301710f2e214a20720a10710d00023f2311c517d11a08505204425f04005715823c1530183aa2f215d15410704c00e26710e04226805e294060119,
0x102216901a04e4210ab45044225725424e09d1000001721500f80bc05d0272920603932931e500023f2321f51eb18515d47914e00e33a10b47a06d0ee20714c01614514a00023f2311eb1c517d11a10a0f104401e19107205235435318a14614c,
0x11d317316f1630f809908e02702204422d17e03701c1f517d02c1ed38302b16801a16c05f24503c09142100525825524c0961001e70001741670ff0f80a502701b38742909142100525509603e47d0381a208f11c1000980a100016f0f80bc08e,
0x125448003e48109e0001d31730f809908e0270221f443c03730623109311b04d00543d25625024d24a1c909408f1611001e70001700f90f808e1ed02b32a1a01e902023243f1a40451683200a801a0071690a904e25424e47e03e09d1001e7000,
0x10201f11a024637a05f44216c16625724e24b1ca01a47e03e16b0ab48148209e09800648311c09d1e70001730f809908e0372311e804d43d25003e37912111e11b0100a209f09c11c1611001e70001730f809908e02401a16e16905f04e244257,
0x111c16109d1e70001730f808e0371e823144037b44303e1e711e12138c11b01009c00648509d11c10200d0fe48410000017316f0f808e37b01016211d4401f002b44347e03e48109e11c16710200d0fe4841000001730f808e02201012112003c,
0x109800648808e00508f25209611c09d2554871000001710f808e17d38801c1a01760001711630be0a309904901d37731e00023917209905c04901f37b3850100a209f09c0001cd08b05d04902401d0372311e804d43d25048611b01009c006485,
0x10ff0bb09905d04902347f1763291230201690101a404e48931e25725448b42147e09800648809408e00525825525209648710009d08f11c0000f808e0251c617937e01c1a417702048a17e04422d0371e943e1e71cb24c24f09109e47e094421,
0x109e00609c48c48e01011c00008e05b04901f44237a0ab22c04e30c16916601a16e48d1040fe1a017600d02033745425424e24b1ca11c11d1201021e902a09e00609c48c00017208e06001f02b1ed16833601a0a616c31c05f257000239172149,
0x109800609c01011c00009c08e05b01f01c17e17d3d702c1f403722f04d25224c09603e2563e21a01760001cb1711671491030bf0be09c05b17e04448a22d02003742922f0911ef04d0053d83e025224c0960fe03e00d47308f1611201021e902a,
0x122d1f403722f09104d00525224c09603e25304e16a01a4910ab0071030fd0a348f48e1e902a09e09800608f16148c09c12001011c00008e05b01f09600503e0913644291a202049016808f1611201231e902a09e48c48e1030a80ab0070a348f,
0x104f27826f0002271d51ae26d2e405b02126c1ac00021d1a81a10c52200394381b82e502300022b18216d15f1550d10cd06f32200c2420f50001e71600b30af0430070ab0a704e04525324d0001d119d17002502017642901c17e1ef17d04402c,
0x10c503019d49a01f2d119b3ba22949749b4991ce0002271fd1e60c700d3f12d40001fd1e61ad0c700d04b27f27a0594972750002272111bf1ae0221b31af3b90261961930000e30c70b62dd3f02d400021d1fd1e51ad1a70ad00d3bd28f28205c,
0x118401d3ef2dd2d449f49c2d51711742e312c0001a10ad0a200d2cd0cc21d04b49a49e0c42da49d18401d2d919b3ba27a2294971742e312c2d50001e51ae1a10ad0a24990c301f00a19d0cb0001c00c70b903749613f0473b50b40ae0001a51a1,
0x117112c0001a10a209f27d05904b21e0cc0332cd2dd1293b31240002151bf11000d2740480592702d404f4972293ba19b01f1930260c300a27e27b19d0cb0002271fd1c00e103700d2ca49e27004b04827d27405921e0330cc0c92cd0c42da49d,
0x10434984963342e300021d1fd1e51ad1a106b00d2c40c00513b22860be00021e1e510f3ec1893e83ea1ad0211a80af1a60463b813512f0002231f91a10a106c04327d49a04b2d427f4a24a10c402e1fd1cd0bd0513b22860be3341894a0423174,
0x10793b71650001ad12c1100e10482742790594a127e1cd4a20c40514a52864a64062d42720552193504234a417216f12a01b4a311000f1124950f800c1bc0f631003b49423711a28b19206005229228c00023d23022b1e91c516d15d0f10af08f,
0x14971744a916f0552724a80793b72191650c400022f22b18317816d15d12c1100e108f04349542b11200f11743044c4670412432401bc03b1100f501b44425a25d00022f22b18317816d15d0a109d08f0430482742790594a127e4a22d40c4219,
0x116f12a4a94ac3344ab00022f22b1e51a118317816d15d08f06b04305507f1704a04a31710001a10ad0a227d49a04b2d427f4a24a12c71741714a912a3504aa1cd0c40514a528600022f22b21e1e518317816d15d08f06b04327f04b4a227a4a1,
0x115610a10704c00e26510c28904205226a11628b05e00f4671e532e0294ae03b1110f60f006f44400c00023d22f1e91c515d11a10b0f10af0450434941922893930544671e31dd24200022f1e916015d0f60af0432720554a642321912b350012,
0x11250f50cd0574b10f84af4a720425a25d00022b1c518317815d11a10b0f10af08f0434a417216f4a912c4b000022f22b1a118317816d15d08f04327205540621935016f12a4a94ac1894ad00022f22b1a118317816d15d08f06b04314e01742e,
0x11ba4b225a14603f0161f618a14514a20100022b1c518317911a10a0f108f0434a34b40001a109f0431cd4a80514a52864a640627205521935012a4234a417216f01b0001a10a109f0431be05002322611433e00f32e25d00023f22f1df1c5178,
0x10af08f04304025f1530572f223c14f15815e00020918715a08e05303020f1c20430242381c300019115811b0d514e42e01710a10700e0f000c0f81564b504c26510c0421161104b329426a05e28c05228b0780541e52f60292642ad04124123e,
0x10f709908e0600270fe38800d10302c4ba17e04422d1f41f103703c22f09104d00525224c09608f11c1611021e91201230001741710fc08e06002017642901c1ef17d0001631080bf0a305d31023e28b03b05249419101e0001e71c51610f10b3,
0x114910409906002734916008e0184544bc11d0001721490fd0f70bc09906002704e1690ab01a45216837a02b1a00201ed1f31ca24b24e2540001721040bf0bb09902701a16916804e02b0ab1a000702009745448e11c11d1202540001721490fd,
0x103b2401ba0410232631be4c115a01848c1ea11400017515f11a0f808f05a0033a23a120120411411a0002291dd17511a05a00314e42e01710a10700e0f006f0001f31e911a10b08904f04803847d0a109b00609d4be1a24bd09c1201ed000172,
0x110b35414c01614502d18c01e0714640021e30780ee06d0544442420f503b4c315e01847202a1ec05d39d19028914a20711111711a2841ba0231be1140002291e81de18311a10b0f705a44c4301e205404124324028928c0001e818b18316208f,
0x11d11111141170001e81de18311a10b0f705a01815715e04046415301710714e00e33a10b35414c01614502d18c01e0710021e30780ee06d0544442420f503b4c319028914a20711111711a0001e818317d15d11a10b08f05a01710714e00e33a,
0x10ef1514440403ce15f1594c523e0411d32640270501d52264c13a24c625928928c1d120106b1fa11111411711a00020e1e818311a0f705a01715541204c4301e205424303b0f50ef1514440403ce15f1594c51d30271d54c41ba0231be28928c,
0x118915710b0e70d605a1d50274c11d10001dd17511a0e705a0034c106b1d505802720d1d102f40f1f91450001dd17515711510a0e70d605a43b00240d43519025928928c0001e818b18817e15f10c05700901715541204c4301e205424303b0f5,
0x103a0173dc1c410a28928c15b23f0001e818b18415b0d60870234141bd15a05041a2851ec00023c22e1dd1c317e0d108d40f39002f4ca2850501bd02340c3d406846c03f1f802d4c920805723d03a1c41902591141150421170002071e91e81dd,
0x126324003b0f423f00022f18411a0e705a04403b2430f405444407706e0001f315f0a100a3dc0170ef1064443f706d0020750244cd23d05720802f3fb14901607101e18c14719028928c11111715b23f1522600001e818417e11910e07f05a14e,
0x114d39501644e4d14464d01d31902634301dc28c1170183ce15b07543500206d4cf11128925924003b0f423f0001e818417e05a04425d03f0601f84cc02d39014511411a0001dd1c317e17511910b08d08005a1d53a10274452041d111411a1dc,
0x11ff20200022e1dd17511605a0010630683a303f3a11fb1f82493b002d39014501614d20c39502f44e1d51cf44602719028c11411711a1dc26307543500206d4cf11128925924003b0f423f1d40404d21570183ce15b0001e81841190e705a044,
0x109f10224d2530001700fc05d02805f34a16d0aa01a00716b0ab4d50fd4732560a009703e00634911f09b08e11b16009f3e00000fc0f708c05e0070aa0a804e3642530001d317014b0bd04a0250620313a221303522622405003d28524911411a,
0x105a0540163fb4d14ca06803f15b2631d32600001c318417e17917510b0d408305a3e21a01234d50100a009a2560a30001d317009c05d04a02002b19f1ef02002c1671a33e312001a03801016b2341030fd0a009a04e04500d0060aa0a70a4098,
0x122f1e71840a100704c2661e00420292681e40002301c318b0f325c0604d946c26511504210d00e4da11711a1090002331e918417e17910b0d408305a1e02a70292681e405e29306025c4d915401710811a1dc15200023318417e17910b0d4083,
0x115b1dc26307310900018417d1760d70d405a05d28324805003d22822500022d1dd16913e0010660620390312202114380502831d63a40272042011d10001dd18b18715311a0e509004f0010020784cf3fd1e105202928e1e605e1dc23f000231,
0x107605428a1911f805203f35514820800023f2311f71e71771751160850510090392200660350012120623111fb02d35e4df20202f4de20905725f1d20401ec15923d41a01831410d15d1540424dc2684dd29323606025c2591f606711111711a,
0x100d1020001721010fc0bf0bb05d04947233710000017208f08c05d04a02019f1a030c3e230101a23316a0454930a80073e31204d70104d61000fd0a347325624d24a1c911b09f1e90001701670fc08c35f14d14a01630a14602d18a01e072002,
0x11231004e247303e4e63e011b0000fc08f08c09d00634909b4e508e16009f0001720fc08f08c0a103834747d4544501a24e41ef02c4bf1040fe0a400d4e312001011b1021e92542570001720fc08f08c05d01a16616e02b48d1a002009f1e90fe,
0x117611610c0d305a1063f701740d1520401d44e91be0231ba03b4122430f50ef05444407607006d11111411700022f2291f51c317b13d11610c05a0083a124903505d2241d64340271cf0002291dd13d1160e902a4724e70000f708f08c0104d6,
0x10d305a0171534650401d30271d705d2840501071bd00e3260ee44406e0022642401c510b0750410244dd35d4ea21303106200106c14d0580161fa1461481cf1ff20820b11106711919128a05228e05e29306025c11a25900022f2291c318117b,
0x105a3fd2a60780020f506e00022f1ea1810460073fd2a60780f50024440744770240662401c20010410300624dd18d14c3112f701e0161fb18c14702d4eb1481110671f611919128a05228e05e29306025c11a25900022f2291c318117b176116,
0x10d405a00723a04303a20f23c03005714d2610160401461d302d0271fb1d731105d0622840010500661bd4773264444ed2642400414dd1c31c00734ec05228e05e29311906025c2591f60671481cf20520811111a00022f2291c318117b176116,
0x12421e103b0292401dd0001f718615d0f302d18a14601e01618f14d03020f04323a03a23c0572610401d30271d705d2840501bd0231bb03b2642400411f84dd03f28d25a1911481cf2052081111141c01c300022f2291ea1e718117b17515d116,
0x10440074e91d44df0404d44d22632020002291e818417b17511605a04403020f14d39b4db2601520401d44e94df4d44c226323f0414f006846703f3f928e28b25b1920524ef1ea2020f41c000022f1e718117b1751160f80d408f05a044007054,
0x118617515b11608c08704401715346504000020517d17b15b08726105704023c1d303a02723a1d704305d20f28433b0500781bd0540232421bb26403b0414c34f22891904f11c31ea1cf2052081141170f400022f18117b1751160f80d408f05a,
0x103b0f406d1900001e81611391180cd0441f902d3391f706800017815513911810d03f25e0680600012350640630390311191b92212123260230351bd4df0503cf28424805d1d70271d34f42082021ff1cf2641bb03b2400f41571ea4e83ce000,
0x106906503f0610394f60312222130352270501bd1b74f73cf20320026425918c01e07100207805428924203b2400f406d1900002291e818611804406a00133906503923506025e06903f4f61191b93260231bb25918c01e071002078054289242,
0x10d804f2600574f423b33a14c0161454f920a20714a02f4f84f510700e1c510b18c02401e07407100207805428925919006d0ee24203b2400f41571ea4e83ce0001e81860d308c04441b47503f1f702d24026420d00018617511a10d109044001,
0x10034f94fc4fd00022f18617b17511a0444f04673d025a03f1f818c06d0f400022f18617510e0444671914f001e0780723544fb14c01618a14506d0ee0f414a00022f18617b11a10a0442600574f410723b00e33a1c510b20720a00017b11d11a,
0x11571ea4e83ce00022f18617511508c0441190603262351b70390654ff25e0695001bb03b2400f426400018617a1391180440502271bd0350232221b90001df1561390cf0501bd2270230351b921333903106a0610012000001df1391180cf005,
0x123f22f2291c318117b17611605502f2012030310623cf21100150006647711906025c0675022641bb03b2400f41ea4e83ce00023f22f18611508c04428b0524f028d1e50002321e718615d03f4f65015003cf20302f4fe4fd2641bb03b2400f4,
0x123f18617511b10d0d70d607f04430a02d18a01e18f35d0740245064fd50514850419105229428e05e5034fa06d0f410f2e215715d1ea4e83ce00022f1861810d308c0441074f500e1c510b0ee0001861751160d808c04411900f0604ee25c000,
0x114d03020f04323a50a4fd0f41c01c314820500022f1861751160d408c04414f4f503a00018617515b15711608c0444671914f001e07807200022f18615d0af00c47a02d3551461e51e10164f005414d0780300021c107406d24203b2400f4000,
0x129428e1dd26406d0ee1bb03b0f424015815e06725925c00023418617611508e04405e50329425950450250c0f400022f18618108c04405e29450350525950b0f410f2e215715d1ea4e83ce50700022f18618111608c04433b50918a02d146016,
0x106210d21100104250006611747700f26406d0ee10f2e21bb03b0f424000023b18718617d11510905704400114d35d31202410b31400e23d10705701725f1510401d40271d53cf2092031d002f201031062211001500066477119191464060052,
0x104922705051028324700022a1df1551180014b83aa20a20714a10e15404c26704211626815e00023011a08e0580440392203ae03522503d20320000016915513b11800102d14735e35c25f1510401d40271d53cf2031d014902f20110b03100e,
0x11e91ca24b24e0a40fe00d1020001720fc0bb05c04903c1211f14923e24d801a16a4930ab0a80070fd0a35130934d731d25611c16102a48c0001700f908e08b1a131b02b1f143c03c10412100d4731021e91c924a24d2560001701670fc0f905d,
0x10180000f908f08b0251c617937e01c1a417700019d0dd0c00a302701f3364bf0970104925150fe0a400d33745411c09f1021e902a48c0001720f908f08e30522c1a137a02b1c60a61f116603800703c01a0a132024616e00637748912109a09f,
0x150f26805e50350e25c2591f62640ee0f415815e0181eb51815c1d000018617611811508b04400148a42110302c4ba02051717e04409822d1f400603711e09a22f09101004d0054bb25525224f24c1cb09603e5165141e909f02a08f11c16148c,
0x10011072f200e10e04211650f1532922681f90404fd3391d24f606802703f1d750150005d3cf2640ee1bb03b0f424015815e0181eb51815c1d020351900022918611811508b0440011d20400271531d72f205d10751200e23710e060042119116,
0x123f18617511911810d0e508e04405228c19150935d18a00214d02d07431235e02410b31400e23d10725b1f805701703f25f1510680404640011d42370660275121d551a5191dd26406d0ee0f415815e01815c1d020902f00018611911508b044,
0x118617511911810d08b04400e10a10e3c604228c26806d0ee14500023018917915b11910a0443550521e528c4f019150907835d18a00214d02d07431235e02410b31400e1070174641dd06d0ee0f415e15123d05725f0401d40271d0158209000,
0x11fb05806a06751b20c20302f2641bb03b0f424000018611911508b04401715610704c46a26528933d50305e51d02d25a1f711603f00f29425e11a51c23d05725f1510401d40272471d51dd2400f410f2e215815e0181eb51815c1d020900022a,
0x111a11510d08e04447751129200023016115511a08e0440310622110015000660001df1561250cf0014775112924fe52024000018617b15511a11508e04451105e47750350e25c2592400f400018617615511a11508e04403f4f65015003cf51e,
0x115e20100018611a11510d08e04410700e01710b1513544fc50906d0ee0f418a14c01614514a00022f18611a10a08904433d05e26529404c46415601710700e10b35450952314c01618a1451514f95215201dd24006d0ee0f415e14a000186155,
0x111a0440035225200674fd5271f852620151f2641bb03b0f424001815c00018611508b04403f25d0670605222375232922641bb03b0f424020100023018617911a08e04435547b33d2681e45254f90674645222375241dd2641bb03b0f4240158,
0x10d70b105100747b46b25b23733d5275232681e452a52921206214603101620114a1dd24015815e01815c1481ff52800018611a08b04433d05e26529404c46415652502d4fd1dd00022f1c518617511a10b0445034782592400f40001c5186176,
0x120f1c004302423a35d46514d35e41e02d52c10b00e10d0421f811719103f00f05225d11935506006d0ee10f2e21cf2052081e426828c29200023f23123017d17511911604446820f14c02435435d07214d01e47a18a0002311eb17d11610a0f1,
0x150918a02d14601614d03020f1c004302423a1c546501710a10706d0f415801815c14820520852800022f18610d08b0890520441503c72f210a10700e10e04211600f25e11a52d28c26806d0ee10f2e20002312301c517d175119116044003030,
0x11dd06d0ee0f415e01815c14852800023122f18617508b04414d46801620f14c5301c015801815c14852800022f18610d0d408b05104435450918a02d41e14d03006d0f415801815c1cf52852b10b00e0ee00022f18611d11b10d08b051044354,
0x122f18608b04415652f04c4fd46a26528c28933d50328d5331dd2400f415815e0181eb51815c20252800018617508b04403f06825e52e52d53215815e01815c52852b00023118617508b04450918d00250807402453110b00e52f46429405e4fd,
0x106647711604210e10b00e06d0ee1cf20520800023b18717d16111911610905104400135d14d02410b01653100e14652f02d1fb31106200106647711919106046405229428e05e1dd24006d0ee15e01815c1485280671f625c5032595340f4000,
0x11ea4e85373ce0001861191160440393230653c725e2374641502f210e04210d10a10753626853525c2591f606753452b5281eb51815e15801815c1dd24026406d00018608b04403020f1c004302423a35d46514d35e41e18b02d1fb311062001,
0x105d2483cf5004771160422672bb0291e41dd48c26829250d15a1bb03b2400f42641ea4e85373ce0001861160445361f606752d50328c10d2371d30271cf1d705d2483cf5004771160422672bb0291e41dd48c26829250d15a1bb03b2400f4264,
0x152214a20102f53922420325d3cf06010b50023700e47710d1160422672bb50302929228c1e426848c1ea1bb50d4e815a03b5372642401dd06d0ee0f43ce00018604447b46b35503f0675222015381d30271cf32423f50328c25d0602372241d7,
0x13ce1f600016111a10a04400e3ac46d1541e029228b44c02906047c2691e528d29353b0ee04132435724253a0f423f3ce00023f16011a10a04435547b3243572420f415801815a04123f53a3ce1f600023f23116011a10a04447a46b35503f067,
0x11164f600f03f11a25e23729410f2e253a1580181eb5183ce1f61d020320914701614914500024011911810a08b04400e46d3ac1541e31e044c0291e511625a05e00f03f52311a25e23729453c0ee10f2e232435724201815a04123f03b0f453a,
0x122300022b1db16a13d02410b46900e1070171510401d40271d505d24903d1d020302f00022b17d16911f1191150d508904f3c144e2920601e529353a00023f23211f1190e70af0810441e545905e51d23d05725f0401d40271d505d24903d223,
0x110f2e21580181eb51815a04123f53a3ce00023f2311eb16916011f11911504446707819100235d0745404641e639305e06d0ee3243572420f41580181eb51815a04123f53a3ce00023f23122f1eb16916011f11911504405028522705d035247,
0x10441190603262351b70390654ff22222854122306c54335553f53e14d05801620c1d014902f53d1f914518a1f61bb2621eb51815a04123f03b0f453a3ce00016111510a04410d00e04210811754000f35d11919106005229228c26854206d0ee,
0x110e01743015444c4673d018c4f625a03f29225c06906000123606503954506d0ee2232220610312135412622001530401d20271d705d2471eb5181d015801815a04123f03b0f453a3ce00023f16a1611180441190603262351b700023f161152,
0x104226805e1e554711600f11a2945461530401d20271d705d2470ee10f2e23243572421580181eb51815a04123f03b0f453a3ce1d000016a16111804410700e0173ac1541e044c0290ee3ce04123f35724253a0f40001891600f308904400e107,
0x12031eb5181d002f15801815a04123f53a3ce00023f23c1691601191150441e545905e29206011900f11726a10f2e253a0181eb5183ce00023f18c16908b04402d1fb1f705803f06a0673ae03925e23700024020d15113d1231091072f200e10e,
0x13572420f414925f1510401d40271d505d24903d2031eb5181d002f15801815a04123f53a3ce29306054b00023f23416916011911504410735c0171c214d4645431e635505e1e545929225c3243572420f414925f1510401d40271d505d24903d,
0x131210b31400e10d04226805e54c29306054b54a54923d05715125f0401d40271d53af05d22524903d54820c2092032001d002f06d0ee1bb1580181eb51815a04123f03b0f453a3ce54400016111911504435c1071c214d01754346428e1e6324,
0x153a54420120454d54500023f1691611150442924590601e529353a0181eb5183ce00023f23216908b0444c500f05246f1f725a35503f47810f2e232435724215801815a04123f03b0f453a3ce54454d00023f23117916111504400302d14735e,
0x111504400e46d10828b54747c2691e528d54e46b0652270395230502224385412235505450ee2623243572420181eb51815a04123f03b0f453a3ce54420454d00023f16111504403522221103903106506254e54f46b22403d15a04123f03b0f4,
0x111a10f2e25531ff55200024016115b1190f30443d221303903106506253a23711900f11a10f2e200024012104400446d00e1e31080295471e528d11605e00f52311a23729455154d0ee10f2e232435724201815a04123f03b0f453a3ce000161,
0x153610a0673c751d52e29228c26805e1e555406d32435724215801815a04123f03b0f453a3ce29425e11600f11a10f2e25531ff55200024016115b11904410a00e3c710828c54745906d0ee0181eb51815a04123f03b0f453a3ce20225e11600f,
0x11e545905e5235562372940181eb51815a04123f03b0f453a3ce2025520002401610441072f253610e1f606704252e29226805e1e554715055532435724215801815a04123f03b0f453a3ce29411600f11a10f2e25531ff552000240161119044,
0x10f453a3ce2081cf2055525580001e816110908904420f04335423a1c500018d15c0af00b0072890540523d025a18c35503f02d47841b1fa06205803153c20d20106d3243572423ce1ff20b54f55720255215a04123f03b0f453a00016111a044,
0x115a04123f03b0f453a55800017516110904400310b35e00e10701706d0ee15801815a04123f03b0f453a3ce2081cf55255800016110c08908504410b35e00e10701746555902d18c01e07100207805428919006d0ee24215801815a04123f03b,
0x135724253a23f03b0f43ce5570001e916104400303923606606000125c06700023f1761510031c003020f04302423a1c546555b35d14d01614602d1f803f25a19105255a4641e605e35552e06d3243572421580183ce14820820554f557202552,
0x105e55c35552e55d06d0ee3243572421580183ce20820554554f55720255215a04123f03b0f453a55800016104400301746510755946a07828946705206d2082053554591eb51818a55c4641e605e52e55d54555815801854f20255215a041324,
0x107846700219107445952c02452d35510b1f631400e02d10755b01706d0ee3572421eb51854f5572025581fb05806b55f20b46520855215801815a04123f03b0f453a3ce00016115b08904410b52c00e10701746555907201e19155e4641e618a,
0x104124223f03b06d0ee0f43ce53a0001610441c002403035d14d41e18b00017d11d11910c0e50d705100714602d01647a28e14d05e0302681c004202410d10a00023118b11d10d0f10d707f05200704226510d04c00e1561080001c518b08a04f,
0x128c26856510f2e22435640002311e918b1750f10440291e646705e00023122f1f71e90f146719145901e52d07807255918a1f602d56356220f04323a1c55605611fb05806b55f55854f54a55720b2052021cf1485521eb15851801832415a357,
0x122f1dd18117b15711610a0f80d70d504400c3c135d18f01e06d53a00022f0f30b10af0444dc3fd1dc04115a15401801715815252c19201e19156606d3ce53a24356410810b10e00e0ee1f618a00023111610a0f105104411a00f355116052042,
0x13ac04c2682651e00420293d42691e52935671ff20806d3ce10f2e253a1bc56410810b10e00e0ee18a00011610a0f10510441d40404e926022805705023d1bd03a02323911304300f2104f339502406d3ce10f2e21bc5641f618a2082051ea000,
0x13fd3ce10f2e253a1bc24356400022f18b1751150f30f107f0443a00683a14762042011bc24356426304153a00022f2291e918115111a0443a00623a10312252134e91d404026005723d03a1c456935418e5681ea4e826301814e32415e44a44c,
0x154122354002f35d47b1eb18f41d51801e29428e26215a19105e0414671e51df1dc56c06d0ee3ce53a1bc24356410810e1f618a1451f900022f11510a0f105404439b01620920614902f56b1ea4e801815e1553d404c29344c1e0565394430029,
0x111604229226856d56a18a1f606d3ce10f2e253a24356410810b10e00e0ee00010a0f10510442284395412235401eb41d51826215a0ee0f43ce24356435d06d1910001ea1c518215311f1191150f108905a0441b70390230651be339050222228,
0x11e500023218b18208f1b84220393d33d120c20002f56b3d429305e3fd1ea2684e82ec1e601802926315b1dc0413ce10f2e253a1bc24356410800e0ee56f0001811150f105104423f31004156e14a18f23647a01e06035519111a56600f266269,
0x11d45720271d55732031d014902f06d1bc56410b00e0ee00022b1db17d1531191151090510441b70390235001be3cf05028505d00022b2291db16b1530d102d14735e35c25f0401d402700017d1191090e70e50d708508105100726504244c269,
0x157423606011a00f11604226825c05e56628e05210f2e21bc56f2621581eb5184c315b01815a56457157010e00e0ee3ce0001e91150f10510440501be4380232201b700022b1db16d1520d11d55730272031d000022b1db1531180e90d1040151,
0x100722705003543822221103903106506257957857620420d2011bc56400023122b1db17711a10908e04403f55d41b00023f20f17715110900351100f05e11a29410f2e200024023111a08e04422403d03554121103122206203955d576204201,
0x111626800f05e11a29457906c4ff3cf28505d1d557b3d41b82360652031d014957402f57a25a5775711eb15851801826215a57006d3ce10f2e21bc56410b10e00e0ee56f0001150f10510440401511d457202700017d1191090e70e50d7081051,
0x123f22b20f1db1791771161090d14682f414e20f14d35e56341e1462081cf00017d11911610c0d708905100704211626800f05e11a29400024023118b05522503557622000022b1db15213b0d157b1d014900017d1191181090e50d7051007042,
0x13ce53a10e00e0ee0002311190f105104455d5663d425a25d58106b0581f81fb02d5801eb2625180414e815b48c15806d3ce53a1bc56410810b56f20b57c57f10e00e0ee10f2e20002311190f108e05104421257e31157906703f06b05820b000,
0x153a1bc56410810e00e0ee56f1ff20b57c0001190f10510443a02133a14e92491d405d0401d61d306b4460584571fb53a1bc56410b10e20220b1ea4e83ce00022f1dd17b15111911610e1090f308c05404405e1e64dc0291dc04115d15a018582,
0x10291dc04115d15a00023118b1850f108c4e81ea01856b15b2680410423d457126928d2933ce10f2e253a1bc56400023218b11a04400155306c5053b00583941fa02d5841ea4e801844a26315b2682650410423d45712691e52935833ce10f2e2,
0x14452041bc5641e41e23570f42631ea4e801815b0411db53a3ce00023f11a0f204456655d25a57e58126204115b01858757f58641b1d62120620270311d120d2015851ff1cf57c56f3ce10f2e253a1bc56410e00e0ee0000f105104405e1e64dc,
0x10f458957f10e00e0ee10f2e258858a00023116e05104445702d14501614d3c144e4461d605d2493a122322010b2631ea4e801815b0411db3ce39438e1e219005228e05e1e428a35753a0f458957f10e00e0ee10f2e258800023113a0510443a1,
0x138e1e41e235753a0f458957f10e00e0ee10f2e258858a00023115110905104405820c1fb43a02f02d0391481453af01611314d00f3c14d344e4462211d603505d22524910b1ea4e801815b0411db3ce39438e1e219005228e05e1e428a35753a,
0x103d4f22021bc56426344a1de1081ea4e801815b0411db3ce38e57f10e00e0ee10f2e21e205228e05e1e428a35758853a0f458a58b0002311160510440013b006806320c03f3a302f1f81fb58402d1bc56426344a1de10801815b0411db3ce394,
0x13570f42630411db58853a29358e20020c0001181090cf05104458c1453d401611914d00f3c14d344e1d014902f58d58919005228e05e57f10f2e21bc56410e00e0ee1e40411db28a1e235758853a0f40002310510441bd05002343811324800f,
0x158e10e00e0ee0001090510440391b83d358f3b059044e20c1d01491e41e235758853a0f458610e00e0ee3d429358e10f2e21bc56400011805104414d0163c114518a1e41e235753a0f400010a0f20d50810444223d33b010f2e21bc5641e41e2,
0x104459044e44610b1e41e23570f401815b0411db58853a3ce58658e10e00e0ee5920000e705104400155306c5053b00583941fa02d5841e426344a1e23570f41de1081ea4e801815b0411db58853a3ce3d429310f2e21bc5641ff20b02f591586,
0x108c04456935414e1c218e4553c156806d10a59418a1574e83ce1dc26304115a53a20800022f11610a08c0440231131bd00f0504d428505d1d65931f659202f59158658e1ea4e801826315b0411db58810e00e0ee3ce10f2e253a1bc564000051,
0x15961dc04115d15a06d10f2e253a10a5941f618a14500011910a08c0440402601d40574e923d2283c705055325e1bd06002311911300f1174dc29228c5951ff20806d10f2e21bc56410a59415715d1ea4e83ce1dc26304115a53a00011911610a,
0x12031d014902f0ee1bc56410a59418a1451f915815e1eb51826204115b0185973ce53a00011911510a04400f11911706004229226810f2e210d59400023f23004403f25a25e05206019211901e00f0711170024dc29228c3953c114d01614902f,
0x151801859718a06d3ce10a10710d59400011910a04446555901707246401e2941e619105e4671e545906d53a24356410759415815e00022f22b20518d1690af08e0444ff1b80652285735412472235404641e605e59853f06c14d05801653e20c,
0x102720c2032001d002f3c70651d20390403d41531501192f200f10e11a25e23704259828c26806d10f2e21bc56410a10710d59459b15815e0181eb5183ce00023011908b0441502f23c710e55325e04259828c26859a1ff2052022085991eb15e,
0x157905d3d41d51b82360650275752031d010f2e21bc56400023f22b1db1771181090e90441d20270401d71d015305d02f2f224720226510e45944c5711e510759415815e1eb51804115b0183ce53a59c00023211908b04424703d05d2251d7549,
0x126304115a53a2081cf00022e11608c0445811f81fb56220f04323a1c54f420520814802f59e1d404015101746425a29426a1e656505e59d59c2621db0411eb15e15b15851801806d3ce53a1bc24356410759459b00011908b0444ff3cf06c285,
0x100022f1191160442934dd0605984d311111a00f41411306d10f2e215d48c1d605d0401d44e94df5a020226304115a53a1ea4e83ce15759f0001191160d00444e04d400f0241131c50234f41bd1d30500272851d710f2e21bc56410a107594157,
0x123d0572600401d44e94df5a01ff20220806d10a5941571ea4e83ce26304115a59f53a00011911604450539429402d05e45745839210f2e210a59459b15d1dc23d0572600401d44e91ea4e83ce1572083af5a10f44df5a020226304115a59f53a,
0x120c20002f5a32631dc04115a59f59b0f410f2e253a1bc24356410d5940001190440391b83d442200023d1dd1551230d105500121303154906106444d10f2e21bc56459b26304115a59f53a20020c02f5a30002401190443c755325e59828c5a2,
0x125a26246d0411eb15e15b5180183ce53a1bc2435645940622125895a600023f22f17912408b0444381eb05051826215a0411dc44559844d0612110313ce10f2e253a1bc5642012045a60001dd1230445a546c3b11f802d3943b03fd38e5985a4,
0x15a60625a70002301dd0440184594e82481ea03d3a12233a03d41e529305e2945a93ce10f2e253a1bc5642012045a60625a700022f1dd1790443a33a11dc1ea0414e815a5a83ce53a1bc56420120d2045a65a700023f22f1dd17904455d03f57e,
0x15643241db15801815a0412635ac53a3ce00022f04447b15e1d354f0180274e81d51ea3a12233a21f658941b25e25b5aa5ab0625a73ce1bc56420120d1d12045a60001dd0441ea3a14e83a00183d451111900f11a5983ce10f2e21bc564201204,
0x107400218d2f749424203b0f606f5ae0001e719115d1590b30850530480401591d25180271eb1d600022c17d0e908b00f11a5115985ad01815a0412635ac5a653a10f3ce2e200004428e47b05e57857a28d25a46d2435945a62841bd0231be1bc,
0x11d120420a5ae00024023018211a08e2f014b14801614602d1f603f25a05219218c18f5b014a2070f00001e717915d15911a0850481104b500f0f811200c4950f61bc03b23711a23e5ae00024022b18216d15f00e1091070240171c515003a4b7,
0x13001482fb0f02681e428c15815e0002301df1090e90cd08f08e08304800b2b910704c00e1541065b24b80f000c0f503b26828c15e20a5ae00023017916115d11a08e2b910704c00e1541065b24b80f000c0f55b15af23e15a26828c25e15815e,
0x115e1ba15c04123e15b1e424128c25e5ae00024023015e08e04620b05832d1fa02d18c2f700206e00c5b50780541ba2415b44b61e25af0294e82642401dd15c0415b31d114a20d1e428c25e15848c15b15e5ae00024023011a08e02d14618c016,
0x10581fa02d20b1472fb5b52681e428c1eb5184e848c0002301df1551090e90cd08f08e04800b00132732c20b05806c0010650391fa32102d00f18c18f1102f74b50020f806e0ef23711a1581eb5184e848c0780671f603f25a05228b0542f6264,
0x111910e08507f04830018c14702d1fa05806c00120b06502f03951231a05d1d75b80f000c5b71f606703f25a05228b0780541eb2f65184e826415c0411ba23e2412681e428c23725e15848c15b15e5b65ae00024023015e08e03932306500106c,
0x124023022a10908e08504831a3c21b703906500106c06705803f1fa1f702d5ba20b1482681e428c23725e15815b15e5b61bb03b0f65b95ae00024023022a11610908e0850485b023921038f03018d14c49401618c1470f003b0f65ae0001e715d,
0x102f1484945ba19202d0521f725a26828c1580f003b0f65ae00023017815d1191090e908e08504805219225a49403f18a1f65ae0001e717916010a31a3c21b754922503d20c20320002f5bb2681e428c15815b15e5b61bb03b0f65b92475ae000,
0x15ae00024023022b08e08504800106506c0390582ee1fa02d5ba20b1480001e716d15d1551191161090850480011072f30174b81532610401d20271d014902f1580f00001871191150e90b008e0850481072f30174b81532610401d20271d0149,
0x115d11909008504805820b06c02f00120006754903f1fa1f725e06503923700024015113d11910c1092b910704c00e1541060001c518708605302d18c2f549438c5bf2fa5c006703f5be2491ec1d705d5bc2681e42375b65bd03b0f65b925e28c,
0x131102f06c33900106803f1f91f623725e00024013912311910a0015184e85c41eb2842485c15c20f026828c48c15b15e5b65b900024023008e04854920c20002f1485ba02d5c32280502620413be15c1bb5bd03b0f625e0002401e71dd18316b,
0x11231191090e50b308505100900101e0702ba0021c21c507535c20914902f3111471fb00020517d12311910e1090e50b308505100900105428a0760520021920720001f71e70b40091eb3215181e428c1120002301c518317d15210908f08b056,
0x120617d1190e55ca5c81d225f15404004c15915f5c75c62120352200640391b82280232e511215a00f0411102431bc2404b503b0f806e0ef0f500c5c55b95b615e15b15828c23711a5ae00024023008e07535e00207001e18b02d5c900020517d,
0x11cf2681e428c5ae00023017d1090e608d5ca5cc00017d1231191090e50b30850510090010780023102f715a1e22660f50184dc04200c15910e0f004000e1541511062681e428c5ae00023017d0b308d0860510090271d41d004002f25f208000,
0x100206f00c0ef10a5ae0002071231090b305200900102f30e3111471fb02d18e18b01e07307000206f00c0ef5d05cf5ae00023017d1231191090b308d0090015ce5cd5cf00023017d1231191090b308d05100900100c2b32fa15a0181590401d2,
0x10702681e428c1492060002301181090b30870510080241c41c22bd2ba3111fb02d23e15018b03b01701e49410607307000e0020f60f006f2681e428c1525d22605ae00023017e1231090b30480090013111fb2ba02d1c21c518b02401e073070,
0x10175d50750025d420602f0002302071191151090b308d08705104600901815f15a2a72b300e1511062681e428c00023011510908d08708605104603a2381c40430241502101c201703010614b00e0162a71471e002d02918e18b1e201e2f7073,
0x10f55ae0001f71db0f10cf0590462a700e15f10930b30a5c302d2131d71fb0310273111ff1cf1485d611200f1104b50f800c5d35d22601d31525d12681e428c11a5cb5ae0002402301231191090b30090012ba35d21004323803a1c4024314150,
0x11e24942f70700020f606f00c5d822628b0350522131b822125a03103903f0610640675d71e428c23725e11a5ae0002402301231191090b30090502631bf0410231ba23e0001db18515e0cf1dd0290412a62632e50501bf02311200f1104b50f8,
0x100023022b1dc1160f608d0704940025b106f04100c2635d80501e428c11a5ae00024023022b1f71df1db18516d0cf0b30092422f703b0020f606f00c5d95d81b80392262201e428c23711a1dd1e35ae00024023013a0f60b300903b5d91dd029,
0x11e428c23711a5cb5ae0002402301241190b30091be5dc0505dd24803d2252280355db1e31dd5cb20200024023013b1160f60b30092b802400c1c50ef10a4f42ec15515915304c04015d1571d341a0271ec1d705d2622832681e42081cf1e05ae,
0x143820a2041d15e015421204c03515f2200640180395cb2372280002402301e01c51530d70b308b0510095da5c60002402301391231190b30090010352204df0391be1b81ec5d841a26215a2a60f500c07806f0022f71e20295de20202f212200,
0x135557955d0620312115764385e220414a20d2011bf00023f2311e01db1c518717711a0f10d708b0510071c402403a31423b5c21500572a715f41d2601525185af1eb1d120a00022c1c518711a0d708b0511c402403a31423b15005741d2605af,
0x141d10800e10930a02d1fb31106255d1f60675e41485c807500200023f2311f71e71c518717715111911608b05100900702d58018a41d01e1081915c20521f84e135503f5c807500200023f2311f71e71c518717717511911608b05100900747a,
0x11be5ae0002301db0f50d05d61581520401595181eb05d1d51d25e620902f0ef06e00023022d1191151090b308b04600719105201e35518a1f600023f2311e710a0b35d615815257d0ef07500206e20902f0002301191151090e50b3046007580,
0x106e1480001c518b11911610c0d70b308b04600758041d10800e10930a02d1fb3112120352200675e55e41485e85e75e325d0605e10750025c807606e0ef05400c2430f603b23e15a0411e51e21df1dc02929228c1e42681bb1b8264285228050,
0x100023f1ea1e01c518b1191090d70b308b0460075af1d405d0401d51d257d00022d17d1191181090d708b05100703521222031155d06706b03f0581f81fb02d5ea20b00023f1c518b17713d1191161090d70b308b04600758041d56110930a0ef,
0x115b15f04104c1db26502933d1e50002321c51850f508b01815b15f04104c1db4305654675ed26a05e26407800206e00023f23122f1e01c51191090d70b308b04600704323821003a35d1c402410956115041d5ec20602f5eb25a1912852280ef,
0x103f31106806200017911610b00400111743000f04c1181e00605ef1e52935f10f51104b50f85f05ae00023f22f1e91c518508b04623e03b0412431dc5650291e605e00023122f1e918515f0f101815f15b04c0411de1db0001c51850f208b018,
0x11f91f805803f06b0684ca20d39d02f1d51cf1491460001750e70e609008205a5f300106403925e23700024015311610b00502d1f75c603f06425e03906042b29305e28c2595c818c1e61e300023b1531391231190f60cd0b405900902d1f61fb,
0x11104b50f844411115815c2352652a715f5f714e0171081522601d325c10b5ae00023c17e10b0d50af09005a0540234311ba23e00023c18b15e0d109008d08923d03a0571c420802402f3fb1d10275f61490002071751570e70d709008205a02d,
0x11c45f94c819006e1104b50f84441111d326025c14e0172663fd24303b5f81081141581171df04c2652a715215f2925ae00023c1e817e15f09005a0541d502739e2041d12013901ec41a15a0410684d903f1f802d14501614d39500243b02406e,
0x11141170f54441111581d325c2921540171525ae00023c1e717e10b0d609008905a24703d39d2494d139040f20302f15815420805723d03a1c414e26000017e17511910b0d609008605a39040f1d702f2080274c60571d51ea23d39d26303a4cb,
0x14d102f4c206803f25b0523fd2632a604124324003b1ba02341415a4e80185fc1140f544411115825c29215420805723d03a1c414e0171522605ae00023c1e717e10b0d608905a1d539d0274ca1d15fb06803f25b0523fd2431df03b04c5f815f,
0x13dd5fe1170f506e44411125c2921085ae00023c17e0d605a0544ce4d14c206803f1f802d4c92634c303b1ba02341415a4e80185fa5fd1141170f54441111581d325c15420805723d03a1c414e0171081522605ae00023c17e10b0d605a05440f,
0x15ae00023c18217e0d505a07502400210907600e3dc1081170f50ef06e4441115ae00022f0d508d08a05a41d1df15a3fd4ed3f90780720023f710601706e44415225c2925ae00023c17e10c0d50a10891df41d3fd15a0784ed0023f907018f40d,
0x10ef06e44411115215826025c2925ae00023c17e0d505a4d91471f80001c318417e17510e10b0d405a1d502739e2041d120139006801603f1471f802d18a5f95f71ec01841a15a1d326025c23560000e1062ab14e0171520ef444111601292158,
0x13dc15004201710c10600e5ff1c460429225c11a1170f50ef06e4441111521582605ae00023c17e05a06b0584c220d3fb01614d4e80183955f91f914518a02d6030414f01ba0232a64056020780240022ab3f700e15414e1066000176011140f5,
0x121007835d0021912890765f23dc0f506e25d29306060511a23815c01815d1582660422654120ef44411111720a05723b03a1501c42605ae00022f17e1750d608a05a20604302f2104e135d20a25a19107805705200223823b35528907603a269,
0x120a1ec05741a23b1de26515d03a4121561501170f50ef4441111582601c435529306060511a5ae00017e1750d608a05a5e85e45e707807200211a0ef06e44411125d29326604211728c5ae00023e23022d18717511908b05a00720602f0435e4,
0x108b05a00c1df41d3fd15a0784ed00207040d3f95d602d18f1452aa40f20602f1170f50ef06e4441111581f803f25d06060511a20805723d03a14e0176081521c42605ae00017e1751190d605a2bb23e02903b1e324305407660728a05228c606,
0x106060511a20805723d03a14e0176081521c426020d1d50271d16091d35ae00022f17e1750d605a0073f902d3fd4c91df39d41d0181581f803f25d06060511a20805723d03a14e0176081521c42601d50271d16091d307207800022f17e1750d6,
0x117e1750d605a4c24e801806b39d0584c91f90f544411115820805723d03a14e0176081521c426020d1d50271d16091d35ae00017e17510a0d605a4c24c706b39d2630584c91f902d0523f94ed15a60a0720020f506e4441113552931f803f25d,
0x10ef44411115215826029306060511a1f625960d5ae00017e15c0d605a1df41d3fd15a0784ed00206e00022f1ea17e08904600707060b40d5d502d60c20805723d03a14e0176081f803f1170f50ef44411115215826025d06060511a1c45ae000,
0x102903b1e32430001f81c715f0f108d23e2bd03b2435c801e18d2ba03021004320602f0f506e23820a05723b26010801714e03a1520001e718717e15b15911d1151090f104602d18c40d2f707060e28a05228e05e5d520805701723d1501170f5,
0x130a5c861125d2691de06004241260511711a1141581481d70271cf1d30f506e31423d05720826015610c00e1080171520ef0001e717e11610908505a0464df1be0350232201b755d2125f331106720200023f22d20f17917611610b0d12bb23e,
0x11ea0504e801826415c3576156144ae24203b1bd1ba1585ae00022f22d1e918917e1610ce0af28405005d2641ea5874e841d26715f15604c1e51df02900022d1db1c317e0f50f105e1e526a0290421de26500022f1c41890f54e16121f81fb02d,
0x106c0011f706806f0f01521d32601d11d400022d1dd17e1781551390ea0af0480010352124df31120200022d20f1dd13911600103a2381c40430242101c22062ba02f33c1521d32601d11d400017e15b1551391150ea0d30b20af04800305d284,
0x14441115ae00022f1e918517d08b08905a15b0184c74e84c206b0f54441115ae00020e1e817511a08f05a03a60f1c400017e1570d605a04226a11505e00f29311900023e22f18905915061701733b10600e5d207118e01e18c20002d02f33c618,
0x11115ae00022f1f818517d08b05a41243061d4671170ef4441115ae00022f1f71e918517d08b05a4ca1d326304004115915c61e15a15700017511a08c05a0034e84c20f54441115ae00017511a08f08c05a00304015915101801715e1555f211a,
0x12114390310650625795765e35e220420d2011140ef25a1e12410750020765e75c806e44411111a28d28905428a5ae0001f71ea1db1c518711a08b05a1510170401551595f03dc01802915b1dc04123e07603b0021e32430781170f50ef06e444,
0x105428a5ae00022b20f1f71ea1df17d15111905a5812841f81fb02f05002d5ec5ee35e6221d225f2651541ec04004c38c15915f1140ef25a1df2622a63fd0f50750020765e75c806e44411111a28d28905428a5ae00022f1f71ea17d09008b05a,
0x11be1b70502e55ee1141170ef1df2622a63fd0f50750020765e75c806e44411111a28d28905428a1eb5186235ae00022f1f71ea17d11908b05a1d53cf57d20302f20b05843906b0655790ef25a1e12410750020765e75c806e44411111a28d289,
0x128300022b1f71dc1c515f0f108b43843921103106506257957620420d2016251eb5186235e75c82622892411e12a60543fd28d28a25a62062111411a0f506e4441115ae00022f18517d08b05a4ff0653cf5731d557d20302f5ea02d1fb06c624,
0x105a06b41b05858120b00023f22b20f1db1771161090d122403503d2115410312220620395795766275af2041d120d2011140f51e426623625d0602925e75c806e44411111a26904226811728c5ae0002301f717d11a08b05a38c1ec31005d262,
0x15ae0002051f715f11910c0b308507f30a35f06e0ef14d01614600020511910c0b308507f0462ab5615ea1c310907330a02d1fb6291485e702f5c857506e0ef29325d23644406062811711111a11428c2925ae00023022b1f71db1c517d0e908b,
0x100023f23010a0b362c2081481545e804c2851e00505e91be5d800c06f00207001e18b02d1e45c862d28c5ae0002301f71db1c515f11910d10908b05903b0f624100c05406e0775ae0001f715f00a05424107703b0020f606f00c62b07001e18b,
0x12301f71db15f11910a0b308b0590f600c03b5d85d95ae0001f71db18515f0f10cf0590f600c03b5d85d91b803906400115c06801803f5cb25e2371f662f62e1fb06c1e45c862d28c5ae0002302101f71db1c515f11908b0595e729306028c292,
0x15c603522006403906042b00023d23b15313d11910a0cd0592125c603522006403906042b22811811205000f1be1b81136311dd29302956546700022f1f71e91db15f11910a0f10595c60645db0395e91b863115c0185df5cb23762f1e462d000,
0x11566361c003014714d0162061491bb1b81f614510d26926619118e07115215800018a18517e11810a0d00b214e2f401700018f11f0d30890870511c02f403023b14d05701620920614902f4e91d42610002291dd18013d11d11908907f051212,
0x163823d05720520802f63726015210d18e00018a18517e11910a0d00b20630315f55df5e75c828c6115f11de04c1bb1b826926619118b0711581ff02f6370001c718a18517e11910a0d00b22204f603903f23725b5e75c805228c6115f11de04c,
0x10024ed07001e1c218f1915ae00022f1ea18112005100b5f15f05e94e82831ea26926615f1e01bb00022a1e91c818a1850d01575180401eb63505d2852280002291e01dd17d11d11908f08907f0510301c02100240431c423903a2ab14e017156,
0x11090735ae00022f1ea1810d405102f2094e90571d426104023b1522f46360002291dd18f17b13d11f1190d308905105723d20803a02f23920614e63601726015263a1c014b03015615f0002291e01dd1c811f11d11905110900e0240f007400c,
0x12260620500314df2252222282131482021ff11610d2661e628e29405e2695ae00022f1dd18a13e11600f32e4d423655d0391162661e629405e26900022f22e1dd18a15515111600318d38f01e01618c14700018f11910e0b107f0f000c00e4ed,
0x11dc5f004115c5180001c51810f90f508b41263e15d1570002291dd18f18b13d11f1190d308c0512830504e92851d700022e1dd13d11606f63c00c0304ed18d14c2f701e01628a19118c14705202d2591f603f0691fa0012ee06433e6411bd262,
0x10735ae00022f1eb18f18111f0d405139519000205206e21063f07300c0430240f02391c42ab00e03a23d14e10605701726015241204015d1576451eb1d405d4e926228320820510d2661e626a28e05e2696436425ae00022f1dd1dc18a116029,
0x11e01dd1c811f11d05102d1f91f805803f06b0683a200023f20f1dd17513912510b0d164864700022f2291eb1dd18f18117b13d11f0890510432382072f463e0002291dd18f17b13d11f0d308905100206e39500c1900f00522aa00e63f1c3109,
0x110a1b863402311a25d03f25e1f61bf22800024023b1e011910a0cd5df5da0002402301191090b300900106b06905803f1f91f600020f17710a00101e19118c05202d2591f664a1463a101620414a20d20163d1bf18d14b03028e294000234229,
0x12a62e565064f5df62d28b19205225a06803f5bd11a25e2371e428c1f61f900024023011910a6312401b803b0391bd1ba1b70001f715f1550f10ce0591b86310391bd1b764e2641e429223711a5bd28b05225a03f25e1f628c0002402301e0119,
0x10b408f04800405726123b0402f41071522b82b915648c04c4e815d1572681e40f00002302071c518f18111f08f08c0482b915204c04015d1571d46450271eb1d63231cf0001df1c51871811521160f50530042215de03902f0643395c65db029,
0x123618f06903f25d0602921f628a05219262f28c5ae00023f2301f710a0cd10900e2f410723b0170571532610401d20271d705d1581eb0185186535122092061d002f6522b718f28a05219228c0f60645c20f02680002301df1c5181155152119,
0x10231bb1b75ae00023022b1df1c516015208f08b05310900e2f410723b0170571532610401d20271d705d5122092061d002f3231581eb01851815a6545c23243c206b20d00164c0640391b93190230f60f023f1bb00c24162d06e0545c82681e4,
0x13c20641b90231bb03b0f61b70001e716d15d15211911709008504810900e2f410723b0170571532610401d20271d705d5122092061d002f32300120d18f06964c62f5bd32100f25d1190605cb1580181e428c2920645c226823f1114440f51b9,
0x111a0b308b05100902d2f164c3230680011f80695b223c05725f0401d302720a1d120d6575121d539d1596562250352842270501b931902323f1bb03b5c20f60f006f26828c0641b722015a23e2620002301c51821520480695bd0015c006b02f,
0x126015815215a2620ef5c824303b0f523e06e28c0002301c518217e1231191090850460015d61cf2601581520275af0ef06e1d600023022c1191090e90b308b04618e33a01e23b0700570022600755af5e243820a2072041d10001e01c5187139,
0x155d02f06220000023f2311f71e717715112411908505100965a1d405d0401d51d25ce65b62f5e065915404c1e02125e90355c80232282852431bc2e503b06e0ef0f500c65826828c0641b722015a23e2625ae0002301c51821526306133115d6,
0x128a5d42f75e802f65e65d22003529325d22828506005064d1be6325d81e429215a2620ef5c824303b0f523e06e28c00023018213b1190850590461f85f302d55d06762b4e12081480ef5c806e00023f2311f71e71771511191161090850464e1,
0x105d0401d51d230e14702d18e18b15201e5d40730705e824903d22320303502f22265e03965c26629325d23604262f06011711a65f26829215a0ef5c824303b0f523e06e28c00023018213b11908504665a1d405d0401d51d25ce067355052152,
0x10002402301190b30092b315a15766124903d20302f65e29325d62f0602681e428c29222022300023f2301f713a1190b308504665a1d405d0401d51d230e14702d18e18b15201e5d40730705e80ef02f00023022d1191151090b308b04665a1d4,
0x10011fa15706702d01803f6515cb25e0602360650391b915c0235d91ba23e5e903b25a1e32430525c819218c6642262202681e428c2920f506e00023013a1190850461e22f70290021e30786626631e428c06e00023013a1190b308504664d651,
0x11561cf1ea04c2b34e815d1572681e428c0002301c518115313910908f08c0850462ed2491d705d1ea3084e815706701803f6515cb25e26825a05219215c0411dc0291e31e423e03b2435c806e28c0f50002402301391190b404605820b06c2b3,
0x10392493232ed00166806c0581d420b0402b326828c15c0411dc0291e400023022b20d1df18117d17b1531391090f50462834e95e91be5002130393450640002301df1531391160f50e90023452ed21324903505d2241d64340271d4040152017,
0x121265e0295ce6632a65c866a29325d2361e428c0f50ef06e1d31d602f1d000023e2301db1811191090e80e50850460010391b93090233221e21ba0705e902903b0021e32430781e428c0f506e0002301f81db1811531161090465e928350005d,
0x10002302291811511191161090850460392222ef03538c2242852491ec43405d1bd28366b02f1d61d00272681e428c23606066c6652921571d200023018117c1191090e908504600166664d06e0002402301391191090460502631bf04157e1dd,
0x166715c6450411df1dc0291e35c862b02d1fb61824903d1eb2842481e428c06e23606066c66529214820820200023022c1811191161090850460016456671eb15c05d0416431df1dc2270290351e322265e0391e428c23625d29306066c665292,
0x11db1811691391191151090e50461df6450291e35c81eb66105d1d70271d21571d02b302f6702681e428c06e0002302291811191090850460401591d32ef66d0272852491d705d66f1b706466e1cf2681e428c000230229181119116109085046,
0x11fb66f1dd02d06702962b4e12a65c866a2081486722832471d56711e428c0f50ef06e23625d29306066c6652920002301811191090850465d92645e903b0501e32432275c80356612251d703d0271572031d02b302f2681e428c0f506e000230,
0x100501715615204c04015d1575181eb1d405d4e96430002291dd1c513d11608f0851fb31102d06762b4e12081486612855c805024322721203b66026223e15a67329325d06066c28c2920f50ef06e6650002301191090850460501bf263629041,
0x114d62f01622765114503567466506e0ef0f51e428c00023018f13d1190e708508104626704c64415d0002291dd1c518f13d11f1190d308c0512836750502270352136761ff0001df1c515313911608f085005062001031345000153139125121,
0x11d705d5cb1581eb0186451d02062092681e428c0f02831df1e53191bd2b71e20f615c0411dc2620002301dc1181150f408b0850481530406481d20271d705d1581eb01864567828305015c3190411df1dc1ba23e02903b0731e32430025c8072,
0x106066325b5c805207728a15b2b704128c2921dd1e30f60002301811231191090f604818f5e76516532fa67a15c0411e51df1dc20620902f2681e428c2620002301dc1191150f408504810900e2f410723b01705715326118f0405e71d22fb027,
0x117d15e1151090f50e90a105723b2f405715326120620900018011f1180d305160160d41d1586255f258724324026a4441111df0291e605e5ae00023f23122f1751621190f105a00f1191120600232371b900023b1560cf0595d35d106703f25d,
0x118f2f332714f1072f20f000c32d14618b5ae0002091c518717d11510c0e908900b01614939002f4ca00f1d626332e05d04125d06828526403f32f1471f802d25928c0002291e81c518111510b1090f50cd05702d43632f2591ba0001e81df1c5,
0x10f00420172b926715604c15d01815815268468333d2082ad5ae0002061f31e71c518718110c10908f6821531d426104020825f0002061c518717d10c00b28e05e0521e428a2b305400c07806f20825f5ae0002312061f31e718718110900c01e,
0x129303f05e25b28e0526862ab0ef44415611111a04c00f2682651156851f714623b5ae0002061f31e71c518110c10908f0572bf2aa18f0242f74ed63f28a20823b0ef00022f2061ea1e71810d708104602440d07307000206e0f55d500c10d10b,
0x139005061f2636260414f01bd1ba6880161471fb06800022f1f71c518117d17817515111510e10b0f50f30f208105a0572645f04b361f20102f20c05806a0010660391b802311411a06800022f20f1c51781751511150f50f20cd05a05706025c,
0x11f828e28b0161471104b50f85ae0002061ec18b18810e10b0810466893102ad0f51104b50f803f1f85ae00022f1f71c518117d17515111510e10b0f308f08105a0461c02f40302bf14d18e01601e14518a20823b00020610a0b3089081051285,
0x12ab0ef23b1104b50f81e42925ae0002312302061f71c51871820890460071ba4b10232842631be3a206300106a3cf05828524920c20339002f1ea61f4e801815e68b57115906804003f60525c3d40601e529311a11405e00f26811520825f1fb,
0x10e904601e0702ba0021c207502410923c1c400e03a10815020823b0ef06e0002061090b308a0462b328c1e420825f00023020618718110904602f5e35752e525d1b81120605d800f5cb62a0185af1591d41bc04003b41d26223e15a20825f0f5,
0x15cb62a65c67469018b19101e0ef06e1104b50f81db26224303b23e0f51fb18c5af15b01815a5ae0001c518718217d11510e1090e90af08f08504602f5752041b85b15d85f26261db2622401bc24303b23e0f55af15a00022f1e91c518217d115,
0x11f71db1c517d17b0f108b08704669115407004c68d1e002d2935e962f0605d85c85cb62a29228c2680186905af1591531d404015515220825f06e19118b15a1db26224303b23e0f50002061820b20880462116590312e506211257900f4b2201,
0x10422666945c828c26823b0ef06e15a26224303b23e0f500023020618211d0870464115d865111a62f1f968f41d1d369365c25f15a1db2625c828c06e24303b23e0f50002302061c51820870465e91e05d82a762a2f25af1531d4040268000230,
0x11db00020618217e0b20466332072ba33a1c20241c403a15001710910600e2a711500f20823b0ef1104b50f82621e002946769569218e19124303b23e0f51db5ae0002072061820b205904633a0242071c463203a68f15001710910600e11710e,
0x11f806002d25c1f619118b00023f1891760b205502d1f91f805803f06b0684c220d00017515f11a10b0f808f05a15e0186901591d404069769569215a20825f19118e0002061820b204606060511a6962602935f169569218e24003b23e0f5191,
0x146c05868c1f81fb02d69b20c20014902f69969a11a11400f1ea1154e804201826615e2080f50ef1104b50f819118b6981531595ae0002061c618b1800b204600243b07240f68a14523b0ef06e1104b50f81495ae00020618811810a08904646c,
0x10016052850680603d42ad39003f05246c69c69a6981910f511411a11100f1104b50f81592030572092611d50271d002f1d45ae0001eb18b18918017911911510b1090b20800550460014c326303b5a51ba06602300143328906806006a05203f,
0x11bd28311400022b1dc17511605a15a62560e4ed07805200219007001e69d06a68c05805701620c20914902f1fb1f814718c26806e10810e00e0ef10c00f1104b50f81152615ae00018918818011911510e10b1090464c326303b3a00636803cf,
0x11104b50f81155ae00018918818011910e10b10904615a62604124003b1ba0232631be11400022f1de17d15f05a4e81ea62663a26405000022f1dd1db17d11d11908f08907f05a0514f01ba0410232631be0001f71de1810f30d11be4d402305d,
0x169f6771eb15e51801815115711a4441112261b80231bd11420b5ae00022f1df1dc18918117c11608f05a0554ed07046c01e06069a25c69f2626a16a21d626014c0270570161cf20814869e1591d42611f814718c2680f510800e0ef10c11a00f,
0x100022f17d09005a14d46801602420f14c1c100017d11e1160d707f0514df6354d40404ee6a463a1154122650ef4441111172832026465ae00022f1dd1dc18818117d11d11911608f07f05a2f718c4ed28a02d46c1fa06005825c2591f606906c,
0x114c1c16a811a06e1104b50f810b00e10c0ef4441115ae00022f1dd1dc18818117d11907f05a05d1d71eb0275181d215704067f1c003014d0161d014902f6a50ef4441112836a75ae00022f1dd1dc18818117d11d11907f05a15704062615915c,
0x16a302d3f925c06026929305e28e05219004001e1d207257d4ed00243b18e1c111a06e1104b50f810b00e10c0ef4441115ae00022f18818117d11e11911810905a06029325c05e3f928e39864739507220914d1c34ed00202f01602443b6a620f,
0x110b00e10c0ef6a20f54441116a718f0306aa02f14814514b5ae00022f18818117d11908005a0071bd32f2ad05005226628568c6a339002d3f91171104b50f844411114514905726120902f1485ae0001e91dd1881811801751190b308f08005a,
0x105268c2590576ab23d04002d03a1d218b1911c430e01e43b0730706ac23804321018f14d0306aa20920614902f14b1481451171104b50f86a20f54441116a75ae00022f18818117d11908005a05e29328e06005225c2596ab0401d257d4ed11a,
0x11581526ae10b41200e26510c11411a1170f50ef06e1104b50f84441115ae00022f18818111905a18a3956aa14d00202f01643b6a614c1c16a16a96ad6a76a20f506e1104b50f841226511710b00e10c0ef4441115ae00022f18818117d11905a,
0x11585ae00022f18717e05a0080163fb14d02439560d1902590520754ed00206e44411128e05e2690426af1172605ae00022f18117e11907f05a0070164d114d6a03954674c81902590780523fb4ed00228e02443b05e61b29314e060017605260,
0x16af1176a76b214514902f1485ae00022f18111908005a0074d13f94306a02594670520780726b04ed0026b115811406e44411128e05e2690426af1175ae00022f18117e11905a61b02414e10b0172f23dc0730760f50ef444111266042117152,
0x118b1912a601e0780720f51104b50f84441112661e628e05e2690426af1176a76b214514902f1480706b35ae00022f18111908005a00c1b768b68102d3f91d525946757d0520780750724ed0020ef06e1104b50f84441112661e628e05e269042,
0x108005a28a2f70520001eb1e70b300828305005d2641eb6265181570401d41d76a20f54441116a75ae00022f17d0ea05a1bd32f05028539002d1104b50f84441111451485ae0001e81dd1c517511910b0f508005a32f2851b739068b25902d052,
0x105e2696b60426b86b26af1170ef4441115ae00022f1dd18111905a4e86261ea2644e90506426466a76b600022f1dd18a17d11605a6b52596b718c02d32d6b46b31481452661e628e05e2690426af1176a20f54441116b66b25ae00022f181119,
0x16a21be6bb11411a0f50ef06e4441115ae00022f11905a0750025ee2f71df5c828a38e2591f65f167e29306060562624324005003b26223e1db15a6ba11a0f506e4441115ae00022f1dd11905a64767f14d0162061490401d20271d002f6b928e,
0x105a15a01804139d2401d503b0271ba1d31580236a22631be1140f54441111d16bc5ae00022f1de05a6101c41c16011505e541d2652f71df5c861528a38e2591f61e61ec5f167e05e24324041a29325d03b1db15a0601bd1ba1b76b2605158023,
0x160105e61b3a129323b1d50600570276052601d315815211411a0ef06e44411120120d1d120420a6bc6bd6be5ae00022f17e05a1df41d3fd6015f161b29323b06005760526015862624324003b23e1db15a11a0f544411120a6bc5ae00022f182,
0x124318c0720542f70764ed28a25a1140f544411120120d1d16bc6be6bf6c05ae00022f1ea13905a20b32d05843561c64a28925911411a44411120120d1d16bc6bd6a76bf5ae00022f1e813905a64a3f925907205200263f3f70241062ab01728e,
0x144411128c2660422686c31175ae00022b1f71db17d08b05a6264e82641ea0503a12266c26a76bf6bd2046bc00022f05a3f964a25c06029305e19228e0526c16c011411a20120d6bc6bd00022f13905a20b05832d1fa02d64c3451b80231ba03b,
0x12831d511a06e4441111e428c2690422686c31175ae00022a1dd05a6745c21d110802741d1d34441112660422686c31175ae00017e1090e508b05a5d95e903b1e32430f54441116c35ae0001f81db18505a0401511d467462f62a6285c811a06e,
0x10294dc1dc0411bd2626c858711a4441111e42690422686c31175ae00018517d05a0401511d46745af62f6286c45c86c511a06e44411128c5872690422681171e46c35ae0001db18517d05a0401511d46745af6286c46c662f5c86c5587264050,
0x122600022b1dc17d11911705a1d204002767f1d000017d11f1180e90d30516691fa15102d67423606029211a26423e18c6b700207806e28c28b05424103b2400f54441111e20291dd6c91e46c35ae00022b17d13911910905a6746556281e3154,
0x128c6c36c75ae0001dd17d05a20b05832d1fa02d64c34520d2016cc6cb1d705d0ef23625d06029211a2262ac23e15c26818f18c6b700207806e28c28b05424103b2400f54441111e20291dd6c91e46c35ae00022b2291dc17d05a69f1f602f6ca,
0x120420d20144411126604226811723625d0602926c311a6c71522606ce5ae0001dd11a05a1f66992b332d02f43467f1d40404e81575181eb2486cd18f6b700228b0782ac05423e2411e205003b0292642401dd15c6c90f50ef06e4441112681e4,
0x11e42686c30f54441171111145ae00005a15a41d2b161b5615c215114e1066746d06cf6ce4441111e42660422686c31175ae0001dd05a23e03b2a52435c860d62f1f611a0f506e4441111e428c6c35ae00017e10a05a64c68e6943450573a120a,
0x128c1e428406e11567d11815c1dd0412e51bf0231be11200f1104b50f80f52636d25ae0002301de10904614e01703a23d1561c40572bb2a52601581520002051f818117e0f40f10461d539d6c60186d01586c958724003b1ba0231be6d1269042,
0x122b1eb1df17d17716d15210904600b32c32d32302d0011f806911200f1104b50f80645ae6d200022b1df17d17a15210904600b05820b06c2b300115706701803f5cb25e0602360650393216d31fa02d18c25a6b705200228b07802931032468e,
0x13fd2a60786d622503522003928e25d23605e32e33d22728411567d11824103b1bc1dd0412e51bf0231be11200f1104b50f80f52636d46d25ae0001de1c517d10904632c32d2ee1fa02d18c6b725903f6d500206e11200f1104b50f85ae6d2000,
0x114706e15000020711510e1090d308a04604323821003a0301c41c100018f15b11b0d601710615300e04010e15704201826615e1556d70ef11515c0412e51bf0231be11200f1104b50f80f52636d25ae0001de17d10904602d1f843503f259052,
0x126a10e61a0420ef11511800f1104b50f86d25ae00022f2071891151090870466d902420607502f00220a07014b05701e30a68f06e15018b02d6da0002071151090d30b308a04601e0702ba0021c20750246d914b01620614902f20a05768f18c,
0x102d11200f1104b50f86d25ae00022f2291eb1c518111510b1090f504619068740d05723d03a1c414e01715604c15d01815815226000022f1f31c518b18117e15f10c1090d608f0571926db05225903f1f702d6da01728d10910625e05e00e060,
0x125943505200263f0730246dd6de10b2b928e26a04c05e2662696dc1cf0271d705d1ea4e815d0182601d31581526d86d41dd15c0412412e503b1bf1bc02311211500f1104b50f806e0ef0f51be2632846d25ae0001de1090464ed6b705218c681,
0x103f2591f76d25ae0001e81de1c518b17e10c10952203906a06505857920d2011f71fa00023f1df15111a10c1090cf1d10273c21d523e39d2bb01803943015d23604c06067d2b91181151be1521581d36d200023f22f20d1de1c518b17e056053,
0x11dd0186141de15d26904c05e26726a6e21be15828928c6d20001e81de1c517e10c1090650394ff5003cf20302f6e11cf0271d705d2641ea0414e815a15f41d04c56123526510c06004211911600f6e01be2632840f000c6df1d31fa28c06925e,
0x10394ff5003cf20302f1cf0271d705d1ea4e86e101826415c6e423506061a2661df6e325e25b06903f28c2591be2632840f600c6df1581d31f76d25ae0001e81de17e10c10924239303b23e04100022f1eb1851831610f363124228305439d1e3,
0x117e10c10900207707005401e28b19205228d05e29406025c03f6e661a1e41e13242661be26306f00c6df18b1f76d25ae0002291e71df1de1c611510c10908f0650394ff5003cf20302f6e123506025e06900023d2291df17a11510c1090cf065,
0x106c20b00102f06551003967d25c0672271be6d200020d1de17616915111942428b19205228d57f06025c03f6e611900f1152b926704c6e71cf0271d705d1ea4e815d0182641dd15c1be2840f000c6df1521581d32601f76e56d25ae0001de186,
0x120b00020c16913b11900361404c1161e61df00f05e6e41182926ea47c25e25b03f6e93c21d10272471d524239d15f03b01823e15a0416e81fa1f71be2630f600c6df1581d36d25ae0001de17e10c10923603906067d6d200023f23b1510cf058,
0x16146154ae6ed14802f20c0586ec1d11d703b02723e1db2832471d504139d15c2272630f61d32601fb29206825a03f25c1f811600f1185ae6d200023c1de17e10e10b09004814e5ba39819000020715d11910e10b0b007f04806651000102f06a,
0x105702f23b20603a6d915001710600e1c410a0241c203015226000017e11d11b1150d30532414f00540774673d000200022f1e91860b300b0071500176d910602400e1c25d203033b07118e01e06f0f000020718f12311b1090b30af087048001,
0x115d0af4e80180000f708f08d1064c001715003a23b23905704320a20702f14901620e14b6f118e01e0730760706f01cf0271d705d1ea0414e815a0186ee25a03f29225c26328406f0f01521581d32601f814718c00023c1de17e10e10b04820a,
0x128c03b6f45d904115c6f32831ea05d1d70271cf02f42e10d10a00e14e1061581d307619101e0705ae00023b22b18317e16111710b0cf0b308605300b0084ae0292e51e505e29431906061661a1db5ae6d200023b22f22d1e918918318217e161,
0x104320a20702f1500176f515226020e6f107318e01e07000023b22b18317e16111711510b0cf0b305300b00832e00f26611625d6f403f1e328c2590544942421ec03b41a23e15a15807619101e0706d25ae00023b18318217e1791610b3008494,
0x105300b00705e29428d0606f061a1e426602904c2bb6d200023b1c71c31861810f50b308d00b00701614914b6f76f11cf0271d705d1ea6f315c0416f618e01e0730701581d300023b22b18317e17916110b0cf0b308305300b00803a23b239057,
0x12471d504139d15c0186fa01e0710026f867d6f218c1471f81fb02d6eb2601d31581522271be26328406f0f00f600c6df6d25ae0001de17e10906011957f28d6f000f2681152b92676f92b704115d15a0770026d200023b1831610b308d08c087,
0x11c518211b1160d50b308f08304814802f5ba6fd6fc15124704039d1592271fb1f80001e71de17d15d15510e09004823c0575b220a25f1510001e717c17915d11a04806a05851020c00020f16915513b11806a05851020c02f1486ed1d102723e,
0x100023b1e71c518217d17911a0b308f04806057f61a2671e510d11504c44c00e5c21541066d200023b22f1c518208f08605306057f61a2671e526811504c44c5c215410d5b000e2391090430242101c203014c0162051480f023e6d200023b1e7,
0x105d2476fc1d002f7016ff3240186fe23e1db15a2272632840f01fb1f814718c18d19067d1be6d200023b1de18217d10e0d50b004800e10710c0175bf0f00001191150e90b008e08908504814f0175b07001530406fd5b42070f00f623e01815a,
0x115500023b1c61831610b308f05300b0070186fa15e70410700e10606f0f00f615c00023b1861830b308604800757f06028d61a6f026726811504c5c206f15410d00e1060f06d200023b1c51860b30860480072687005c27021530401d20271d7,
0x14b703003a1c21c502410910c00e14f1070f018d00022b20f15513b0d50b008e0880850830481482f301614c0301c202410900e15326114f1070406fa1570180f00f607414718d01e18c07100206f00023b18317d10e08f08d0480070186fa15e,
0x101e18c07100206f6d200023b1de17d10e0480074b82f020a20770914801614c0300f018d00022b20f18715513b11f0b008e08508304805d2471d76fc5bf02f00022b20f18715513b1191150b008e08504805d2471d76fc5bf02f14801620714c,
0x10f00001e718717915d11a08e08504805843a20c70902f00022f22b20f18718515d13b11911510b0f30b008e08504870920520a0434b823903a4b721070a26504c15615001770870770670515c04170367d2271be2632840f00f60741fb14718d,
0x115143a0406fe15970e2410414670546f03d01f725a03f29225c70b19001e18c1f81fb22726328407107700206f0001de17d10e04800714870c5ba70d26515401844c1fb1f819015a00022f22b18518215d13b10e10b0f30b008f0484b85b220a,
0x111a10c10908f20b2f10581d120d7100401591f71fa0001f51de18517d16110c09005300b04c6141161df1e600f6e405e11829247c6ea25e25b03f6e93c21be23e04126315f24739d6d200020d1f51de18517716111909002f14820c5ba0586fd,
0x16df6fb1f73242631db7126d25ae0001de18211510c1090e908f0312110624385796e123570057f0172671e510704c44c00e26826511510c6821530402f120b05820a2041d120d2011be28406f0f000c6df6fb1f71fa3242631db5ae0001de182,
0x156223a1c54f410700e10c04226a05e47c11625e25b00f03f11825c1482082056d200023c22f1f518517d17b17715d11610d0f105300725c70003f0176e611910728500f00e05d26811510c1d56820271532611d004002f2f11be28406f0f000c,
0x103f71570067d7141be1f723e3241db7127110770020f60f006f04126306c05820b1fa02d70f6fb00c6df6d25ae00022f1de18517b1161090072253af5c06e92590671be00c6df23e0412632025ae00020d1de18517615511911610908520f043,
0x12631be6d25ae0001de1851161090076773192362201b70606ea25e03f71567d1be0f600c6df1f73241db71204126306c05820b1fa6d25ae00023b1de18511610c10908f0856ea5cb65c2920002301c51820cf08e6773192362201b70606ea25e,
0x10411be2632840f00f607700206f1f71fa02d70f6fb00c6df6d25ae0001de18510900710701700e15610c04c04261426a1e605e47c11625e25b00f03f11825c7181517161f723e71701815a32471102d70f0770026fb0f60f006f00c6df1db041,
0x123525c1be0f01f702d70f6fb00c6df15c1dd26471a6d25ae00023c1de11510900710701700e15610c04c04261426a1e605e11647c00f25b11803f6ea6e95493af22503d15124704005d1d41d720320071302f71971771201832471123e1db15a,
0x11151090486821532610402f111532c00f1191b70606ea1be28406f0f002d70f6fb00c6df26471a71b6d25ae00023f1de1c511510900700e10c10704201746526715623d04c05715e5cc6f32091d51ea02f6e66146e111911625e00f03f118292,
0x132426615e71e1be2631f702d70f6fb00c6df15c26471a6d25ae0001de1151090071920526f028d05e26871d25903f25e29471c06f1f702d70f6fb00c6df71a5ae0001de1c51151090070182fa5cb1e405e33d15c1dd2940002401e71c5187186,
0x106f20871f6fb15510c00e1070f000c6df6d25ae00023f1de1090880076772202366ea32e11800f11604226a05e33d6d200023f22f1df1c51871160f50cf08f08500503020f18d04355923a00018d15c11f00b00703f2596e66e761a1ea1e46f3,
0x11551072840f00740021f71dd26471a20205820b1fa14a72014d01614814602d70f6fb20571f06f00c6df5ae0001de10908800700f3211b71196ea06029228c1e47211be26328415c1dd26471a06c05820b1fa46572014d01614814602d70f205,
0x11570174f472346572006c14d05801620b20520814871f2641dd15c71a1fa14602d70f1be06f0f000c6df6fb5ae0001de1090070010646526ea7175cb29215e0002301df1871160f50cf08e0530053233c56e928c03f05e25e29472233d10c00e,
0x12250013af32306425d6ea67d31932e11811200f11604229426a05e1be2846fb33d7260767250f600c6df1db23e0412636d25ae00022f1de1c518718511610903b24223e0540411e31dd0001f31831610f629472105e72433d26504c15e018156,
0x12840f00707260767250f600c6df26314820220b15c2647285ae0002301de1c518711610902d71118c0182f771728c7271e20291db15a0411be06f0f06fb7260767250f600c6df2635ae0001de1c51871851161093216fe02d2591fa03f2ee069,
0x102d4b31fa11205800f06906c06311672104229428e26a05e72926415c72833d5c21be0f07260767250f600c6df26320b6d25ae0001de1c518711610903f25e6e96ea2ee24905d1ea6f372406c14a0580161fa1f714602d18c4b929228c1e41be,
0x100e10a1060240171c51534f404015701815c0411db02915e1551df72b2080f06fb0737260767250f600c6df2635ae0001de1161094651c501702415610710a04c00e26510c72a0f000c6df6fb0737252085ae0001de1c51161096b725918c03f,
0x105225c25900023d1eb18b17605525903f6e66e71f702d18c01e2ba23c03a1c21c502410a00e14e1060171530401ea1576f301826415c61a0411e41db02926615e1551df1be0f06fb0700737260767250f600c6df26372c6d25ae0001de1c6109,
0x11890f50850536e15cc2351d50606e625e03f72e2640417131f702d19218c01e2ba23c03a4651c21c502461a2671591d410d10a26811504c04000e5c215415114e1061be2630f000c6df6fb07007372572c72d6d25ae0001de10908657f28d060,
0x128e31911205e00f2691167300f00707260767250f600c6df26372c72d72f6d25ae00022f1de10902d32518c18f06f0f06fb10d32c3190f600c6df26328411200f72c1166d25ae0001de18a1090b400e10c10704201726715604c61400022f1c5,
0x125a05228b0541e20291e47260f600c6df26307672528c73205d1d728402f1d173372c5ae6d20001de1090cd1590402f52f106f0f06fb72c26802d18c2f71e20291e47260760f600c6df26328c7327255ae0001de1090e902d32f18b6b701e731,
0x16e423f35724203b00023f22f22d1eb1db18918517f16115d0535c36ea1b773422503d20324702f05d1d11d773302d18c2f71e202929228c1e473272c7260767250f600c6df2842631be5ae0001de10903f25e06706051211932c31967d2921be,
0x118517f15d1150f30e90d10555a543a06a0581fb02d1f71e503f35525b73629225c06054920c20002f1d41d11b71ba1161192641bf2852280501bd7350f00f600c0f84b511000f1125ae6d20001151090ea0ce0401516157306141e605e1df47c,
0x125c06011900f6d25ae00023f20f1dd18517f15d1150f30e90d10550271d31d50403a16fd20402f3a22000635a500143a06a2897263f93fd1e302935724219206803f25b6e429223f03b0f600c0f84b511025c06011900f6d25ae00023f20c1dd,
0x16e40291bf35724215a04123f03b0f600c0f84b51101ba2640501bd73573725c29206011900f1125ae6d200023f1151090f30ce0271d31d50403a13a26fd20420102f20c05873828972602935724206803f25b6e429223f03b0f600c0f84b5110,
0x15af6151596147361e635505e1e51df73a29225c0601b71161192850f035724215a04123f03b0f600c0f84b511000f1121ba2640501bd7357375ae6d200023f1151090ce70d70226515444c0181591537391fb02d4ae3f92893fd19225b7261e3,
0x102f73c1590185c271728c26805e1e51df0f023f03b0f615a29425e0002401dd18215d13a1150f40e90cf0480271d31d50403a16fd2040001e71dd17f17915d13a11a0e90481900524b21f725a57906203121143820420d20102f1d00271d505d,
0x11871810f308f08905170d26515444c01815973c02f73e28972602973d03522103925e23773b73715a35704124223f03b0f600c0f84b522826411311005000f1bd1ba1121b77355ae6d20001151090ce54920c20000024015113d1181092035c4,
0x118417816111800f6d200005705532d5ae00017d11510c0e904600b3275ae00017d11f11510c0e905100b4945ae0001e71600b30af4ae5ae00022f1e916015d0f60af42b6d200023d1560cd10600e01710e15504233d26905e1e40292ec000233,
0x110a0f16316d20001f71db18515f0f10cf61a6d200023e22f1895f46d200023b1531391231190f60cd0b40095d86d20001f71db0f10cf0464b55ae0001a109f4af5ae00023d22f1e91c515d11a10b0f10af04500c5ae00004704542f6d200020b,
0x128a7510f61067480170ef1077401dc04115a51815915329425e00024018718518015f11a0f900207062d01e28b19205225903f1f718b4c006f24103b0f60001e917915f11a08904f04867d6d200023b1560cf6336d200022f1f71e91db15f119,
0x124103b0f60f006f29425e23b05720a00024020718717b15f12311a11510908704800162d5d228b19205225903f1f742e10a23b05720a0002071f31e917915f12311a10905200b0012be28c1e400023018718117b1151090481e402905e2b728d,
0x11bb1130231bf26473f2942371d120420a0002401e013d11a11510968f0175c86115d528c1e42676dc0420ef06e00020720618918715f11510908d08704600207062d01e28b19205225903f1f718b42e1c403a15001710600e75428d05e75323e,
0x128c1e42681d12832620002402301dc11a11510905d1ec5af41a2601570572b368e1d120a2832622681e428c0002301dc11a11510908d04668e69405e2662697567487550572601581520407521d20271eb1d62124380352200641150397461b8,
0x11f703f25906f1900001e91e81c617b17912311a11510904800125905203f28b1f70544c01e132424223f7511060171591531550001e91c618017911a04805d1d61ec02741a1d215700022917c0e908d05d1d61ec02741a1d22fa7537487585cb,
0x17552601520402421592b733f33d75c1f703f25925e26221234522103522620128d05e7590507577352940f60002401e818717b13d11a11510904815003a01723910604300e23b20e5d20576f126004075b15520720a0f007133b18e01e18c02d,
0x133d04115e15b75a75e1d128326205e75905075773529400024018713d11a11510904826004075575b15524204c0541de1e128b2be05275d25e26221234522103522620128d26704226905e75905075773529400024018717b13d11a115109048,
0x134522103522620128d1e505e75905075773529400024013d11a11510904803f72e1f728b42e0541e124214e0297510172671e015629328d1e506f10a10700e0f00002321c817911a05504f04804c15615e01775a1510002291c317c0e90871dd,
0x12941d100024013d11a11510904015326075a0176dc15e15510600e10e04211574611074a0f80ef00022f2291c61891151090e90461e10290542b70775d228b19226005204075c75b04c76176010700e26511510c75f0f60f025e1d1283262212,
0x10412ad1dd0002291c518117d0f60e975a04015b1590412ad1dd32e74611026074a6dc0f800023d22f2291c51891811151090e90870466dc2601525af6271de15d1e304c33d76326704211574611074a0f80f574876226905e759283050757735,
0x111a11510942e1f71c403f03a25915023b2412be41d05775a03b1de26515d26015824204c7662b71e07670f606f1d120a28d00023222f2291c518117911a11510904876110c04c32e33d61429326900023222f1c517911a0f504875a04015b159,
0x105425924203f76a1f742e0001f31e917915711a0d500b01715010603a00e1c410a0001570d608705300207062d01e28b19205225903f1f718b0001e917915f10c00b32e74676611015274a7650f87487681d129326900023222f2291c5181179,
0x119223f1bb05203b2892411e107673573f06f0f60002401f41e91151090482b70770290021e107676c76b23b05726004075b0f60f006f74875a76315e1557692691e528d05e75926228305022876420a1d173529425e00024011a11510928b052,
0x10771e224205476f29425e14920020620920c02f76d06f0f00f676e0002401e91151090f10481d20405ce15415904c2ad1e00001c518117d1231191090f60b305100900105e28c1e505202928b1e30002331f81e90f171d2683246f015c3a7023,
0x16f15d26ef18e14b06a01e01605818c1471fb07307002d00276a07724225e14920020620920c02f76d06f0f01db26905e1e47712940002401f61e91151090481557706f15d26ef18e14b06a01e01605818c1471fb07307002d23e00202976a03b,
0x173573f29425e20002f76d00024011510904810c33d00e1555d26ef07114b06a01e01605818c1471fb02d1f703f19025905228b2b705477205e1e41db77176e29425e14920020620920c02f76d0f00f60002401e911510904873010677000e155,
0x110e6dc04226928d05e66c74c22006473e1b822874e2e52621db73f29420020902f76d0f50ef06e11511874611074a0f87487741dd1e30002401821151090f60231bb3a703b23e67c02933815f15c0182fa5cb1e426825905e03f28d25a7730f6,
0x129423720020902f76d0f50ef06e11874611074a0f87487741dd1e01e37750002401151090f60b302d76a18c0720001e917915f1090b474c77022006403915215500023b1811551531231191090f60cd0880510090401d21d45ce6905c2155152,
0x176d73573f0002401151091556dc33d26905e29420902f76d11574611074a0f874877477900024022f1151093fd28c7775c87782a67751e325e0f506e7487740002401151090f622633974e06a1de1b806577004c7761551526dc26905e64d73f,
0x12bf14602d18c18f1e428c0002301191151090b467b0505c23191df1dc2680f00f60002301dd1191150f40cd0481082f400e07314e10600267406e0ef00023018f11f11910904600b3190502431dc2265c802966366c28c1e477a77906e748774,
0x10432071d177e28c1e426807218b2bf14602d18c18f0002301151090b40231bb3a703b23e75315c2f12f50f60f073573f07202d18c2681e428c1d177e0002301151090b40480231bb3a762d23e5c867c1e31dd02977d74877c20002f73573f072,
0x102973f18f02d18c0f50ef07600206e07226674d1e626a05e29306011874611074a0f877b7800001151090f10b40462a56dd11074a0f823e03b2430f500022f1f81f31c518b17e10c1090f108f04603b23e2432a85c874506e0f574877f2aa238,
0x10f208b32c1eb2646455f01570401d47441526364121de1db78226a1e626605e74d29306011874611007374a0020f806e0ef73f77b0722bf14602d18c18f7800001151090b40465181571eb04032c1d474478115c04123e31903b2430541e21dc,
0x173573f77b00023d17711510933922606a5d90011b806506903b03903f23f23525c04106074115c74d01826615e78402f1d11d72f11571f71db00023f22f1dd17c16111510c0f20cd05300b05d2831eb05051826415f5f004c1de00022d1dd1c5,
0x173f77b0001151090b43382b91581520001dd18717e1610f40cd0531d47440401526364126477851de1db2bf14600023f22f1eb1dd18b16111f11510c0f20cd05305100b22605033902f1bf06a20d02300141b1b806506903903f23525c060741,
0x10181eb15c6450412622830503191df1dc02973573f15715106f0f000017c1611151090f50f10485181571eb04032c1d474478815c0412620503191dc02978726a1e611510d05e74674d2931197860f60f07487837801f702d19218c18f072735,
0x125d06274103103921157e1b84381bf22474e05003d2832475af75a2041d120102f30e73573f77b1571d200020f1f718517d17c15f11d1151090f10d308d0832620500413190001dd1851831610cd2fb1156817461167305b514702d2f11d705d,
0x105e7261e67351d215124103b0f525d29306011874611074a0f877b00017c1611151090f604602f1491d101602714b1d36f178c1471fb02d18e18b01e07307000262d15b23f78b1e31dd78a0f006f73573f7891d200017c1611151090f1048579,
0x178f73f77b00017c1151090f50f168141f2f732c2830021eb0506d30786453192a61e21df1dc02978e11023e74a03b0f806e0f574878d73573f78915725f00017c1611151090f10620315792115764381bf1d60500277582041d120d20167415b,
0x17480232430f61bc78f1511d215773f77b00017c1151090f103106221157943857605073500023f22b20f1db17716d1251090d15e35ee0750025e90762e52620542a61e21df0297891572431bb0ef06e7480f611525d2930601187461130231bc,
0x11090f505774875875315b05e78b1e61dd73573f2620002311dc18717b16111a1151090f605e1e675802915b1dc7480410f62402620002311dc16211a1151090f115e7586277911d60272041d120d20167405e1e679029325d0601187461bb113,
0x178620d11606f0f07480f874a11074611806079777b0001dc18711a1151090f17967951df02979479311574629311979226200023e1dc11a1151090f17482be2b30001e718718117b1151090f118b01e68119073f7892832620001e81dc1c5115,
0x106811829225c78606079720a20d20173577b7897922832262620001dc11a1151090f10244fb1c318e42e01e2891900001e91e817b11a10b0d50b304f00b42e76b23b05726004075b15576905e26a28904279679228326220a29225a1f741b068,
0x17484f625a0681bc0f878674102374a11911311074626811510c73f78922626214920020620902f79a0001dc1881151090f123b42e0572412603a70401dd75b02976946735528b05279910a00e10c7980f006f7480f874a1103a241b7461f725a,
0x11e56ef05e74826a0f804274a1161107461180605d214b25d06a01603f0581471f81fb02d07118b01e28c19025979679b20c20920620014902f79a26277b7897920001dc1151090f14673d00290702b76ef07710714b5d200e01606a0f0147339,
0x122f1151090f11e605e02928c1dc7960417922641152930601187461130231bf05079c73573f77b0001811151090f105e1e675302923e1dc03b3190f67921bb1152930601187461130231bf05079c73573f77b0001151090f1048770029155152,
0x120a2041d120d20166179f15a79e0ef74879d25d0601187461130232851bf05079c73573f77b7890001151090f15ee5e307500207001e1912665f174d7892641bb11525d2930601187461130231bf05079c73573f77b0ef06e74879d15a79e000,
0x10230412281bf26473573f77b1e11db1e41de7a00001e01151090524ed19007001e18b6de7891e628e05e2931ea6f315f04c26674d0601187461130231bf73f77b1e41de15b0412641db7a00001e011510904668f0170575d52601581525af791,
0x174600274d11918d07078601e25a1917357891db1e406f0f015604c1de7a00001ea1c511510904820f64964b63c0526816821d42610401522b90f006f7487a11ea6f315f1573dc04c5f028e26a1e626610d05e74d29306011811574611315b23f,
0x115604c73f7891e11e41de7a02260507a27350f00001c511510904805228e79505e11633d73010c1061e40507a27351e004c1de7a00001e91c51151090530507841d71576cb04002f2612072f34b714c14f1522ab0302b902463f63c11507410d,
0x16ef5d214b06a0163392092062001497891e12260507a273515574173f06825a14702d1f778674d2667a51e47a00001181151090520483d00540700776ef5d214b06a01633920920620014902f1474c002d1f706878674174d10d10700e7a47a3,
0x17a273500011510904842e76b23b05726004075a20a1d10002291f31e917f11a10b08d08705300b26005704023b75a75b42e20a1d102f7a610a1e12830507a273506f15e25a1f802d1f778674d2667a51e47a00001151090520483d0054070077,
0x174d29306011874611074a0f87487a90507a21e41db7a078977b7350001151090540773d00020706ef14b06a01633920920620014902f7a815301710600e7a714702d1f725a06878674174d26615e1557a50f006f73f7891e11e47a0283226050,
0x107800207001e19106e28a0f511274611074a0f87ab0001ea1db1c51090b30465ee5e32e526215a2944ed05e25a28d0f50ef11511274611074a0f80751e105407800207001e19106e28a00022f1ea1c51090b30464ed6b705279528e1e626605e,
0x16745e215415d04c5dd15b15f0290413102a62627ac7ab24003b2411e105407807500207001e7aa19128a0f50ef06e11574611074a0f80001ea1c51090b30465e36745e115415d04c1e05e905073525a28d0ef1150751e11b80231bc03b241054,
0x102d00218c18f0727ad73514820b7aa28a28d0ef06e11274611074a0f80001ea1c510904623667606021366c4e92262831d40500403196d31dc1510296741e47352081ff7aa11211874611074a0f81e323e03b2430f50002301f8119109046005,
0x11e410605e00e26726a10e04226615e1df7af11574611074a0f806e0ef0f57351cf1ff7aa25a28a28d0001ea10904620f64b6441ea6f315f04c78443002915b1dc31964305064264674d26a32e05e7ae06c14a1e32430580160541fa146073076,
0x11ea1db10973c5d91591b86f30395cb23779103557e41b1ea1d62120624e90270312041d120d2011cf1ff7aa25a7487b028c2641bf2280507350002301ea1db11a1097915dd5de3a71d62122410270310545c81dd2041d120d20161102967428c,
0x123f0233191bf0002301f51e01db1610cd1590403242605c215123f6ed5b003b5d92101b803003922018d23761823920f01e61206764018c03f02d41b1fa06b05814820b7aa19125a0f00f67487b02681e428c2641bf2850507357b100023020f,
0x111610e0f10cd08f0480422671163387465b832106406f1e428c1df7882680f07353191dc0f600023022b1551521090f40e90cd08f0481bb03b6ea5c31ba1b77b302d1fb7b27b122805073528a0f67487b02920002301ea1db10923e2b703b5e9,
0x105803f1fa25e02d0607b623639f7b52480621d703d0314df22522221367515c5c20413197881df1dc0292b71bd2622262837b429228c1e42687352021ff20b7aa25a28a0f00f67487b00002301ea10930018c14706f0f00001e71df1c518717d,
0x11ea1090cd0730247201c54f41d376002714d1d70164df14603502d2211f803903f10710a23572e00e06074111510c74d6140426462262837351482081cf2022057aa25a06f0f07487b01e626a28e29405e7b728d0001ea1dc1090cd00106c067,
0x111911611305003b7461bd1ba1121b77b929428e26a1e605e7b70f60f07487b028d28a25a7352087aa0001ea1091ea6754e815f78404c5c22660421157464300291131dc0233192282851bf0507b87357aa0f00f67487b01e626a05e7b728d000,
0x105246528b7304671df6150292082057aa7ba11628506f35724203b0f61ba2640501bd73526510a00e10c0f07480f874a11074611200022f1881090f50ce0240731c571446515110a7301f800e6151df03f10c3576e472e6140426ea28526423f,
0x11121ba7bc00022f1881191090ce38e3f95c33981d10272601d304015114e1481cf7aa1b722874215932404c1e026523f3571923934671e37bb7ba2640501bd73524203b0f67480f874a1107461121ba00022f1881090ce0860735590241901c5,
0x12390435b22077bd7bc25b3931904677421e37bb2057aa7ba2640501bd73524203b0f67480f874a1107461121ba00022f1881090ce38e3f95c302d5ba1487aa1b72281907421923934671e37bb7ba2640501bd73524203b0f67480f874a110746,
0x11481cf7aa7ba00022f1090ce38e3f95c302d5ba7bf1482057aa1b722828905476f3577ba25b1923931e505e26a0427be1162640501bd73524203b0f67480f874a1107461121ba00022f1090ce0852390435b22070001e718d17915d11a085048,
0x10f010600023d1e81551391090860480730245591c500018d15c0d50af00b38e3f95c33981d10272601d304015944c15415114e7c01927423930291e505e26a0427be35704124223f03b0f67480f874a2282641161100507461bd1ba1121b7735,
0x17aa7ba7c110615115400022f15d10908605e28e5030527c322605074178b31974d23f10d03b00e0f60f07357ba7c110600022f15d10908604825e03f0606192350640392210354df1d70271d34657c21902597352081cf2022057aa06f10a00e,
0x106e0ef0f57357aa7ba10615115424123e7c500022f1090860460730240026dd43502d1f804003f1d425d4e938e32e63b15f2941e61db1e104c05e5f164226626904211574646702311010e10b2431bc24074a00e03b0f806e0ef0f57487c4735,
0x102d62d76a28b25b0527c37352081cf2022057aa7ba06f10a00e0f010600023d15f1551391090860480730240026dd43504002d1d41f84e903f63b25925d5d905232e26415f28e1e605004c05e64264626626904211574611010e10b74a00e0f8,
0x122f1dc18916010904805428b2420527c77c32260502647c874174d10d00e0f07487c62417c51067357ba7c100022f1090861b85d90392262207c723f04123e00023d18515e1551090860480392210640356184df1d70271d34657c20701fb002,
0x12350630390312212121ff7aa7ba00023d15f15513c10900b25e03f0606192350640392210354df1d71902590270521d328b4f40541571501e101801732415e15573015c2b778b24223f7352081cf2027aa7ba7c90f00f674174d7c1226262000,
0x10f600022f18910904815304001775a15515b7667267cc1d30271d74df0357cb24103b7ca2622262837351cf2027aa7c906f0f00f674174d7c100022f1dc18910904804015376001715573061400022f22918917d0f50e908505376a5f525e060,
0x126429405005e6426462662697357aa7ba7c17c97487cf00022f18a10967563b15f04c4301dc0233191bf26426a05005e6426462662697ce0f67357aa7ba7c17c900022f1090482200350397cb1b823f0233192281bf0507cd74174d7357c106f,
0x115e1557667cc1d302700022f2291891810e90e50850536182200640391b80232851bf7357417c11fb02d30a10900e10e0421150ef77725e06074d7d011874611074a0f87ba0f51487aa06e7487cf00022f1e010967563b15f04c15d0235f21bf,
0x12261ff7aa10e2670001df1dc18c13d1090480392210640356184df1d77d22262832e50507d11fb02d30a10977700e25e10e06074104274d7d011811574611074a0f806e0ef0f57487cf7c97c17351481cf2027aa7ba00022f10904015375a017,
0x12621d14e97aa7352832120352262692660422687d30001dc18b13d1090f908510600e6740ef7487d410e7d31d14e97aa7352830001df1dc18c13d1091bb7242a633802967c0f62681e428b05228c7d37ba2621bd1d14e9735283063031212035,
0x129225b19228b05228c7d37ba2832621bd2492226437351d30271d77d71cf7aa0001df1dc1c51090f57482a60f04dc5c21547d62660427d51eb05d4df7352027aa26828b05228c7d37ba28326200022d1df1dc10964558767c15c7486756741e4,
0x14e905d0412282852647d92622262837357aa2681e429225b19228b05228c7d37ba0001dc1095dd02915e1df7d81d60271d77d71cf7aa1e47d30001df1dc1090675c03f97bf02d7057b674824115c0f52f70540412a61e21dc0297662052681e4,
0x106022002d64d03576a07721206223f2b767c04129225b19205228c7d37ba2642280507da73506f0f60001811191090f604810e4dc00e1541066740ef7d30001191090f304630806715103f67425d74806067c64d02962d2121d115b1dc23f035,
0x17dc14828c2922642280507da7350291e47d31d30277dd1cf7aa0f60001191090f30480402601516ed5ba02d5c36ea3af7431bb03b23e7dc0f67487db1d41d11487aa29219205228c7ba2642280507da7350291e47d30001090f30ea57925d1fb,
0x17de0f629219205228c7ba1bf0507da7350291e47d31d60277dd1cf7aa0001090f304815901873c5b423e15a25b05228c7d37ba0f64382040507da7351d60271cf7aa00018211a1090e90480401511595ba01802d5cb5c36ea3af1bb03b23e15a,
0x11e565c1df2f71e219205228c7d37ba15a0411dc7e12640507da73500010904625d7910605db43820420d2017db06e7487e01d60277dd0291cf7aa1e429219205228c7d37ba1bf0507da7350001090f325d7910605db0772b77df43820420d201,
0x100008018a7e30000b01f67e30001765c36ea02d1bb5ba7bf03b5c20f60f07487e223e65c0411df1dc7e12282640507da25b05229228c2687d37ba2051487aa7350001095e55e325d7411125e10397460751b811300274b06e0ef7aa2681e428b,
0x11df1dc0291e365506911203f74625d2361190606512921e42680f00f67e37e400023011904815c65404100165c0646ea75062f06903f25d1df3191dc0291e36551e40f61127461190606512927e37e40002301190cf0481f97e300020c1457e3,
0x11581527ea10902f00e26a1e664626610d05e74d29306024111811503b7461be1bb1130f00f67e900023f1dc1190d00481eb64505d1571d70406cb28326267f14d0161497e60001dc1c517d1180f50d305167715c22677d78b5e91be7e85c2319,
0x11167305c22837e400023f22f1df1dc1c51871160f50cf0534124302f27886e01527ea64726a11510d05e74674d29311906025b23503f03914d06806501633920c2061490f00f62262621bd7e47e67e700023f22f1dc1c51551180f50483dc2f2,
0x12625007eb2267e700023f1df1dc1c51190482844df05d0351d72210270391d32354650607307c211910d10a74600e11510c7ed2052021cf20802f7ec06f0f07e92835007eb2267e500023f1df1dc1c51190f504803f06925d72132e39d746646,
0x11d705d24803d2052021cf20822502f03533922106503923506074d26615e1557ef50006f0f07e92832262627eb7e57e700023f1df1dc1190482024df02f0353392210650391ec23541a06015d29315b39d04c05e0412ad1e01e61dd7ee7e9283,
0x11e51df7f215a35704111624223f74603b1125d902306f0f00f67e97f12641bf2857e57e400023f1e01190cf0483fd74228b0296e423f35724203b7e500022f18516115d0f31bf7f00237eb1bd00023f1dc1190487c276b4f414e1d37d275a027,
0x115204c7842f21094300293dc00e26a1e626610d05e74d29315b1dc06031924111811211503b7461be1bb1137f32282850f00f67e97e600023f1e011904820502f7c21d04f40275cc1d505d10710a5af00e6151511061d46147307361e635505e,
0x11180f50f20536cb6476e010d74674d11906023525b03903f0651d74f64ff05d3cf1be2841db26704c1de20320614d14701614906c05820c7e47e77e600023f22f2291df1de1c51551180f20531c20246cb1c102f63a4e91ea1d44e804015f157,
0x100023f22f22b1df1c518b1160f50cf08f04806903f72125d10632e11500e74610d1167e400023f22f1df1c518a1160f50cf08f0531167307461511180406ea1d41580640276f35121d51ea7f51d01be15c0411db26300023f22f1df1de1c5155,
0x10401511d41587300276f31161d51ea7463cf1185007507f62031d002f7f826715c04c0411de1db0f07e91be2632840507f47f100023f1c51190f50f204805d1d71ea0276f31d31584f47c210710a00e15110c7300427f72051cf20806f0f07e5,
0x11de1c518b1191150f50530650394ff5003cf7fa15f40f56123504c14e10c06061473004274d20306c05820c02f7e67e700023f22f22b1df1c518b1891191150f50cf0531585406f32471ea14d01614902f7e600022b22a1191150d508f08904f,
0x12840507f47f100023f1c51190f504806900103f32306425d6ea32e11874611661404c15f7f87e400023f22f22b1df1c518b1160f50cf04805d5121d70646cb6ea7501096e011800e74610d1167fb14d01620c14902f1be2847e600023f22f1df,
0x102926615e1551df7fe7ff2842631be0507f47f10f67e97e700023f1190487c276b46514e1d37d20272051cf20806f0f07e500022f2291891811160e90870481e57f205e5d91e61dd00022f1db1610f60cf7fd7fc26a05e1e50297f90f07e91be,
0x11ba2637f204115c6f32831ea1e505e2947e300024022f22a18116111908d1ea3cf6f326415c0411db0297ff1b80392262203397472030687e700022f1781611551180f308d0650393395003cf20302f8001d705d1ea6f315c2350410601db74d,
0x105e2948017e90001c61190485d97f21b82640393cf2262208044df28424805d1d780080326915520202f80215e1e505e29403f25e2378017e90f67e40001c61811190480640395c62212120352377e300024013d13911911874664e1130505d9,
0x11190487c24652052087e500017d1160d508600b8044df3cf28424805d1d720280002f80380223703f25e2692647f21db0291e510700e10c33d74203b0f628d80605e2948017e90f07e57e400015d11908d04815c7f201823e15a80515e0f61e5,
0x17e906803f25e80180624123e1ba8097e67e77e40001191150483cf3392037fa02f8085af1d44e804048c15880710a00e15615110c04c73033d61426415c7427f203b06f0f00f623728d1e526905e2947e906803f25e8018067e77e57e400015d,
0x105d1d70278031d31581bf80802310a11300e74610c73032e33d06f0f00f629326905e2948017e980623e1ba8091cf20280a0001190f50487fa40f15628414e10c04c05015c73033d6143cf22631904172633974720302f0f00f623726905e294,
0x11b82205d90352242834df03d7d22021cf0f01d120480c23e00022f22d1dd18918515e1551160850488044df2261ec74f38c1de15d26323f04c2ad7261e31e080b20280a23e24180980628d05e2948017e90f67e30001190488044df3cf284248,
0x17412ad7261ba23e2417491de15415d26928d29304c05e1e31e01e61dd0f62041fa05820d80c7487e57e700022f1c50f604515233c5af1d61d106b05820d80c7e57e37e700022c17f15513911508b0481b85d903922622000018515e15513a039,
0x16f31572831ea0407cc0f00f61d120480c81174d1db02900022f18917f17d0f50f308d0487308100f081174800022f1c518904502410a33a00e14e1060f020733b14c01614a80c06f7e57e600008604805043862780f80e80d1ec38c15926323f,
0x11be1b82241ba7ff03d7f22832475af1dd75a15781304026005723b81415301715e1551df81274d0f61d120420a80c81174800022f18904502476b33a0f020733b14c01614a80c06f7e57e600015708704880e4387410501ba2637f204115c5af,
0x11923221e202906f20120d80c7481e428c2928167e37e47e50000f504504c15f4306f315b1dc1ea3193a10501be2266ea34506464c25d23632e29426a11811281005e7462662691168150f620120d20480c7487e300022f0451bf57e050039741,
0x11bb03b65c23e0f674828c2928167e30001c51820457171bb01803b39e65c23e7660f62011d120406b05820d80c81681874815d04c1e08177e70002291c504523b05781426015220a80c00017e0482263455e92366ea06006425e64c03f25a052,
0x10412b70f620428c8161dd1e38175af15728375a4f415001781181823b8141551d180c74815e81b7e30001810454385db62f0505c82630770412b781a2838195af15d04c0f61d120480c28c8161dd1e01e38178187487e30001c504525e6ea5bd,
0x100018874682300005511082200005874a82100009f0f881d0001a206e81d00000a0ef81d0000520f581d0001600646ea00125e0691bb7bf03b23e81c23881415581b29228c81681106b05820d80c0f67487e70000454385db62f0505c8263077,
0x103905e64e23729415a2621b80231bf2e582881f8257e68267e382781e0002401822605af05743869820a2041d15db01e6515c85e965528c15a26224303b23e0231bf2e581d8207e57e382681e00023018211882400023c1128240000ce115824,
0x17e68277e400023f22f1e016d64c34520d20123625d7e300023e13911a2895c805401e28a1915f129306082982824326403b2e523e1db8207e581e82782600018202476b33a23b10905700e26015210e14c5af04201657626920a2072041d114a,
0x10646ea7502841be35526674d06903f25d1e626a05e29306081f82a7e68277e400023f22f1df1de14d64901620614902f82b20203d2483a105d1ea6f315f15741204c5f043002926315b1dc04122828526435526674d1e626a05e29306081f82a,
0x126482e81f82a8277e400023f22f11f4302bb4121566361581527ea64714d01620614902f82b64622605082d35526674d1e626a05e29306082a81f7e68277e400023f22f1df1526cb6366471d714d05d0161085122061497fc02f32382b001220,
0x163914c01e01618f14d82f1ea6f315f41204c43026315b1dc20402304182c1bf26482e26a26605e74d29306081f7e67e37e582682a82700023f22f20f64964b3552282634121575f00291e61ea6f315f04c4301dc26a05e29326674d06015b041,
0x122911d11a08a23903a04323b15020e0570176f126015204075242c1eb1d643861822006414c0390161b820a20720414a20d02364e2851bf26423703f25e10610900e10e04226905e29483082581e7e57e68267e382781f7e400022f1e01dd63a,
0x11d74df7d22021cf02f80410600e10e04226905e29428333922605083106803f25e23783082a7e77e481f82500022f1dd11923903a04323b20e0576f12600401d21cf7d220a2071d110610900e10e04226905e29483015015382a81f82500022f,
0x12691e503f05e25e2372948307e682a81f8258267e400022f14c01683214a8341d27d21d183328305083110600e10e04226905e2948307e682a81f82500022f1dd0401521590177401e510600e10e04226905e29483082a81f82500022f17b089,
0x115310610900e10883681d81f82a8267e482781e8378387e38207e57e682500011e08a28c8360001e81e48360000f214c01683214a02f1cf0271d71d305d0401ea1576f301880215e1537307401dd15c1bc0410232842631be83510600e10e042,
0x165115615310610900e10883681d81f82a8267e481e8377e382700011908a24703d05d2251d76796cb2031d002f6771eb15c06964531904103f23615e15b25a0606111e32430526656511575c819214a0401c201e0162a802420f18e14c1c1156,
0x11d120483a8208368388267e300022a08a22082b6ea0605cb61174b15683a82783681e83781d0001db0cf08a24703d05d2251d76796cb2062031d014902f1eb67764515c15731904104006915e15b15803f6111e324325d23618f65506062f665,
0x16ea2262201e36558368277e382600023f13a5e96ea22622082b0607665cb15e75a04083d83c1d183a15383682782a00008a02476b33a23b05726015210900e10883920720a83a81f00017e08a5db5c86554381e30505e91be83b1d60272831d5,
0x12832bb04176f75a15f15c25a1d101803f6515cb25e29415715501715182082581f83683783882a7e47e383e00024017c02f67782b83f15c3190411dc06902903f1e324325d23665506015501782682a8377e47e383682783e00023f1170855e9,
0x17e383682700023f04067f15284001718f07300207262f84281f83e8208367e300023f0850271d705d24703d2251eb6796452062031d014982b1e384083f6550608411550171511d215783681d82a8267e382783e00017c6590505db0292635c8,
0x10001f825a8470001ea03f7e484600017725e84400017a2948440002342830504342272240351d42130406766d31ff20802f2062f414e8433191dc06907302903f00282b1e324325d23618f07283f65506062f84282a81d83783e81f8267e4820,
0x100e81f8528530001068510000502a784d82585000005401783e85000008515284f00008804084284e00017d15984c0001801e084b0001c874082581f84583e82a84a00008f02983784a0000f52a682a81e8490000f476f845837848
]

private theorem sym_edge_mem : (3, 10) ∈ E0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem proof_ok :
    (origClauses E0).length == 662 &&
    runWords 12 4095 64 stop proofWords (initDb (origClauses E0)) 662 false 0 0 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem refute (f : ℕ → Fin 3)
    (hE : ∀ e ∈ E0, f e.1 ≠ f e.2)
    (ha : (f 3).val = 0) (hb : (f 10).val = 1) : False := by
  have hP := Bool.and_eq_true_iff.mp proof_ok
  have hLen : (origClauses E0).length = 662 := Nat.eq_of_beq_eq_true hP.1
  have hdb : ∀ i < 662, ClauseSat (asgn f) (dbGet (initDb (origClauses E0)) i) := by
    intro i hi
    have hicap : i < 2176 := by omega
    rw [initDb_get (origClauses E0) hicap]
    have hi' : i < (origClauses E0).length := hLen.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact orig_sat f E0 hE ha hb _ (List.getElem_mem hi')
  exact runWords_good (asgn f) 12 4095 64 (stop_good (asgn f)) proofWords
    (initDb (origClauses E0)) 662 false 0 0
    (initDb_ok (origClauses E0)) hdb (by simp) hP.2

end PEqualNP.Outside.L_lib_28033

theorem PEqualNP.Outside.L_lib_28033 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 48), (0, 56), (0, 62), (0, 87), (1, 11), (1, 29), (1, 35), (1, 83), (2, 24), (2, 82), (2, 84), (2, 88), (3, 10), (3, 18), (3, 39), (4, 23), (4, 59), (4, 61), (5, 6), (5, 15), (5, 41), (5, 55), (6, 12), (6, 68), (6, 77), (7, 19), (7, 69), (7, 70), (7, 73), (8, 10), (8, 45), (8, 90), (9, 37), (9, 45), (9, 50), (9, 74), (10, 16), (10, 19), (10, 20), (10, 24), (10, 51), (10, 53), (10, 72), (10, 73), (10, 82), (10, 85), (10, 89), (11, 13), (11, 20), (11, 58), (11, 69), (11, 73), (12, 25), (12, 41), (12, 43), (13, 22), (13, 35), (13, 65), (14, 26), (14, 34), (14, 65), (14, 95), (15, 23), (15, 31), (15, 59), (16, 45), (16, 50), (17, 26), (17, 39), (17, 49), (17, 69), (18, 28), (18, 32), (18, 85), (19, 90), (20, 91), (21, 44), (21, 46), (21, 47), (22, 57), (22, 63), (22, 75), (23, 63), (23, 64), (23, 75), (23, 76), (24, 49), (25, 42), (25, 77), (25, 94), (26, 84), (26, 91), (27, 31), (27, 36), (27, 43), (27, 67), (28, 33), (28, 70), (28, 80), (29, 44), (29, 47), (29, 81), (30, 37), (30, 51), (30, 53), (30, 74), (31, 42), (31, 55), (32, 39), (32, 69), (32, 70), (33, 37), (33, 51), (33, 85), (34, 56), (34, 58), (34, 79), (35, 47), (35, 57), (36, 55), (36, 61), (37, 80), (38, 46), (38, 63), (38, 92), (39, 72), (40, 64), (40, 75), (40, 83), (40, 93), (41, 54), (41, 92), (42, 43), (42, 59), (43, 54), (44, 62), (44, 87), (45, 80), (46, 48), (46, 60), (46, 66), (46, 86), (46, 87), (47, 66), (48, 52), (49, 72), (49, 84), (50, 82), (50, 88), (52, 56), (52, 60), (52, 79), (53, 78), (54, 67), (54, 76), (55, 68), (56, 95), (57, 66), (57, 86), (58, 64), (58, 83), (59, 94), (60, 92), (61, 67), (61, 68), (61, 76), (61, 77), (61, 94), (62, 81), (62, 95), (63, 86), (64, 79), (65, 75), (65, 93), (70, 90), (71, 78), (71, 84), (71, 88), (71, 91), (74, 78), (74, 88), (78, 89), (79, 92), (80, 90), (81, 83), (81, 93), (89, 91), (93, 95)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let f1 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28033.swap (col 3) c0 (col v)
  have hf1 : ∀ e ∈ PEqualNP.Outside.L_lib_28033.E0, f1 e.1 ≠ f1 e.2 := fun e he => PEqualNP.Outside.L_lib_28033.swap_ne (h e he)
  have hf1a : f1 3 = c0 := by simp [f1, PEqualNP.Outside.L_lib_28033.swap]
  have hf1ab : f1 10 ≠ c0 := by
    intro heq
    exact hf1 (3, 10) PEqualNP.Outside.L_lib_28033.sym_edge_mem (hf1a.trans heq.symm)
  let f2 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_28033.swap (f1 10) c1 (f1 v)
  have hf2 : ∀ e ∈ PEqualNP.Outside.L_lib_28033.E0, f2 e.1 ≠ f2 e.2 := fun e he => PEqualNP.Outside.L_lib_28033.swap_ne (hf1 e he)
  have hf2a : (f2 3).val = 0 := by
    have h01 : c0 ≠ c1 := by decide
    have hne : c0 ≠ f1 10 := Ne.symm hf1ab
    have hval : f2 3 = c0 := by simp [f2, PEqualNP.Outside.L_lib_28033.swap, hf1a, hne, h01]
    rw [hval]
  have hf2b : (f2 10).val = 1 := by
    have hval : f2 10 = c1 := by simp [f2, PEqualNP.Outside.L_lib_28033.swap]
    rw [hval]
  exact PEqualNP.Outside.L_lib_28033.refute f2 hf2 hf2a hf2b
