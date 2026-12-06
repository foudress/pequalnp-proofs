import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27983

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
  (List.range 88).map aloMask ++
  E.flatMap (fun e => (List.range 3).map (fun c => edgeMask e.1 e.2 c)) ++
  [unitMask 8 0, unitMask 84 1]

private theorem orig_sat (f : ℕ → Fin 3) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2)
    (ha : (f 8).val = 0) (hb : (f 84).val = 1) :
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

def E0 : List (ℕ × ℕ) := [(0, 13), (0, 25), (0, 76), (0, 79), (1, 21), (1, 27), (1, 31), (1, 72), (2, 3), (2, 17), (2, 57), (2, 77), (3, 7), (3, 9), (3, 47), (4, 39), (4, 40), (4, 53), (4, 60), (5, 13), (5, 16), (5, 22), (5, 62), (6, 26), (6, 49), (6, 50), (6, 78), (7, 17), (7, 55), (7, 69), (8, 16), (8, 62), (8, 84), (9, 57), (9, 59), (9, 63), (10, 11), (10, 12), (10, 20), (10, 30), (10, 34), (10, 67), (10, 75), (11, 52), (11, 87), (12, 52), (12, 54), (13, 14), (13, 23), (14, 18), (14, 22), (14, 76), (15, 44), (15, 45), (15, 53), (15, 60), (16, 23), (16, 83), (17, 84), (18, 41), (18, 56), (18, 64), (19, 36), (19, 45), (19, 51), (19, 53), (20, 48), (20, 54), (21, 34), (21, 42), (21, 46), (22, 56), (22, 68), (23, 79), (23, 80), (24, 61), (24, 69), (24, 71), (24, 81), (25, 32), (25, 51), (25, 63), (26, 52), (26, 54), (26, 86), (27, 50), (27, 58), (27, 66), (28, 43), (28, 55), (28, 61), (28, 69), (29, 33), (29, 74), (29, 82), (29, 87), (30, 49), (30, 50), (31, 32), (31, 42), (31, 70), (32, 58), (32, 71), (32, 76), (32, 85), (33, 48), (33, 49), (33, 78), (34, 70), (34, 82), (34, 85), (35, 44), (35, 62), (35, 84), (36, 56), (36, 64), (36, 73), (37, 44), (37, 60), (37, 84), (38, 39), (38, 60), (38, 84), (39, 43), (39, 61), (40, 61), (40, 65), (40, 71), (41, 71), (41, 76), (41, 81), (42, 58), (42, 66), (43, 84), (44, 68), (45, 56), (45, 68), (46, 65), (46, 66), (46, 70), (47, 59), (47, 69), (47, 81), (48, 67), (48, 74), (49, 67), (50, 86), (51, 65), (51, 73), (52, 78), (53, 65), (54, 74), (55, 84), (57, 79), (57, 80), (58, 72), (59, 64), (59, 73), (62, 68), (63, 73), (63, 79), (64, 81), (66, 85), (70, 72), (72, 85), (74, 86), (75, 82), (75, 87), (77, 80), (77, 84), (78, 87), (80, 83), (82, 86), (83, 84)]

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
  db.length = 31 ∧ ∀ k < 31, (db.getD k []).length = 64

private theorem dbSet_ok {db : List (List ℕ)} {i v : ℕ}
    (hok : dbOk db) (hi : i < 1984) : dbOk (dbSet db i v) := by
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
    (hok : dbOk db) (hi : i < 1984) :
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

def evenMask : ℕ := 0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem evenMask_bit : ∀ u < 528, evenMask.testBit u = decide (u % 2 = 0) := by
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

private theorem lt_bound_of_testBit {P u : ℕ} (hB : P < Nat.shiftLeft 1 528) (hu : P.testBit u = true) :
    u < 528 := by
  by_contra hge
  have hle : 528 ≤ u := Nat.le_of_not_lt hge
  have hpow : Nat.shiftLeft 1 528 ≤ 2 ^ u := by
    change 1 <<< 528 ≤ 2 ^ u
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
    (hB : Nat.xor D (Nat.land D F) < Nat.shiftLeft 1 528) :
    AllFalse a (Nat.lor F (unitNegMask (Nat.xor D (Nat.land D F)))) := by
  set P := Nat.xor D (Nat.land D F)
  obtain ⟨u, huP, huv⟩ := witness_U hF hD
  have huB : u < 528 := lt_bound_of_testBit hB huP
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
      else if Nat.ble 1984 id then false
      else k (dbSet db id C) (Nat.add id 1) false 0 0
    else
      if Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 528) then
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
            by_cases hcap : Nat.ble 1984 id = true
            · rw [if_pos hcap] at h; simp at h
            · rw [if_neg hcap] at h
              have hidcap : id < 1984 := by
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
          by_cases hunit : (Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 528)) = true
          · rw [if_pos hunit] at h
            simp only [Bool.and_eq_true] at hunit
            have hpow : Nat.land P (Nat.sub P 1) = 0 := Nat.eq_of_beq_eq_true hunit.1
            have hB : P < Nat.shiftLeft 1 528 := by
              have hle := Nat.ble_eq.mp hunit.2
              change P + 1 ≤ Nat.shiftLeft 1 528 at hle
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
  (List.range 31).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))

private theorem initDb_ok (cs : List ℕ) : dbOk (initDb cs) := by
  refine ⟨by simp [initDb], fun k hk => ?_⟩
  unfold initDb
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp

private theorem initDb_get (cs : List ℕ) {i : ℕ} (hi : i < 1984) :
    dbGet (initDb cs) i = cs.getD i 0 := by
  have hb : i / 64 < 31 := by omega
  have hm : i % 64 < 64 := by omega
  unfold dbGet initDb
  have h1 : ((List.range 31).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))).getD (i / 64) [] =
      (List.range 64).map (fun j => cs.getD ((i / 64) * 64 + j) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  simp [Nat.mul_comm, Nat.div_add_mod]

set_option maxRecDepth 16384 in
def proofWords : List ℕ := [
0x10688508c8420288708e80030e5089a87706884c8c8420288748f00030e5109b8754c2990001f64aa990001d24449900014e3d299000106390990000e837e990000e235a990000d62109900006a16c98c0017616698c00062,
0x12728a5328003cc5f4aa8c20da0e02023629c1280d216294000dd97d26c25c0d14e2941001a23642a128db025236454001bb2fa3644b878084870ea8360522304480030e50c7981a0527504484200a8744700030e5107a81b,
0x12c650c9a8d91841dc368390948d9188400783106080a4ea6c4db8003cc5f4b18de1841b41c83925c4380b8131323c47700601e25c798e61240442680e2043a83085b0300049a0620ba1400d23b29c8942003a1842f0a318e,
0x10148ec6204046c1742501a22c85ca58144de6d88a0254ec5189ca2923c999328003cc61cbe9632883646106d0720e85e07801400c4107300056c1c81801a0d10a94b0940691b94d4ec6dc129140284701b27028c000f3187,
0x11b22704486d0aa00443a71050748e780030e5d0a20eb36e12812a152280d13794b0348dca6a13084874001872fc5106c89708a8d49883f02e2704c80612e2480880e2043a82d8180024d0311f20a00b9129f02600e93a8bc,
0x14788b49f144000608b389406e0ac008620bc1400d23a29a000ef97e12e00c028911180f41b0ff1f8000b49430bc06c0a11622a0b8129f33de6c0228392624b8878170263c07680f1e81348d060068004a585e000724cd933,
0x1330000cb92a24631c1b9241c60540691f1983241880b4103590521f000700cc04d07a0042f85e09a068c7947000734620970060a8ef90b0a404d1f1120007a4c30fb0da0203f0b200811841200106028181fe1800f102852,
0x10ae929100a5420000ec9c228a4c02680b19a3240a80d24438c001460f61341e81b2a45401b8351ca3894128443e828001c02724ac638b71420f4058d51a01100fa0c2f20c94180032e4ac918c716e0f418a0632c1101120d,
0x108e0f4038a714013c0da192a0000ec93c13a09d43287000764e11300f61341e999044a10ca0d606202c900cc000494648b70f80f429a5f2e815c0f2482e0001039ed37c2cc27a1914e0d4039511403800d80d2a63901b955,
0x14b25e06f8d1340294bea10000840980ce09e66c5382200e664518003b24b06382700e28c53a8409e6506b19b06202d44920198a294628b2aa15d2520b14a5f5080df4b2001081c22600f4060da18c0d4058e21940009d84e,
0x1044960cd84f520824ca0d81980c405a0e410358689a051e000ec99826048c6728b06a5547105751492825a8514001d0c0a714a5f5080003b2758de93025631c3d83d2a4a2c1ba8c1caa094228e2da0790fa0a2e212d46a88,
0x1096a49270dd0b09610ca0b24213c1899a3285b4689a0420a3c001d926048c670c801a3947003706a4886e015018330648c60163642624c0a65d40f21f2e2344d00003867009d8ce15e1f42185349a5d02601e49c5d8b7858,
0x11b0938bb00b0b03292c28a09e12d482882de089470d13402950828f24065505294000764980ce18ea11472935223445297d0007649812319c0dca98e5036034a78e006a370060c918c02c6c84c49814cab9750aea212421e,
0x118c02c6c84c49814cab9750aea212421e096a59270dd0b09610c84f334a55052941a26810828f000764980ce0989346c0530165d06501e5145c8689a0240a50b6a4e0b09602799a52aa3c001d93844c06705349a5d02601e,
0x12ea5c8638ca1b2001079ed37a4f45a09d084161270de0980306c8c7016324068e51c03681b8352a65412601b0a655cba8575109210f0d134084147a1a13c01c54a9714a000df13019c0dca98e5036034a78e006a370060c9,
0x13388684f007152a5c52a980004c06704206282c8f84b02a87c918372a838c0d80d2a03841a8da018378ca8580445d8b68c71943340020f37a4f4658b013a1081b9541c606c069501c20d46d00c1bc1612704c49887c2984b,
0x103c5dc2c29c4165c80020f3da714e119524e32c1a9501c006c069541ca000a513d13a12c29a4d2e81300f24e2ec001061ed38a2cc068e01c80d41b8db50c031448dd44082c2c04b2ee5c4b701e534a64650c71a2680bea8f,
0x1382524908ca0f60c90719808808903194000654939221960c907198088089031940624840a92206e87d0504b53ca746c0d519832405a9b5302844f00743467054a9751e294689a00004c06704441c818190313306541116d,
0x11b0001049ed3b449c200152444841b83143e82825a480ae978299755445b4112a11983600020f4127b4e094924232c201770b00794e00041e7b4e28b315e14d2f1750ae0792417009687c1b92202a484189952dc001049ed,
0x12e45bd528c61923555200041e824f69270800a4aa81b0ae55124aa3096a814f1990642884f80714e13d2c1700b0a894e0d51b0a900020f4127b4938b30800a5511752e014c25a5e49215caaa9d546a814f259434670648d5,
0x126432c2016e03c088b819a09613d248a80ae01caa89e14c844001d93824c8658b313c5b41101e3365c42784b14ea200395613e000f69d938232c598a00529602785814e3740380c13e3700da9d2aa15caa25e54614d50175,
0x15180d403a1915013ccd02232a0c51020b552a80660d5548368060df54c5e40f8cf2fc844530c60007b4990cb0800f4cd04f044865508352a85440daa854e331521781b40306faa6422298632a02f207c6797e1aa000f69c1,
0x1142a200395613e5bccb1990007b4e09971982801483123e8280a84b440491440372ac54c0da862a2a301aa8b13c01c51032332659550da0185e06faa65485e40f8cf1983185317e422000f69320800f4a9837036a18a889e,
0x106aa2c700a201a0c87220c06e111432072400c5569542a206ccb199000764cb8cc13e2743e84d07a0a50c04f06a2a07080701a2847183206e8349184402a8188f9512a8000ec9972564885107d09a0a4ca0315068281904b,
0x15608815799932c001049ed3b265c6607d09a0f414a070621108fa0c02a0c8918a206e01ca909e00065ca492b24a2783e82940e0c42220941812c1924914415c0395513cab956196332001049ed3b2704cb8cc0fa1341e829,
0x1044960cd84f14ea2c038003da764e38cb13a1341e82904ea9c0da202a8000f69d929432c5989d0521312724c0b014cbc175000834f69c71680d4a88e0036034a98e40005209d89d09aa24cc17a064a185083700e54c4faae,
0x12a42795b2b114c844650cd1ac36405aab0007b4ec93207a82c18aa123e054918371c60347099506a0890c19a2a85442781b15027d5a8004127b4ec9c71962743e84d07a0a418a0b24012d4321e06ead0b881e566ac8ca16d,
0x107a14d2f1750ae07924170096ae0bb8581ba0306d83523e3800a80d43e48c7200041e824f694827a32c3e84d08e088ca96d06207905972000708908cb1620549191f06e0c51020b32aaa01117533414c27a5e15015c03955,
0x13da7049e8b315e2842385749255425a9a2e000107a093824f4658b00840d4a78db036030ab0dd510160259772e2001079ed3824f4598b214211c18a0b32812c111712dc0789029a532a190f152194001079ed28c4f465842,
0x1368458632994905542ba5e0a65d55eabc4405501baba5729650d19c56e334650c7016aad0883353e6806882333e11cc30203045601581c3ce58021a4034878cae0560769151518131464cfb9fa0006c88b0c603caec0020f,
0x12587e0fd80036c4606301c2c056c2183b3cc78c1592a02c1a4330023041ac1018608e9103804957eaf8fd1f7256604c500022c318101830d60ac0112a0ce0589302334667cf105608e0ed232434561bcc098a3264acfd000,
0x107e0cd088a40ae01cab09f000814978a0052080c106c0560089506702c494119a433e15823a454841b824a2b3c6604c992c3f6b04001602303180e1602b810c1d9e53c40ac950160d0194011830d8080c28474881c0c098a,
0x102a3506580b58a82425a1f24636c5103706a01ca914f13c2a4ce21a4b2000ed1c33825244f03f0b093c6e84c0183646380041e70c228420b093c6e84c0183646380b190034708db06a53c0d9541ca8692c8003b470ca509f,
0x1564b146500b58e48c1ba1e41212d248572ae06d632c4586975258a94b2000f71da3824bc1f8332fc2900f8072f42881920e32e1101120732a0c4908151a8338658a9338000ed12f2421ec1f03241c65c2202240e65418921,
0x1000814ec92f2523205083758848d61ac7490878ca04b0445c4b701e2ec1612784c1ae02d64a5f49a5d429ac84b2868ce0a90007bced1c125e0fd0f04b06e5c4aa01e57aae55e0cd19431c0020f4127b4e093d1962cc210db,
0x14325e85104f064668cb8003b24f49792b1902d44f80c1bc3702c0354ae860bc04f03c66cb70225968342220832c0c4900e102a034aa1241ca314640cb1a85c104a48000764df14a25e0f84f01b00eb0c540a309e0c8cd197,
0x103c5bc112cd41c111039950624847101501a54c918e406eb310f2092e0314640cb19c350001d937c4bc1f00c1be36c2c0354ae8600020d3ac4f4218332fc2900f8072f42880012f2542d4148071402900d83329e5f81a81f,
0x115066c001ef3b2760e09c025e4a4502a72ea664298324ba285618070007bcec9c125e4a45002904e078b697551c14c1925d14215c03ace2ae280002073de764978b5162288138a106401d670a003653c1aa1915013d67977,
0x10ae5540dad35a8b44cd8a819c350b8a0a49212d680003de764ec1c125e0f8b981e0a65bd2f8220ae651078310668205304459c834002073de64c9792a2463245a8b12e614c0f25f2de15c1120f32e0cc190a6146b48b8a49,
0x1036034a80e106a370060de0b055cbc05703c974b98535ac95d0c04f5aa9250f971096b406b8c818a000f79d93824bc1f09f00e06c53151066b3d0795549e15c2625f49a29c002073e4758e192f086078b996f0a60892facb,
0x12dc000e099725231c5904c49e92c2c0532f05d40020b3de71c5a05849e5e02601e4965cc29a5f0ae924b8800416814f79c73800c504996096088b896e000704918c71640ccbe0a603e01cbd0a20004bc950b904a0dca90e5,
0x15962816e0075b092025971000764e099725e2e45902704a83c19ada56e12cbb1732e0b5c001ef3b271ce092f16083c19ada56e12cb997003cb716dad84ae66853ad70007bcec9d638e704cb92f1728301904433281c112d9,
0x15bc9610c99b15013d6e8d91ac3406500b5aeb28001ef3824bc1fa1e06e12caa2b249206c4f05758601d088a6000814e093b2644bc26827036b0caa0a606e0cd590a413cb7d2421e0965c4001d938265c9d92f1722c826827,
0x11c206c069521c60dc9181541247c18a07088830cb972416880650cd1ac000eb9c225027c2111f062055039230880dd0615206406c518a0416880668d60007089489f0840a85183200eb60520335c265d2e8225665bc0f2e0,
0x1044160bb96e1baae00611f1b60555912306eb95100c7194334001d73844f46589d0840794d16e4b2088279944300c41a9201c205406a1e24438cb920b194334001d73845189e8cb13a1080f16e5340892c99c09e8601a951,
0x108447c0aab82465b81b8222a4b2c0da1a2a2b9ccc8325c82a003ae35b0880668d02ac15d2500040a7089784204a13d2c99a0b0088bb96e57047c6e81501848c6d83706a548a7ae644031c668003ae7089e8cb08413ccd259,
0x10446501892002a4881b8a156401d0c99b15082d100003b0708cb89d0fa13414832332a0c111940624800a92206eac90c99b5d25440d8a7142279741560ae82d1024a1943346b00040a70897842338b9c278003ae754e113d,
0x13ae70c978c71662742181e2ec5b82c0224b26700020d3b431c5980714e27c2781b434545762eb14c0cd2ea0f2aaba86b0cd194000e112f084384068351908615899c5d2b9d250ca19a358001ed3ae7089e8420520c8cca83,
0x125e494640b509248163831328bb80020d3b44bc928b307c14d2697309807927977000838f79c3166b3ca884f036bb8ab1770ae0792e9730a6bbc002093de75ce192f18e2cc4e843036558a8ad659e13d7724f098934001f2,
0x1016bb5252204165c9710003de4bc1f8a106401d6700025e4ac5a82904e8642783559e388068e406e548a780041a764a489e09210c7200d06e388a92cd0365582ba0f066298502ce0648382220706265cca000412764c9949,
0x100062cc39712a64dc898f10ea0857b1a11a408ccf84730a080c1959056070f39600868fcd185648c125151e22b60ed612c13f67e0c098a3260008c0c60ae83cab033036298502f551c2a1782f45e6bc9788d71a8338640c5,
0x12649980019c1120848c2f8028000c59872e254c9b8f10ea1cc1080613a2601f8174684c8980450727b4f89ee05a0b8dc0f91ec098081bd2000f4e20273860a04808739a0141f0fb1167481b0294e4870ea0424de99934a6a,
0x104a4517c9cd07c748458293a8109091193ec0d01794a5eeb000d148042a044985a000734b895326e3c46e8c112e148141c310e09c029c411e9a80016a1d6074169b81ec098081bd2009a40016e21a16c0309d1300fc0ba34,
0x146a7cd330003b6734cf18b2e254c9f9371e23044b85d0ae1440890212e060030e91240387413601e1407906309aa04c7a6500076ce68c412e15c288211fa9c8080051fe2401eafc5f67b4229f11f00b88bafa3e04c01c9af,
0x131661c9f9370eabe5091190685280d148042bf8001db39a62cb895326e3c4608970ea15c2882105c3e0f80100723f4d783604a4748b91400054c9f8dd0ec174080fd1f00d81711d22ebe5091190685280d148042bf84e03f,
0x100076ce695318825c2e8570a20407b8f805a0b8f91ec3e01141c93125c05c7880f1e4134c7821290068a5034424c08d30243560fc4e099602bfd3426600076ce698b2e254c9f9371e23044b8750ba15c288364389bc21000,
0x10aec0d8008c00a22c149d40848481a1f62940bc0d2f758052010b041fe2411cafd298000e697c2e25b0a99371e2374608570203dc7c02d05c7c8f61f008a0e49892e34c05c120f146a6ac0783f1e42704c84d5fc63d34266,
0x11d003c778172600e4f710305c0448c09912c0518085d3ec0bd602f72320d0a501a290994001db39a5c4a99372223c4630c112e1d42b8513ecc0c17b005eeb007d821020c111cafd298000e697c2e254c9b8f11ba3042f85d,
0x10a04d4320180023a42c80e1d040c078111de2580bafa264114f882e3e04c01c9af04a4518385d0345211cafd2983e4f682d1ecc18801b804c6f532a69000734be1712dc54c9b8f11ba318608570a04d4320180023a42c80e,
0x125e2d412868038008ae86d0cc0ec100163c4608941803120007f0c414a20d2184908e8a8c283b040790c2180312000da9a92043101da2a3c812415a4325211c0b19d24a08d239a50ac8fcf29893244b4fe00031c468678c4,
0x13de764e192f16a094ab85750a92425a090628214200040a7049c92b24631c5b83d40cb5018ad34145c49084b02a9290f1220ae0dcab15353a06ca78351b80306e8a00b001d2c2193362a0630c9198bd80020f40a7bcec9d8,
0x161c5ed2597303e14d0797c148688198232b468c0e0562b691c1db0a3c80ad859e62be10d848d51a433c662f6312648969f93f8000f792f2343116bb0d32a088b916f5e21612ba1833413d8617b03e33d2804c1b0bd800205,
0x140a75ce092f25648c638b714282425ac743e48c1b8e501a32070b0d06a548a781b5868685480040a768e092f25648c638b714206cab9520ae0dd24a1f24812c0aa0923e5c81881e410654b7044044830cb832586b38ce0a9,
0x162200107a053ae7049792b24631c5084106e5487281b01a540708351b80306f21f0b012d2ba185a013c628c800083cec9d73824bc5083e06e5487281b01a5407083543e3702580c1bcb40640c50b0c352ba1809ec400020f,
0x1330001029c53824bc918ca16a28420ac6588c492804c1ae02c6781b03eb0cbd8a3000814eb9c53824bc960b514210467b0d0168606b84f09896528313000814eb9c53824bc9592318e28420ac658806d618a962435c058cf,
0x104a0dd4e95329eb341a9221b8054060cc192318058dd1a8160222082425e10683103cb2cca16d000835029d92764bc959231902d4588a10822a56704f064668cbb1462a001029d738a7049792316a284209976280c98a99b,
0x153a54ca7acd06a370060c918c02d680dd15228c2c0074b08645421e00083cec1be25e3205a84104aa11410cf51802c6b84c4a037c2c04b2ec5c00f16f044c60548a300e9610c8a862ec580020538a7049792316a2c450841,
0x10ae83cbe0a41a60cc1195a3460702b15b48e0ed851e4056c2cf315f086c252f24c3425d1879893244b4fc9fc0004bc8d0c459c2a41904f62ac68cd1970445e0b781e2e012d05195632001029c53824bc5a8b114210412837,
0x163ac358f257430668be80040a764eb1c53824c0958b103c5c0b784b044828ca800382490638b10628249084b02a87c918371ca54806a8b1c20d46e00c19632062b0d14a5f4cd218000814ec9d63824c09592308ac6d25157,
0x10183246300028a4ec508430800dca9a9d03653c1a9221b8054060cc192318058d40888209080032a4ec930a10861054128c50835c262501be160259762e0078b782263c001069c53824ec958c918e2dc58a500b01306f0d7,
0x164628054a5f0ae840002053824c0958b10820a80d9535e80dc9201519632005b2243c12d05120062c846e85841a5e01901e32e650b6b204b0864cd84f63e5f4500a9000814e29c12604ac588410540dca9a9d03653c1a8dc,
0x12ee878259710007049d92b1641041f02a41a0c990997062b650484b2e2000e093b25648c590a10861040d9535e80dd0f12409605505120062c850683232e6501121933613d2b8582f05bc0f1731963206285301693d260d8,
0x118802c6c0c5098031280df0b095c27a191b6c9d258532ee5d19225f0ae8405480040a7049812b0820a82c2501ba131910d8016c985017743c12cb88003867049d92b1641041501b2a6bd01b92402a481928cb190314500a9,
0x12aaca0548a014a5f4001f13824c095841054161280de0980306b8c51b8a141aa57430668001d638a7009d92b16e2842b23f48e10c249e60de0ac011840da081211850ca11c0b19e24c600c91f93f8c2cacb1c25a0008d0d0,
0x13824ec9589d0861054104b558a215a24b06e1300da86564940bc21a2a23886c0cc0b00d4058dd1b43150ca5800081cec1c113a110208291bac842c20d2f00c81881e32e650b6b204b066c27b2a49814d05171096a2d2ea48,
0x141a0c8002073e2718e093b25649c5789d0861049203702a8789004b64a5c4001c128e4ec958b21421e4218412480541b9202a68799281b09655d6d05703c974b98534981306b8cb016318062502f037c2c00041a82d039f1,
0x1640828b884b66054d9081b000834e29c132a4ec958c916e2844e84308232c0a80b248481910370628790480037c51c9d92514210c2083743c4902581541448018aa02de0799715303655d040570889746a0cb0a602d260d8,
0x117a29015b0b3cc57c001902023104181c2be56c2183b3ce7900018d2be40853a080880c46a2a00165bd052a653812d2ea480ae55d98a50098cbd2717665acb12c2193308341900040e7c4ec1c125649c5b89d0820a4ca031,
0x118215c159e22520ec0b22c25612417a433f611d9b069038cd599a4547e1598e192312600002033524bc620a71061940b0022581b4178203f4614001a62322f4418090406143684700490c378494580ecad8680006c4d495f,
0x123c3f00a01022c3e00013f2201d42f8010c016c2680e1e4398001cd0ac14400b02600230028ff120000c59872d854c9b8dd03a7341f2fc3a422c149d40848481a14a07a06984305298520c80003165f0b895326e3c46e8c6,
0x11580483a13a2ce99c001862e058c0701d2d6598230381602b5360003462a4160081601f823004404214182030a45109f0711580483a2670007ac8e89401c0b8f91f008a0e49892e02e8d41f89c1329980015321e22411036,
0x10e22b0090744ce000d79700e00e407030400214230041621f80433e27e065021440e22b00907427459d338003d45c0070483b2504150193c2514001ec35e3e448830400214230041621f80433e27e0659e9fe0788f917871,
0x13fc1041823c406000f41832c647c5f83c0148bc410410088f0ff0840a4cf4a2019680500241d70527489e03e6841c4859110006bcb88f10e00e40720267c0c0040840fc0104100a17ecfc20a3c406149a0b402ce4e885911,
0x12ae3c43803902214528a2809c0e83e0794da000f2957024505a284807c5009d00035e5c4788921620202333e27e064b393a07cd15000304085103f8850007a8d79711e2060241d72800a40c9d2278000d79741e224c1e22f,
0x12f65c4788900e00e42023a18814005224178000ef97b2b00e441804060d19020526887fc1e2300948e0200c3180204001eb3726bcc197b2e23c41d052688d184280417e200050be0741e039003686445a0347216000d7971,
0x10c8d389a0e9030d31a534068e3b485911000734dc9af2f65c47888d0e00041d07944ad242834b00077ced9af2f65c4788700720184933c01c3c47409701e0459d1021d4994001cd2a643c47057002d21a4b4b2724d8001af,
0x13d677cd19832f658cac82b4080c0292006881185880810a1fc0235117e200050be0f20e9a58003d677cd19832f65641c82b0242b03a0080061f8392670000ac0b0111d003c0733a0007342b85109e0047400f01cce82d001,
0x13ca77cbd82b02c0e83cb4b6a2204020830fe0c0042011621189eb4040ad4d1804a4701011d2250a01900085a6a04d07480039a6e4d79a33065ec7c88c0ae0ac008081621fc2300440020c182040a4d10ff83c180205a9000,
0x169ed348890b1da9ac001cd3726bcbd95321e3c4758700021190093d060d0102b534601291c0401862f5ab08326c000dc9af34660cbd8f91200ac0a07807400c5f348014d2c9b1390e22000017b1200e40a348696d4440800,
0x125c4341c9b104a77cd98526a63ac4b011206994001eb3d277ce69a32f658cac9531b22403782b0808e06184a0148c05fb440a4810183404004f4230b10102144107f008d5daa93926c061aa33e2d8074b082c3980a0e7168,
0x16802c5a980800077cd79a33065ecb19591f20bc158413664401281336243c001852ac364378061342480b80e1e039c078ee0264b8868eb12c04481a650005484806f0aa0184d09202e038780e701e3c8269dd05443077013,
0x1282120ec82a3ba1347935a21804c868003be734d797b2c6564a99521e23ac6c8900de0bda013d6b21191e8b16b80219f0003be734d79a32f658cac9531f2364548900de0bc141ce3980f8161672c29ac001731d62a89e846,
0x1072d6d1783c4606d42523b470100618c017a000e69b935e5eca98f11d61bc1d02f0025a00eb470325b09f80035e690788a91261512d1060a2045149382040e80c2242689b9328003b85644796868e0740c96c27ed79aeb45,
0x100041c818274d4000748e504c9a4000e31be091340001ae34c092670001ac338114ca0003286327ad00230521628f40435467cd85aeb45282120ef9d9054774268f201e39c070e90b6060009350c6141b035f2183b80990d,
0x11043b80990d00054837855072060008514b494db636b20c1e9b18032048a03c0186c04d0001dc11e044070e90b6060009350c6000ef08f0a20042a26e0007dcf984e4da000e99cf07e998001792ee0e13600029e52c1626b,
0x11e23ac178523bed00151dd09a3c9b790c0264341cb5b36a1291922f078810ff0304004f4428bf014208001cd3726bcd01530de0e40c0016c64188136c0309689b8514a6dac3d2284f00e9130506dcdb47380f6b41cc5e00a,
0x1014d88428820fe000e69b935e5eca98f11d61bc0c0010948c8da83c04a8b8d9800372610b18dd3ba0a82690c1e404db790d000734a90f70de0e40c0016bad85a280035e690788eb126d759f3450104f8588460006bcd199f,
0x103040874b6301c25c4a00613005c780e76eccf0001cd3726bcd19832f654c878f911e22415801030d51a680039a6e4d79a33065eca990f1f223c2b82b0028f829041688dd08801336243c1cb733b2120a21416e4dc5b80bf,
0x10309689b8003c423c023556ac4e49b0002f62401c82b02e011aab572724d9bb80039a6e4d79a33065eca990f1f222415817002011abb552724d9bbb3e6badc9a29e0288dd5ac0003d4734dc9af3065eca990f1e23ac44801,
0x10022b1b8b641602a8001af3463c47582c00c25c493636f84087500039a23844821002894283520c80042d37c2683a4001eb39a68cc197b1182241c82b0420044c00602e2507800e6a0000e68890a213c108016c64188136c,
0x16fccf0983756b0000e69b935e5ecab15321e3c4758010021902d0506f84d0748003ba734460890420040c37d6f4dfd013440a4de06003c47c8bc20b746ea6c48801321ed61bf33c260000e69b935e5ecb19562a643c788eb,
0x16800a8001e935e3ec7c89108c8049e8306808142923d6ae20c023556fedc8a08483be764151dd09a3c9ad13926c4300990d000734dc9af2f6548788eb1201bc0b830404211bf8046f4d580c38147430c202380948c0feb80,
0x139a6bccf9571f42544785905a03c008f209a03cee8e7708db49e85008c8ec590406c0d88618bd01420002201108dd4001e939a6e4d797b2a64787d8f11d623c37859076004129b736612820a3045a000dc9852c8364291df,
0x10a401101a001060c1c31ff1820f11ea2e1dc431c1b7570a4480990d6b06bc1cb82000734dc9af3085eca990f1e23ac0085145094c1d36b44c1e8280036dc1d9b20aa0102c9b68461ce4f8078191e4500268483ba769bd800,
0x11f42544785905805c00b7f6ecdc87994109a120ee1d90544300990d7060e5c13756b0e20001cd3726bcbd95321e3e4788eb0028941d0500f24d1a88180c8dfda68016e43cc3013b09ad1cee340054e1c5e00a28a2043f072,
0x1072e09bab58000734dc9af2f654c878f11d600460a7f0142000207e010e29b10b208cdd49f01928a148f023c280120ed00039a6e4d799f3045eca98fa1e23ac4786f0b20043b80370e1d83f0726c80105507d000734d799f,
0x125e4a45a8250041b43282002c60c9482b3ca7902183b2be5703492d3f25fcc40002343085338c2981700d19031a520001b92a643c788eb18c2646083c70c7f818200716814291e07128f020b8870ae0c8910c1dc04cd790d,
0x103e3606a8cf1a6e3cd100040a4bc948d216a10012a4b61c14c002053e27bcec92f16a0952484b0ae824ab831636654b700040a714e092f24a3285a84104a65c192ee2f6bc58701f49633c29af64bc15d25172000814f89c2,
0x12fa840aba4a000828f893025610525057636979261747222a4502ce72683cbe0a406634cd10002624bc691570aec6d2f24c2e8bd9c938f1a66880020525e4a4690b504a55c2bb1b4bc5d1c899c044e410404441865c1917b,
0x172ca806a9532a002c0d8ce14e2844f01f00e664bd8a372a928ab8a52fa8400020a3e24c020a0a0960c598321000704ca9472764845084308282825831660c846d035540868ce04f41a54ca833206406c538a113c01d958a5,
0x141a355cd3992a006c002093da704a39271962dc5089d0820a413b96540000e099528e4ec938cb14210c20a5056aa98712a406a02c6d0c5000824f693b24e32c4e8440820a413b2b146000f89c12601041521a09e0d5960da,
0x143e12c5297d2aa9212e85772e840001f13824c0208441a882005831548a8027a0d6640c92ea0a096921ce1550ae00104a073e2754e092b24e2dc2082909ecc8ce19900081cf89d538249c660b713a1041481f2f63381900b,
0x116e2c4208274300d427a8b000764eb93d13a09c6b84c51a9400021038a7089801f19c5ec058321aa661500225705b40f172000708938cb16e2c420a8c1bea2c06aa6548324058ce03e5edce8e306e551cdb9c14229c03b98,
0x1016314060e21b8e85d12581bc161d029c2e4e79261740a6974aa85772e840be8a57286886982324c058ce86508e008c306c040610159e3076574ad06a038794af12d3f85fcc438e0006388d0c2142e7c0399c152000ed1c2,
0x14205f452b296380008d0c40041b83684904090cc306608e058ce925046e91239a50ac90021ba33225fc969f93f80008d0c20768acf20490569089404702c6789312d3f8620f32470ac90021ba33f26440011a1a03086628a,
0x1016314060dc74213d2c0de51c160b6a9c740079d124c2e814d2ea482aa5c82bb9e72e840be8a51a6688001301a43314800b18a0306e3a109e9606f28e0b05b54e3a003ce89261740a6975241552e415dcf39734434c11a9f,
0x126843c6e85f1f20b8081181f605181119424000c593726843c3a85f718cece9a1b08484c8d034292069d41f6290634c802174ce94801c16ce718001b92f65b8a99372340042523842a1001a14d294000dc97b26e26866290,
0x1320085d33a5200000dc96e2a64dc8d1036c6db44b0935f4114981ed072becf89ee1f0eac28064068004db94a0ba1280d23946c531d49f6290085d33a5200000dc96e2a64dc8d0010727c0d782e04a45c8a3aa00062ca9937,
0x13624c0879ed072becf89ee1f0634c80002fa5b8b295322036c6300301e3cc7404d01c17c2c80039a154288021d003c070ef12605d7d13208a4c0f68395f67c4f70f87566dc252360683cdd414a09a0682f85c0b2eb0fb148,
0x12fa594a990f18c1b428822002120ed140054064f09452144f82901308c8f488a034002c8208300108bcff8840fc0f0020bf1002a8053641881d8398bd080db9b02390a0191b680175c40db18ef12c24c0b9b25f44c812845,
0x12dc2481602810e73c02b5d112cf9bf891382d9ce300035e68cb702c28a149c3a034000c0ff8840fc0f0020bf100028f00c40541cc5e8780807708636e6c08e51204d026140798ed6da03c818f16c6cf04b18d674640001df,
0x135e5b87c82c2d00741f35d39e0a043805112dc8b60464020c0418046aaec8a08482804e8489c16ce718001e53be6bccf97b2dc47c490172d00741f35d39e0a043805112dc9d89666d22b4489c16ce7189d141090500001af,
0x10101183fa006f40c05ea046a6148001eb3ce77cd19832f658c8f890056d00a0052090510a08003ce6bc7c8942d00741f35d39e0a0438051124e9b9019122705b39c627e5b0001af3485b8499440a4065a013f764ec4001e7,
0x122242dad0186fc268033b01d22480733a31a640868003be614be96e2ca54ca910f18c14c2880100820c3f8300108045880034447c158150102c43f8467664f5a03b7272ed1dabb600079cef9af3065ecb716323e3e4480b1,
0x1162119dd8003ce77cd79a330a5947c88d0561491ea050820c1169fd00079cc296423a0f1169ff0820c11ea040a4d010013d00079cd79a030a5947ca040a40c1a020027a119dc881014309dc3b576ced0ff8c10788f116841,
0x111a1b5df3b100077cd79a330a5b8b28f911a1b4078f21dc134099dd216000e68fa0da15c099112181041523c3beef4001df35e68cc29651f22343682b2681400c2256f40e8610bc0f2029a88817727fc6083c7781fc04201,
0x1082e111e14376c510001af30a3e44a06d26af04280003be76cd79852dc5947c86d782efc750e77741902d80131a6408680030a5f4b71652a6548878c600600409911218105c223c286ed8a23b5780000ef9af30a5b8b28f9,
0x13bef15d8bb57883082023b786774268620bef08868393686c5d5baf0ba068a483446e8c50b1b675a400fb14831a64010ba674a000b715326e46840bb90147fc6083c778804233bb00079cd79a330a5947c83705604c8890c,
0x1052738458285f870db39c40005ccb50f31d6da91a1ab08ad94f59a6000674850361f6238080051fe2400016c28217c0c82d3743d9b30103763f80016a21217c099112181041523c3be000f41851f21b4099112181041523c,
0x12343740083e3a0738148281162219c83d796f18ea0423ec000c39732a64dc8d0eb1ba1411ca250800e8620be0ee028018bf0ec2043903c6c8010ff8851541f4180084022c4578466d25a8b20003be68cbe9652362a8e803e,
0x1450dac1d07a0ee00c3937b0088989b0857980c0fe83c4021f43b364154020588462d42bdb496400068cbe9672ca2a80e9682c60f9b41cd394f35e60640021740d2122920d11ba16290085d33a50006e8d19732ca54c9b91b,
0x104a8c4db3d029a0690a949402118b50003d668c9b9341ba2a84db7b26c14428253450895b583a0f41dc018720082f84100a180f3d1c8c2464ea02507d0ecd9055008162118b50af6d2590a68003726dcd193715426828a53,
0x105ebdd60000232318171f31f2f280833b7903f87e83d06c240468051160a50d9d308484c8d0347a252010ba674a7d8431c66ce7049f9453a2074b403e278734b1b683940009b91a1d83744b05247a80c2083045e7fcd93cf,
0x10bc000e499b3064cc7c89c11214c00b6b4a61e8288034501e01d37b44c4d8001e02ae045193cf4e8000d197d2ca4d85509705c7cc7cbca020cede40fe1fa0f41b21b120234210053aa22c431c66ce7048d2130004d87b0ec,
0x12fc4cc7c89c12e0b0020820e4028018bc0ee1f43b364154000ac0390583adebb6e0c4000ee1c933660c998f91382240880a1842f82003a474894001de2fe55c1c8413644493e0132143b41500f3bc3d07304d01c1802d001,
0x13ec120211d63a60a5ea2132940d0a11456ba7441f1672781d9b20aa0102c42316a27e2bdb49640004dc998aa12cf657d23d134148031df12c2481536301c778818eb09adb83005a0a09f9eb3da47430c3b364154000f59c9,
0x117a0083586a040cccc23340869042b1a304649833016300624c93de000634620830fe569ca33774e694cf927000348620253646c02083922443c001832a2374390507b0f59ed0c0472f54203db29c068c7146042f4ced18c,
0x17c04a833bdf7bc7e8fb92b05e7d4211d5324624c0029042758c580035861c8c8f318aa65241550aeb2576a5e4b2868ce00b5ecadd55a11066a7cd00d1046560cf01c08e574c383b040788c102b3cc57c001a532057c808d1,
0x11cc0383005a1d6005b70620a0f61e91480bc8e0db81a7ac129e83da4628b8601426ba7441f1672781d9b20aa0102c42316a27e2bdb49642928490abdc0005989b8aa12c0083786b0920812218708e67811a4534615920843,
0x13065947c8dd15425c129b636412820a3245e000db9832d03740990a1da0a8079de1e83988904d01c1043005a45a9f81e3cf1d64d8001c934660cb39651f22a84b8907ba04dad10a1da0a8079de1e8134c70213b4630243e1,
0x1102181e780409a7fc429de060e11019430a45150087d0ecd9055008162118b513f15eda4b21497b8f88c71da09062ca10003d24dc610aa12cf58283da6dc8e861be379ef903b364154020588462d42bdb4964000724db9a3,
0x10286dcda1b122af951ebe63b4120c718b27e509ae93c2325250abdc7c40009b8c21542581ebc87923dc169ec08af28431c66ce704f882e7ce4748b80033a3b03b3c807af29e49f31f4218e3367382000a09141d8f59ed27e,
0x1320520a2b5d2788042316a27e464a4a127b8f880013718c2a84b04029c8e40d0500c61749b0010c2060810e90b2d8c2680e12e250798e700c03c4e0ef130da80ba35266fa07701325e4381c9ee05cf9d1b91023a45c25041,
0x10007ace69832d05448e8db112f84243a6318085f53e9424f70a11d107c59c9e00026e2a84b04d3b83cc1500f2183b8099101de1040ba3d3c04bc8705207280cf703005c4ccffbe77d045de7a70028534a51b43624540d3d1,
0x128a8042316a27e85df59333e6000e699e1542583b0524068f4183ec3fe000f59cd2d05448e8db11212918237078f3c001bb34659cb28aa09a7707982a01e3bc860ee02e04c9790e0726c4f00250a46c8882030820c1179ff,
0x122cf9c001411d81d0149d311610802a1c11a000c59421e60647f03d020f247e83610c719b39c10005049f8ec0ba134ee0f305403cf010c1dc3bc2901302e8f08812f21c1041c9b4362094da84a4628b9f6bee3dc0b88b914,
0x146a4cc173e822e4500a3f27cefc50ba1429646df59d110c0f9ae9672784fca11450002a84b00e1ce250078061de260000860b213c1082536a6d0250414628b9f69ff0608f101a0108c5a8001e837668c6d8aa1f20b9f811c,
0x13165091e85228a000f39b72fa5a0b28c212c1b512b530a08ec202364605159f3f527e000ed9b83065f44b2317ca128da8253620e4978177e81640085d0345181098c090770ec82a47a780293f3138778c80f40c2da8f73ef,
0x17f24508b80033654c7d8dd12c1d83681d2d058c1f36839a7289e3f50003b04b03e3a0738148281162200288c6003fc4803d796000b996d2a63cc758dd0ecee5aabd66901193a8c21786c5ddbc57c88bcffb3e7ea4fced048,
0x112c2203b00203452ca68347ec855fdbbc47a810293c7042768c61450b8188001bb35c6149a8c512c1b40103c7ee8dd1884a00079cdd9b72c63084b06d7f075d7d8483da7642282a3e23e08582e0267c08783935e0949e142,
0x13b252c2401a31851ca11450b8188001bb30a4cc7d8d9188258010101f69f41b21d084750453e14240d0a581a74c51c1098b090ff1e43ca3e63e8171ee0726dcda1b17f44748d117284640ef12f2643b0078f01e8170001ce,
0x11a4620c880031e404680c23080ac101e30d80ec0115d0d4070af0434825642b2f6348684690232504943297f3106440018f1a230840073008f58420bc1000c0051ff1820f11704147880c2805247430dc29e04e885815034,
0x148c908940650ac11c0b1a533e49e009fb2585fcc419100046061056482918218493ca1b8158023061b01024430e11cce8238004a8338167fe5fcc892c3f07ec001181a23081d9e32ba0ac0e1e52bc10d209590acbd8d21a1,
0x11202340019b2d250c3a81c39c0a01f0883a00141488d3aa0d9393024de7d017c02296068a53fc3ae121d298b042ff88e119226050db9b422a4f0a13f93207782e00039c3784b0750da008c202b04078c3603b0048b038049,
0x105e122013a53164f0a11457f2000ed99b1f63746109712c1d4253f636c9e81291342e0513791e00076cc39832883744b8960ea0f8e81ce0520a045888278fe4000f312c078f882e08a3e48c1ed0200517d9002383ec1e836,
0x112c1d41c9af21e094099b3222000c21531ba1b4129b335e1041ca3c21ea00290133c042c151d909063010c07806ff43105c284514c81de25e4c87600f1e03d0001ce12c220010058089ca0340547a148ef82a7967d0ed1d7,
0x135f025170390828f10190f500148099e02160a8ec84881452c0d14228a640ef12f2643b02e8631d60382d0018101847300f1e03d0001ce12e2584407500b0113926f3e80be013a580af2c109d73184f1fc80035c66c9b8c5,
0x11e03d0001ce130258440848180c0051ff182000ee96823623c1ca3b0a0101b00c317a000ee97b11e0e82836e7ac1cc020bc100000ee88f0700542836e7ac1cc020841782001800a3fe3041e0c370a9d10b034232050db915,
0x17c262c001ac30e3cc628101f69f41b21d0847504500030e5a4a08f40be10062237014e145f83c81d034d7a2e0721051e20321ea00290133c042c151d90906301094c28c508a29903bc4bc760631d60382d0018101847300f,
0x13b4778001ce3766b8c293512cf15e39da091046083c8794308f98fa0800b91ba313dc1281ca154246dcda1b1068fe88e91a22e538a5c0b03503c2e8018103b00793225e3c0a133e7ea4fc308f4320778001ce12c221d3021,
0x111a9c81b11c4f40513a11a8266dc8a9b27ba1051e9123e81480982f3be42a013a528c0aa028213b475cc6145320778970ed01e3bc7a00039c6b84b0860ba0680094b7f80d03094642afec1098c320ef10205228a77c8502a,
0x1130000e717f10c0dc158210a018c9b0010301648136312e3a4033f4138da91a84582a22a08a394241001a23742c1847a1901304c4a594e000738dd1ac2862704305b4faf20080f705af291ab6a4687b00019c28616c0d805,
0x11ee40c16b633d825822bca00c8d44e94b03451c1098b0006b0cc9812f446c628971121d40fc1111486e0ab3b1f00b88f1183e4000d619c18a1e03a85f104de8050c30808e42813603040831b6300225c7485900cfd0308f4,
0x16e8d1042b7a0308dc61902080d8cf98c217e25c7484582e019fa234138daa0c94e0343d04c12e26251c1098b32080d1e0003d0738d60971122183a82b81c0f11723a186e1420a743686dc12a163600d19e11922c44c0a418,
0x10e80ad1c04a82e8c05fc1b030408db1b36c68bc128971d2d6cd88067e80e44e1ef6d40b91a9f31304b87680f1de3d0899160007a0e719e2f62183a02b6f421460344078000f41832f659cb18900560b8f7916072050d8915,
0x10ea0ad1c04a82e8c05f80039c6e4b20860560847b82d8307b022bca0006b0ce99918a1e03a8401888dc0538517e0f11704181c6d2068252066c1b1b3c12cbe822c1c22c44c98a03478530318010b8184001e839c26044886,
0x111c000b69441d616cea042822000d618b30e315f241b36add0128003d06e4bd9631ba36c4802b45f06c20b7483e0608136312e3a4033f4138da91ac1e42c0d08d915029074a61498343d0c80982628f0001e839c6b044886,
0x14290890d8368468e4281365f60607c1020c60b9b18013e67b44b8e90b2114033f45f4fe4308f41304c4a38213166408a117234476100523c00a8ec9de28a1220a14202f0499f3f527e000e716312c224108ff07a0417e0fd,
0x17903dc169ec08af291a9036d4d8c4e0968484c47380f1de3d0a382131664101a3c2284688ec200a4780151d93bc5142441428405e0933e7ea4fc001ce2c625844c10822000d61872d25046285f36e12a10c16034854a4834,
0x121a3ac4c88906e0146200a081035b6a372981702501a42e52c818346c68484b4255f46ec22b663da6e87b94704262c001b7358664a093521c3144485106e094da9b409410518a2e07903a06b6d2981700d2172960d109425,
0x1840148f0147054084ec98b0910507380f2623bc0b94228acf9fa93f7f21847a1903bd048001ce12c22611afb1f00b8f98455f4259b190381a028620630800051b94c0b81280d2172960d81a21b424000db9993105049a911,
0x11cc039ad0eb0005484806f0a303a068003ba5ecb411b11e10604a8021a4541c8143de45c170fa0204707d8003d2604aa94021e3ec2eb6a1388d60b84529d0540d0fb2920d81a21d42822a1141185109d180bf84c4748d117,
0x10940691b14c0006ecbe1331320d10b14b0940691b14c85b0b03185a00300cdbc0945c1054010d072184ef13085280d1e05228a000f49ce2a64cc6c89912c1d4378401888dc0538517e0f215c0d000774c297b2ca46c6c88f,
0x11881280523017e000dd97b2c80e403096124d8c071031d6000480510460184b0926c6038818eb85b0bc3185a0028b9ff04136e6d0129b085c44c0a0613bc26a149474068f0291450007a4e71331882583b8750de0d10b14b,
0x126e4cc6289604a6d4da04a0828c51703c8650ae06c310c61680085c85e0690b94b0684688a4304250890e91e06d0a91e2030a478085947054084ec98b28a184c81de1344c07b1f108a7b099c29000738d614121825820237,
0x121c094099b4224000c31551b61b5ee81335e43812bfa36e1290a91486902a1a86128c084c61902148f4291df054768ef145000738dc9ae336258313f60025342e84a03485ca580037260c9c09712c0148d034814000d719b,
0x112c8493843004262cc811d86642cf002a3b21221c1ec284778001ce26a4304b0772300b80a1ef2270241280030843c6e8db0ea1b51903c826ef21ba3142c6da1b2040a477c8502a3b4514ef130852000e71ae3362581c9af,
0x10910e0f88453d8508a29903bc4c099c29000738860960284608982e04a7bcd843c0007a4c095521e3ec6e8750830254010d072000f49812aa54c7d8dd0727bcd782e04a4608ac3a42c6d8981f108a7b099c29000738dd10c,
0x12350fca3821316121171da216105c223c40650c2914228a184c81de134f207b82d87cf2899c2922a6d0db8003d27386f096232052180003d2738620960ee1d437a150950c0db91587b0ed1e0523c042c8e82a0430ccec98b,
0x1054780ef142320000f51ce12c1dc3a88d00a0d93926f3e847017c35029009d294642c46a0282182675cc60483b20a91e9e08806dcda115284184c81de0007386f0960790ca15c0d86218c2d0010b8068a5c2f06884a1291d,
0x10007384b07505c7b88c0398846c08a4433e50e0241d92140a91e9e028477898429882000f51ce12c104d943704a000c19551ba36c3680511a9c81b26f86a6d81291c22605030c4147b014eb9463e80be013a5042630241d9,
0x103485ca58344250948e91a88a51c109b5316094241b03b50f1c223c40650c29444882f207b82d87cf28999301350a4ef1900c2508a280039c258f8c1e87b0fc981338531051e10b04262c241da70850c29145888778a1190,
0x1000728db93526646c4c88a7909f47d42a05c7c422c151f60d90e88a8450448b91d794000f49ac33a61cc09551f63143b03c8648c615c0d0950bd0b834000774db93526646c4c88f0790ca15c0d86218c2d0014621702542f,
0x10726bc129140907682f84d3bae10a185228a50a230003d25547d8dd1882583b4476db0c44e8936d4be91a04526205e24a128904682f9477a6e98001e93946dcd619d3025548d8fb18821c3b4476db0c47380f1e22682f8f2,
0x107b08d7d8f805c7ccf680033c61cb49111e63ac0e80a17e20a10b7a46e30c202390a04d80c3810c65394081a2920d10a4224360da11b7e5f62707c36a05c8d4f99ed267129e9ba628ecf9fa93f7f280d1e117234474da92f,
0x1034000ee9b726a46c4d89911e11498afa02e3c4078e7126000ce8870aa1491883c0950c91c42b81a1011c85000077cee9b72fa46c47845262be80bc4d12cd8c8180033a240438551ce03e188f11340004808a0aa01448272,
0x1846bec7c02e3e67b6291f67a652010c4b1e417cc584d090774ed384278509fcc4628680c2914522e4688e9b525e0e4d7825228000f49551f63744b0760c913c0094d0bb145b6c5089c000db99d26a46c4d8870aa004a4c47,
0x11383e04c36a05c05d1a9f33da4cca133e7ea4fdfcc4622845c8d11d0007a0cf0dd12c21c3b00a17e20a10b7a46e30c202390a04d8001e83ba5fc6e8db1200ae264057964f1fc80033c61c888f312d13202bcb3a81090d836,
0x12965202f45275d141e54561d804c8645325e4381c94288c80c2914522e4688e9af36a0948a0003d25546e8960ec061c085f8aa5383184d034a04c79472920841a3d3316850fb04808475cea45420486db183612f08c032fb,
0x16fc2662b04582a874454227c2121d318c0426382fc5509a18c3014267cfd49fc46228520a721206852c8d0003d06646e89c12c2243b05b009095e40fa05c7c422c151f60d90e88a844f84243a6318084c704d4241801a001,
0x10a45148a117234474001e91ba2583b45275c3bc498175f44c82280039a6dcce99926a46c4d88975c3bc498175f44c822c543ae120c5821002a062c2122920d0a59480bc50a23117234000f41991ba2704b0890ec16c0c381,
0x1068f4cc5a143ec120211d73a91510d836846bec7c02e3e67b4a13f922e4688e80033c26c4b07603451ca4821068f4cc5a143ec1202121b3ae7501b3f88464bd7dc563db16a2c9f11f00b8f81308ae6d41293c284fe623203,
0x12824446289610e15402c5d8b91188d00030a5948d89b12c21c3b0550264347703901e4bc780002aa220378553ba135e38f21d8000f41cd30a15a16a3636adb6293ae8a1138001cd33a614b293523626c4385503451ca4821,
0x18c28e42023709485509149068538a59480bd1822fc5e45c444209b73686c62d91d23445ca14464068f0291450007a44b07684af207d02e3e21160a8fb06c87445422822120c602131c1343000175d141e514288c000ce987,
0x14721409b01870218dbf0010be134c78213ac62c2440a468271b52353e64cca133e7ea4fdfcc460a45163105e29052ca70003d26784e0960304d9c08500be18c2690250263db182112e62c03048138260ebb6a02f1511a933,
0x1226052328003d26b0ce981222374628750de7c41741e230000d619d2223143c07585f0b51744e23244c20c5f0286dcda1b122a000ee99d30246c6f0990ea1bc2a91605c050f79156eadd088b4417e028428826f48dc61840,
0x11e417ca133e7ea4fe23203478148a2c620bc520a74630007a4e509c12c1bc980170723c086b040268e4a6112718104db1b37f3118eb048318508001812a643c6e0c412c2143785d0a20040990d2180e61e1f03600b812916,
0x126e314610960ea016283ae2643b205013090430c582a042004ee98f0c01363414288c77c291458c4178a414b8c6000f489c12c1bc0c3816fccf09803935e0962ac673e24c4229f23de3e6334640906303185d0b40840098e,
0x18d318ca714b290178a133e7ea4fdfcc46478148a2c620007a44e09622c0519e4655f47c8001ac33a670a98c51121d4f702e0724609801402e470778368c223402a724de7c8994053e9028eb82f091009d298b284000ce953,
0x101e3c8a61490b81340d18f28e084eb18b284fe6234628d83b4871b40824451e05228a000f49ac33a3144b0707188e4db0508aa4d80c34d3e2116358e96a03c43185a01e0047905f3ac1342418f318086351b4082444870ed,
0x14608e49a062095018db03604a47089a700287c50b91b08b0299f3f527f11a310ed21c6d1178412228f029145294068a346c3e80be013a50426302446d284000f499d3363144b07002846c8983404a858db38c3e2116358f1,
0x18da50a232030a45163146c21c000f499d18a2583841b030d35182392681882540642e6d81b03404a4708c9134e00508c02e67cfd49fc468c43b4871b445e10488a3c0a4514a501a8d8000f498722243c4b8960e106c0c34d,
0x1030d510b0346fc530a485c03451c1098b091028a133e7ea4fe234628d83b485a2f0824451e05228a4cc4e2346d48d6380003d24dc628960e08562d03426046c1c8143e27b88b46f3e51b8fa14a05e06a013a528c084c6048,
0x130e610a89351e63644b06f0aa535fb01a0c4171bbc1b46c8c0251b604a4588981442e46e389338e08bcda0412224388594267cfd49fc46478148a2c628d8000f48c512c1c0618400148e04104a0088c05fb556af06c9c936,
0x129a528a394288c77d1e05228b1c90b91322c0508dc620007a49c0c5134259bbc1b0c4fd91b230284cf9fa93f88c8bc20a3c0007a0dc9b83065f4a990f1f225844c543df1741cc5f3686c412a2e3671190185228b1b0001e9,
0x1236509fcc464068f0291458c51b2390003d24e0628966db13a324503e60b8129ef3604bc001812a846c878d91321d43785500212a3a1b6360094da0418e63c40790d1d804c8602a3e83cced1d705e1342440274a638c5821,
0x12931dceb048318084a31420007a4a98c51302580c3816f48e861b3e7ea4fca637e0b91180017e1302584482102e05c9992e8ba0e62f9b436209518a1636ce323b0f23ac1342418f318084a305c85e06a3a91922c44c0a217,
0x128b18a3905c2988581a1498ee120c602128c508d81ef8f2000f48dd18a2604b0890304d20dbf645edd1ada3036a1291c0408f0df84e36a46a4c20f115072050f89ee22cdd5c633e7ea4fdfcc460a4516314720b85310b034,
0x12671ea329150291ecf7c791e41342418f318084a305c03450a23203478148a2c628d91c8001e918a2644b47622c44c001812a846c4c8750e81bc2a801031155c0a3a6fc1004e2386d41291a9b58cc0959f3f527f1191e052,
0x10007a49a8960f0eba28452000734db99d26a46c4d8870aa03c788ec8b404cf890c8980b8f902a80af2c8c0f3814768eb81409a1210aa12232638c5834042528a3c7c8ef1c89e1427f3118efa030a45163146c0007a462896,
0x10aa0e4f792e05c05cf99338ba8b820c5f22443c001cd3024d48d90f1361c83785522404e2f0ec0007a0e686f0ad0de2f0ec8fc4c22d1f105d150ea1ef3604bc213cd42a8481a11b2304549e3f988c80c291458d87d9e9c7d,
0x1678fd91b2302601281c9b63666c012a2f3692088681390285c1a11922c44c0a47f29a5299f3f527e80d1e4628d92002914588c000f489a12c1bc171f33df1741cc5f45cd6c2090d027204001cd30a6049a91b21e3644d86f,
0x13ecf4e3e8003d2618a98960deddced41b0908c0eb04a71a4c0db1b30720963d91622685c0a0348fe5099f3f527efe501a3c8c51f64005228b1182e14929806a41c6c3688bc86813224000f498626a258378186fc4d03141b,
0x10a45162305c29806a41c6c0007a4c30960de4d00c3f6836dd11804a4701023c37e138da91a84582a2341b0fd6767c47c1306eae341c94267cfd49fbf988c148a2c620b85300d4838d86d11790d0264490b1d343610909c84,
0x17a71f6404460b85300d4838d86cc20c86478148a28003d25504b06f030e05bf09c6d48d499c5508a8ea0a84011a7c47c23806c0b82511e2306d40a0258f67bcd84854361090b2139086d19f3f527e80d1e4623ecf4e3ec80,
0x122c3e09e13f284fe6232038c4f4e3e85c29806a41c6c45c1064323c0a4516438003d24404b06f138daa3c2352662082280a82a30c4684006c8e05fa1b094dd0211f11f06d50b21305c0963f91e2304540a47b3de80e311f6,
0x112c1bce9b8879af388d8142260949e13f284fe6232038c4f4e3e85c29806a41c6c3668b820c86478148a2c87910000f48dd12c1bdb52351381163c4150802351c0366ea1290d9d336af35e735b2604788d915072050f89ee,
0x13a6dd9c61b604a4588993c284cf9fa93f7f3119e9c7d1da42c871b445e10488c8a478148a28003d25ec4b07400239db6bbf85af1dad10d2260e40a1b122b22643a2e083218a605c03520e404464068f0291458c51b0001e9,
0x14602fdaab578364e49b0186fc271b523508a4c20a83911a7c4f70f806ce35aa21b3a6858a53cd8fe4788d8149164f0a133e7ea4fdfcc468c4f4e3e8ed216438da22f0824464523c0a4514001e92f62580084a42e8c1e6c1b,
0x11b8258011b604a12889a38028fd82047f29a5280d0620b9232469b40824464546c8c48f0291450007a44b04a42e6d81a02523244c0a47f2940691b14c8c51b0da0412232291e05228a000f497c12c30c2000a47020825004,
0x18a89c8f91324df028fa02f804e96029d709062ca100026e314610960ea1c402bf629a1280d21729723cdb23d91c170310002f63704b002468daa052350911a8c58212901780d3a8284170c784d0bf1188a1b036c000bd937,
0x102f184990453e20b8f813007324a2a11d22f244fa1d705e122013a5316084a405e034ea10b84a284170c784d0bf118001b936e5eca88960e2008764610264bc8700033a61caa1412223144b07100a3b009c6121c23635005,
0x1278509fca3d91c63c2685f88c000bd8dd12c00810bd33167d8240423ae750001af30e3d061c7e25e3b01cc439291708bc4647b238d79b504a0009a91b1ba36c4d8960ec7c41745a3e04c0001cd36e674ab1352364444d8ef,
0x18a0eb8001cd33a21c2a8021d910e3f4943fa0f1189b688cf911ec8e0006e8db99d26a4446e89b12c21c764438fd2522a1f226501002a7280af2e4b2120684788d81492a538fe8400788dd18a16926f91ee9b535e44c12c90,
0x133a4446e8db12c008229f12640b80b9f026110c778ec000674c19111ba36c2b0392604380b8131de3b24c9327bb010f700505c9c88c4060288f64705c0c4f2dfc93c80b258c784d0bf118a100033a61c888dd12c1d439802,
0x106884a4ea170946d8d8114938170c784d0bf1191b497000674888dd12c0084683600a4713949a80d0164b14247b2382e06231e1342fc462292700019d30e4446e8960040b8f89f008a0e49912f93326cd782588c8f647000,
0x10bf1180019d1ba2580101423644c1a02542c6da4fa120b863c2685f88c8da4b9173de7c4229f293c000ce9881ba2580146a042179c681a2940d10b84a7f274d090003726dcce9882a643c6189712c1d6350212901780d14a,
0x12268f64705c31e1342fc46425288000dd1b42583a80200b0113940579701a4b13c284fe51ec8e0b8188c784d0bf1191a36a46b284001871ba2583a80200b0113940579701a4b4a03e445e4f13c284fe51ec8e0b8188c784d,
0x11380062a4964240d0a5c5c23445e524a131e1342f94288c0006e896004120c5c0a0425200d14a06885c251b604b28d094a2284170c784d0bf1191b497468da91aca10003744b075005244109480bc068a5034236f740a1af,
0x129a1740d49b8a92590914928445cd7a380948c41e1fd92b29a52c46234f911ec8e36a0948a000268374618960ec0b8f89f008a0e49912f000674a8911110db627450000778ce8870aa0042698e0c0084009480bc000e68c3,
0x10ed1865400033a61ca89412223144b05500a85c250349305265401a8b845c8d1af36a0948a1479540006e89b12c1d81a4a942e1291883c3fb2565344694a469f21b504a4511ec8e000374618960ec1411cca70812a032001,
0x111c004618406f48e428136000774bf89005605c618406f48e428136030e05bf09c6d48d499cac68c745f0a120c60d00094e29617a558f23acf4c2684874c63cc64aa35e0948e91a22e450a133e7ea4fe2348e94a0006e896,
0x11dad40748003ba734d60dd18a2303a8710a20041291336005235c1e08a4c40b8003586746e8c511221c3a89c6d4e051a933000774e699e118005000306e22143f93f284fe50248e0003c44b018138da9bf235266000e699e,
0x109018c2d18c003298a71480bc5099f3f527f118f048e94b2b4000dd1382581c93021b2c8098f01db2d0001ac33a374628750e21600a1138ca094f79b00006b0ce9541ba3143a814227194129ef3600e4984b2962434098f0,
0x118c2584487402846c8983404a858db38c3e2116358f101e3c8a614909a068c794796b2d0109427f311a52cad96c62ceb10c054764f048e0006b0ce8dd18a25822c6b3e23c5a680f96b2d2578189672ba5810c054764eb33a,
0x1436235e6c1523c46c228143e24587c13c7f32b40019d2a6468880dd12ce350b14a068849e691b0292e09e3f995af4c0015321e3c46e8c612c2250b8340945291b38d6f06d812919226509fcc4647b23a528002a643c788dd,
0x182a114f88f805c4788d91802929cda913936094f79b025f2ecfb3d396e8f6474a595b2d8001ac33a3744b3cd42f27c25236298e30db44321a0e4984b99744f0a13f988c8f6474a595a759d33d396e000d619d2a63744b036,
0x12a64dc878dd18c25828064472005d405d0345241a4984261090d83611b054229f11f00b88f11b230052539b522726c129ef3604bd1ec8e94b2b65b00033a62caa0dd12c14032239002ea02e81a2920d24c21308486c1b08d,
0x195a000ce8dd18c25a60085008d55ab93926c508a2b3e7ea4fcf023d91c000dc97b2c62584834476e000f59df34660cbd96323e2401582a3b8430268131e63b6231e091c0004b06d0b0e350b14a068848e9bcd278fe5e9800,
0x196c7c82293102e264030926a025db19021e203d9d0ea94a3cc2698e043308c604897850a2300033a5ec6e89611c1e08683997e4c1bb3779828d91804a36c0948981442e46e5f4ba97a7d9e994267cfd49fc463c08f6474a5,
0x1279014eb94a29a068a34b61e6134c74463e80be013a5043308c60489785080019d2f63744b08c360d341291622605261ca595a3cc2698e043308c604897850a2300033a5ec6e89611d260daba84e646ca52380805340d146,
0x1470100a681a28c0866118c0912f0a14b698c000ce97b1ba25a4c1f22650288d81436a44c129b695a5280d146043308c604897850a5b0003746746e8969307c89940400a9ca033f66a84d19f3f527e7811ec8e94b2b5e5bf9,
0x128e4f0a13f995a8d1b52359900009b8dd1342581c9ee2600b8d801723126c7781494e464f91320690290b8500948e51b4c798c1900094a0ba068a3021984630244bc2848f6474a595b2d80019d1ba259184c109406262cc4,
0x1474fda589340313051b2300953291ec8e95f32252c460006e46e89617f30405018104df63c0c30805300d4c947085ca2b3e7ea4fd1ec8e96c4ce57ca588c271b5235990000de1b91ba25802c044e5015e5a6f92c8481a14a,
0x100c3c44900f6a0ce84b8626c6140810ea44aef5a9081476ee4200461847fdddbc50788dd189b62845159f3f527f118f020445a8f25f9100826d26623d91c000dd0962920681a4c92360508982542c6da65cb695a0006e896,
0x17ec1343105f0b93390a84a99a6dc8accc47b23a231420002589703902e4384c81300c3c47709712403db1b50674408750186a85099f3f527f118f01b197e44260a360946de66a2d0826d26623d91c0004b00102e4b84cbee,
0x10720ae264a800061cb49512223cc7588803ae153b9b422a0948d1148080153927a3e80be013a5000798dc99b2fc5a4798d918425c3683903a234028364e49be0291c3e875c0a02f09046a013a53160d01094b290068a698f,
0x108c4f49d00034666cc39431241d4158054e5011379179a26be68088050f2ce71ca07cda0b496303a591b48af0105ac5884627a4e80c94192c120a598b3e80be013a50425200d14d26533c001e63726bcd197e18625c4406d,
0x137268cc197e2f63e46189711e2203682b9a69bc001a333661c9b8920ea0ae169fe3640c020a05400a00290462884f8001e73ba68cc197b1f62504786d00a22202272050f2ce89ce3940f9b41692c6074b236915e020b58b1,
0x1034536678003cc774dc9832fc5ec7c8c312e23c4406d05605e6891735f35668088050f2ce89ce3940f9b41692c6074b236915e020b58b108c4f49d0199a877c151db9a5034a59f405f009d2821290068a693299e000f31dd,
0x147c1051683c4087f8180c11060280240c0fc021010b299e000ee9ab34860c4786d0720ac0b8767acd91ed0aa0007801c82c282064241433b61494023e0828b41e2043fc0c0608830140120607e010808594d681a62c10948,
0x134660cbf1552823084b8920da0e41591a0289de6d11c3e40da6827a364ef0209f405f009d28003ce798dc9853065f8b4955282474798c212e1b41c81d0727b8d802e8864608a800306554888780da5040c84828676c29280,
0x12c8da4578081625ac2313d000798dc9a33065f8aa8c212e2483a86d0720ac0a4da2387c81b4d54de4521bcdb296068a69f405f009d2943402f2ce88880507381f169274729b416303a591b48af0102c4b584627a000f31b9,
0x19ba220141d139c7281f3682d258c0e9646d22bc0416b16211a6c94027a4e8a414b034534001e63ba6e4c197e2aa25c4908f0ea1b41c82b02e9c9378053e823417cdc804e94a581a29a7444402839c0f8b493a394da0b181d,
0x102e1290a9b706910c8d1149bc52c0d14d000798ee9b93065f8aa89712423c3683905605c60a7f0150303f0081653511e041500512068003ba60cbd8fb12823c3682b0293688e1f206c2366aa6f00a74c448293b0120c6021,
0x111e1b42c82b02f26e26117229354e98293b0120c64d726405c7794b034534981b121604c87ce07967444402839c0f8b493a394da0b181d2c8da4578081625ac234d92810349e8003cc774dc9832fc5ec4b89211e1b42b02b,
0x12e25589b8dd18a21c2c84f0688488d425964f207b82d3d811498817794000d619d2824dc6e8c511221c141cf10e0f8029d0112244e0b6738c000b896e1e403e708ed02643e700199bf036678003cc774dc9832fc5ec7d897,
0x130a6046e8390260442698e0c2084009470ba000e58c5134004151e021414a1ba3e00079cc31551f636c8d33b06886d09410052760244e49c60f47f8fc020f207c0f705c0b4f91ec08af291ab6a138fd0988173e04c0001ad,
0x110a1d43682b70f33c001cd35e67cab8fa11e1641680f002066678001262460a84511a7c47c03605c4788c0148f67bc0019d3025509f91b1321d437855002cf40ca052860c1de0031081c8020820147f45fb7408333c001b9,
0x139c0f8b493a394da0b181d2c8da4578081625ac2313d000738d198326e374618920ae0ac8e01406d3684693000a05d391f22649be6a9d11100a0e703e2d24e8e53682c6074b236915e0205896b08c4f4001a330e60c9b892,
0x10b400430c320b81361781a31e51c001c9376590998c413608ddfb84320634a24ea0003ec630910da15c17c0274a0008a8c203a5a1ae83e0005ccb78eb15b1324d9172293b0fa02f804e94778ec04203cc80f479674444028,
0x10ec1b41bc2a4faf207d02e21843c001e930250ca011121e4243901b81b0c43185a014004608610b80f026c2f0353c4c79470433bca58344247d0001c9376620b293518a0dc118f309b3c0c80003923ec630910db03618863,
0x13ba26c4783a0029f4083c81f40b8f884582a3ec438360509ece791723af29f400033a61cba07608a7c60acf41f60d93dcf313405c979b28120948a117234475e508705073df4013222000f49c9376674c21742ca37462885,
0x10be640001ca33a604878c610e1c82a8181d2d35a810e1da000e690f11e1c0288019d61f83940c1780286083c4007f51748108242c774f7000774e69af30a6049a90f1f426c478720aa0040085d0c80682814c6c10345e800,
0x12600e4001dd39a54ca890f11e004f7b3c05cdf8f8130000734ab10f11c005b70760a0d926c0aa000774478390593ac3f0728182f0050c1078800fec6487a5288d22e9f07802082a22443c860ee31a7727bca72913e627450,
0x13ce6bcd19851f20ec1b82b462129e2a36184000f39bb35e68cc297c1f20adf8be710c000c59141e63b01e22e70a104da0259fc8dc2014c292000c097f2ce36c4c07706885c8d04a0286d4898003724cc6d0777020619e4fc,
0x13940f9b41692c6000b78ef15c068a305d042004c8061a081882823b29c630ed0003ba6b8c015511e1b4f70399f243809d0367418875018268000ee1cd2aa3e44786d01e3cc269dc0544307700039a3e439055180029e2800,
0x146e534ee040055414ed18c36e454001dd35c5ecaa8fb1e63784786d03a234028364e4471378143e846a7783404252ca40002663cc6189c0ee0744180485a1f9170089b22c9bd0003ba6acd21852f63643683905605c141ce,
0x10284688e03406c8510e8423ea0be853a6042524a300030e504628980ee0083586f040124c3a4408e67811a45346159208437c019c953df3f47dc95980312649ef00022c310320010a01828204d320084a305c0354210a84a,
0x112e1b41782e3e67be270398bf0b08582a3b89f17d09a1cd0c4070960b4189b1a7e0a040c75bd68182f00507310541c2307e162020da1b11868e82014e9fc8588b0142340d0a59150006accf97b2663ec6f09c12e1b41782b,
0x11d86d0d8916028454001dd2c63ec6f0ad1321d43703905c7ccf7c4e07317e1610b0547713e2fa1343984b43101cd8c2d0622063ad3f0509f7362861b11868e82014e9fc8588b0142340d0a59150006accf97b2663ec6f09c,
0x10948591d0c34e86dca511a06852c001ab33e4cc7d8de15a2704ba2e9bf0b67520027a000ee9a030a5ec7d8d911e1b41581d2d6590233691642bc0407e8188027d80a8c9138609f30780b9171ef25e42c208390544408690a,
0x12966d0db9b122a74c449d03ac000998fb1e43784e09705c7ccf7c4e07317e1610b0547713e2fa1cc2680743112c168313634fc140818eb26c8e80017e2aa4cc878fb1b22704b8900da074b596408cda4590afa1b0be87230,
0x10e805c97bf4072270f736a05c8d4f99339ec45c001872e85543b05909e8b81e4329bf0ae06a009d44f4001dd376680bd8fb11e1b415d0f1614468850ea0c2200288d4600d88e11647430e7f04a85e9bc0a27442c5288d034,
0x112e0187789802e4bc870393626dcda11a2667b8171f322e271b52359ec638a3021a14b00001872e84586f0769d450ca08520908f4f09db0820a88810a3ba04c268ee1e8638c580030a3083785a4f60d9f911c00061cba141,
0x19d5155019439cc8ca7404a6ac8dc618406908e5120500c6004a70613bc06826ce73646d412936272000e59c92aa3746d8c512e2400084046e8e42505042a18c1a00129c52c3081a26c136738181e61647480fa2945881363,
0x10da164288080fcf68023d810414005239184000ef97f2f80e41781303a5ade88460007acd199f26e4d06e8ad1365ac0e8467c6808181fd078000e499f30659cb291d1f22b44b8900142fc4103c0087f8420304041189f0b0,
0x14083041800a106200001ab30647c36839028f583b8734f13666c22626c1428e8003ba6acd21831ba1b42c83900a1cdb74d99f74702d0010c4000ee9dc356690c18dd0da1641c8057ba04e160ed01e398070eb00060c6e890,
0x1028000c397426a1dc3ad154e07d27782131a0f82413b282000d596f26a30c4a0770e87401f029a2a751380423e8762778480424eca0cf29d4000e49ab3164d47d8c31221dc3a06d2833a8241433b61494023e0828b41e1fe,
0x1a4a7c497d168730248884131a760001b030a604b89431ba36c6109a0ea1b42d82911538e0ad2308a000ce9992e250c7a85b138fd1b501746a4cc0019e10e16427bc807a3dc4802d82a7b022bca000674cc96d28616e8aa70,
0x19b40b8f68f95f60407d90006c0f44689000a9c9e59d13942201f368a0c5a4b191823c1750903429446c001db39a60cb78ae1341e0368089b01fa8d804a3e2c901082014308001ab34860cbf97c0da0e47980f9ce3982cd24,
0x12f854c9b8dd1862503681d2d6f4023529a504f49d3e422a8e0252150685291cba8236000e69b9306268490780da1491f2040820c1169fd07830293a0228050c001a43065fcbe1671241b43205000329e4c8ef02f344981ee,
0x11281b4e6bf807c748148002e25b4a98f31e23743b51b9b02c86033e0fa0f13fa2d0834ad0903447085ca5147184f911b4090006f0be1531ba2a44d0940da7559c029822758c5c960903b4ed813500448a2141276000c3986,
0x10954b9f2236184528a3c090005f0a98dd1342503688600b08c470364372584552d75e3e01711723a0508db383ecf4c109d6316120ed8ed50004c209f021e6c889c4304a8c4db14d0ba51e049442824ec001ba2f854c6e89a,
0x102e04c8634e9e41882fb8c321088241d80527409d03e7e445a91014228094ea1b50849c0252142368ed1c3a80814bca093b1808c4a694a00061cb31531ba2684a06d9b146c6007d0789fd16841a562c9093d00694b11c217,
0x12363dc6e8c31342503b0013ba0aa739db31a000d80f71340057e9d6316000e69ac2e254c9b8dd12e14a7e86122c0040a06222814012a2536ad482511b4768e1bd3a808030118a2e29a174001eb3465ecb31532a23744d02b,
0x101e0047a0613205049d80039c5589b8dd128154019db054120eed3209aeb82fd342824ec001cd36e61cab15326e46c7b8dd1862684b8940ec156969d692c12299afb3db252531412765287c02e22e7c0001cd36e61cab153,
0x10433a8eb18b280120f09db05477426bae0be170a38ec2147c01c90d000734d69531ba2683700210c0161188e06c86e4b08aa5aebc7c02e22e4740a11304a8c4db14d0ba51c001ba35e5c4a99131e23746309a0ef39478059,
0x11fef20080f705a3e0f633c08afd098bca3b005e921f40903c0f04ef31603c150211e8778c85382600e42c86229a51c7610a21a440001ad2a63744d06e0042c298846078808ff885688dd11b2300954dc8da17a64ed89d93e,
0x1028d9df41c1000674888ec0e60e83cb4b6a2205dc8003be688bd95923e0ac2823b44a1001d0c21780286083c0f2ef1a88814028b9dc846082cf8b620547cd767705239e50c9e8289d47389d9c19c6741b382938d0401e8fc,
0x11da374490021820f0053bc18420500d3c7721199f16c6bb3b8e7828a774907a20547c134291dd3c04e89e9430b2188001c92fa594888fa1da248438730054e912850476100001db3445f4bd91f05748cf88f805c4788c1c6,
0x104a6c09d13d286638109473b6000d81652a83b46e8c51342486080a078309de081a78805dc84667c5b1aecee39e81414052a768f6923dd1dc4480990a0554f43105921c4bcf791335e094d813a27a50c001c92fa594aa0fb,
0x1026105eea2ea7e76c871af364094d81430006c0aa0ed1ba3144d0926909d45e00a1820f1de351102805dc84667c5b1aecee39e0a29da05a481487323da06f747710f22404cee90a0c339e99801a7c5342e90e25e7bc899af,
0x1a869c0fa2769de5289d13d476200050c40808d82523136e5346000033a598b19111da3786109a1241dc36d3b7e4000ce9412223b030d030023982c8001f21c8280030fe01004355000794ef97b05a0ac099e00541488523e,
0x128e6ddde1439d44f900800344674c29552223b46f09a0ee1b41c82b45cd49df20544a4d69e505a088edbd040a027682419031a1fc59008162500a1cea27c000dd9a230a5f4aa8c60da0e415d41162cf82316c6bb3b8e7828,
0x15f63e0171f33da000d799e282444788c30371304788600a22c14c960006bccf1872223c46181b3fe0f1dc8c0103519de1439d48049f000344674c29552223b46f09a0ee1b415b486a22f1dc80a3fe3041e5444ec086a294d,
0x1a84432738131e63b42f0610c803c008e60b25342e94736e0006f09a10e1b42c85039a0f97e1d21160a41e88a1215248e8145f64587c02e3de0e4970173e67b4999b122a000d799e2e23c46f0c310e21802c2311c0d90dd48,
0x109b534a694a0ba520c6990368000ce8de18c2684a0870b23b1e200f3ba3cc001cc35e6144a05901c16e280011e417c001ca33a21c278038181f8054eb1881e2898409f6d811ca249ee14253c4ea944ee751d6280120ed18d,
0x145c10020a3922014009cfb0c843a7b80107329e2749925c3bc0b8f11dd538a694a0ba520c813e3686c40019d1bc3184d09410f3ac3f3b681880d0000a8ba31117078080105b02394484427b8500c952e53c4e0035307905f,
0x19d602a898c44701e0203604728927d8509ef29e2714831a3c1df90c1dc04c858f229a1900085d0be134ee80039a6747d0c61341b5dfbc421a0e4978f0a9e6c4da18d320000ce8de18c2684a0081641f82340c40002a2e8c4,
0x15f63e08982e04a7bcd9839a384b80c01795e7ccf6933aa23a40705b002174a53a67a64eceb048282634738f077e43c7701321617c269dd0007347d0dd18c2684a06d39a0f97e1d21160a41e88a120000b896d1e20703f40c,
0x11281b42d81b6913a1a5b561861011c04a42c0d08d81423a6d4d9113a92094f79b30734709c93625c06074817a952be9213331ae99e9949298000e699e30a5c4aa8f118c2604386d0b21440d8012360501a11d425526a4552,
0x1000734c290d1e23184a06d0b606c3f0080082c9b78461060e687c2d3de6c8174fa1f47c40804545c3d8f64df9f73dc16ca789cf2aaa14c27c4eca40e71e0efc8610f1dc04c8585f1e4134eebc431a000e698521a3c463098,
0x19f6d101e34c69a4d51834a69e1287690e2228e02014d0007acf41cd3726bcbd9712ce3c46e89a0e00040288b4e40a64b552424f181a11e236635d33d30005c4a99351e23183c54aaa75440d5551e0efde213b290635d33d3,
0x121c000e69b92f65c4998f11ba318380010c4d3aac34aab28ec2052f29a4ecc69b445e1491f14421c44409912000734c30f118c2684a06d3e110e9b9b631a6d088d57294438099120006e8c31711e23184d06da62808429ee,
0x19280b88b91d0286d4899f004b10eab9b642d56ca61490b806aad2032224382901347c6d089144276520c6ba67a6000e69861e23184a06d2280940a4fe236f181e8ff020f207b82d3d8114f89161f0f29a6caf69e635e98ed,
0x13fa11a16d0f9f6000ee9a130a5ecb28fb1b223c368390fc010040831650b42322ea1f37ca601a6df5467dcf7266db40bc2c35e4b89f1481ce3c1df90c02642c2f8f209a775e218d000734c295218c25036d525f7524f68f8,
0x123514aaf8f705a7b0229f19f46d4d955e45d37e7dcf794f139e513e2907d9e990c02642de218d0be3c8001ca33a614bd8c612821c3687e818020050b21821181e2003fb3ec001dd3425948e08f0730300507e1820201e0b2,
0x13ed3ddb6c5089d264001cd342674c29812a24684d8870aa5300d560aa35847804d77e775e255c290634001cd1e23184a06daa4beeab0f805c7ccf693b3de0e6ae90f02642de255c31a000e699e1e23184a06d4361099da13,
0x10aa4501281436a46e28834ac83dc169ec08a7c48b3ca000774ce98b26646c880dd13626447a1b084ced0991a00062c9b1100bf48cf88f89fa479e34e99fc85d0d949094e142101a4608590994a2340f22ec0eabe8b888841,
0x11d87dab13d3320520a213e000674788c612821c8a0250286d48dc7e06852ab2916accdb627450932000e699d3165449991b1ba26c4385542d3fa2911836a0b8129ef3613f5b6c4e8a1264001cd33a5449991b21e3744d887,
0x130e3c46281d2c85a5b483e15e744040292d62c4ec046090808a013d2740c275204288000f51ad2363c41581321b3e6b3c4e8a0000e699d3164cc8d90f1ba26c438710aa00509c52084855095674061491f1b4ac72648810d,
0x13e04c00019d2ac43c4393d08d3a8b613b9dd38ce802907b041e4bc81183e81b02e9ecfa08e9ef87a0e5e51d543a000f49a133a630c39812aa544878fb1bb494f88f83aa8740019d3185c4881d8052120ea422084000d698b,
0x10300683113429d4f1bd04018402860a370782043fb7445cee40404140acf9de4e60a45b0a181d9d4804b593e162d76b6cf635e52509025068439f41142350f21ea147a67d8001e933a630c095521e3ec6e8453e44c417017,
0x12684747c8ad6d25905781d0105ac58846ae220a7d80a000774cf91d15a23c1c8370081f8418080602c90100034847415817054780ed85209050e08cea3a24ec001eb35a61cb90f718a03d9d5160c23cc108011d539ca385d,
0x10c01682527e42a524001df37260cbf1341f624036bd80a0f6a6c57418820805239184000cf97c23a2b41cb692c82bc0e8082d62c42357100067c8e8ad05605c0e96b7ca119010303fa0f0a4a153688bc001c933e618c1965,
0x100b08c47036aa486ce98003105c4b69410b60508a9167bb4461635b02642c151dc4f8be88d0e61340d0074312961680d27e3c2440d904147c3ac4b363206534001ec3be60cbf13312e2400082a2167700984d1dc3d28e1b7,
0x11f63dc4c8900ea1d0368550020b8f79f3073139ad57a1e039dadbbf2160a8f0a3e22c44c001ec39a3dc4c0940e81b42acdf45d3eeaf40d6da170a613e0006147d8d91302504786d0a3588c81d6090634a080018c25036886,
0x13da3e24a02e22e474210143e06d50a11b29d10c128340806d90b237292530001cd374624c19712363744c0730da6d9a782569a44c8b05c2983b48700039a6bcb88f11ba2603a070072d6a3db5b2160a9401130007a4c091b,
0x1500510000fb1302503806d068468a5cb2aca266b637e69b2bc9ab4fafd5f4da0f178e03d018f23ac4448590e1da14826848026784ef1db218170a494c2885049d94731e7d417d0a74c086bc9460003f04c09411e1b6bc2fb,
0x11301dc3985baf142c8e8145f64587c02e3e67b6271ef25e3981c91501d0b28e0ebaf46c82093baf2a00a210f1dc04ec00003063ec4c0940da1447580eaf43982d00f0023d03084d3647702082a22242c7685c31e086bc946,
0x108107d1c374094858da9b20680948d915b04bec8b0f805c7ccf681789cd20f792f12c39912039134d8c070508590c49c9031d64d8a494c0b418c008610b86cc001ce30a610b895518a2604806faf142c8e8140005c4b68c5,
0x13b6432c205c2985049d800372678a88dd13025036b489d0f69ab1396f406041102014d8c618970800191c0921d212a9223045a2fc97b74072f747710f0276014014c288271b52350006e4cf1511f63744c0940db3a06187d,
0x11281b6afc0d94f13a2905c29852c1a1490006dcd099d2ca4d44c0870aa3ca2704dafe778c7821af25180019d1f82604a0870db5908056ca476150b03423c46ca493b1f07b8f88002203744c0940f01b5a79d695e120099de,
0x11e43b02e146292530a213e0002604a08f10e15aafd659ee18c00d830c21347958821e04c20d8050161d18ca89fc6d4d92142967b4128345f645c8a11ab04052c305c2925109f13b28e63c10d7928c3e08b1ee0004406e898,
0x12ce58c4814ba64069d705c000734d61712a63744c855005592b600033a5c49b1100bf0f6b70003d2674c090f1f637443875b130f48a81423511eaf9b536444d1740daf56043185a0021842698f28e4c14002102f5febc8ef,
0x1298102c811705c62ceb0003be734db9af3585f4b895322643c6e80103451ca482106955c8d814226094db2160945391c18b3ac000db9ac3005c4a98dd0eacf4018840e4000f589402c044230b040506da20003d0684c197b,
0x17a651dd359322d5497d8f805c7ccf680035e678b89352223c44d91b0280d08ea12a935208b02e3e6000d799e26a444788c3036db82844e94f264001df39a6744385502285c1a04a2334dc0a55729406a5302150218c28239,
0x12340510a915094dd1193440787f85f830014214410046ac8dc618406dc8e50191605c7cc001e83b86bccf17f2e244478815022094da9150940510b11ab285391c1b022c0b8f99ef0006bccf1802e255078834236526c101a,
0x10bc520398aa6c81d8001cd33c5fc6089c11a048a4597042a04a60400c68e828596b2b649eb58f2764bcf79de0a4784a20ec0264308718b3ac120ed94100055caa0fc128044a501ab28000d799e2e24447889b12e52c1a594,
0x133c5c4aa0fc02406258c55474454200142981708d597b29664c58480a4504a24eab2ad1cd81db3bc784553640ec458171f33de409b189700c2600b93325e271b5235000678b89541f83c40901895d2c4318010be134c7821,
0x10a4120a194027a4ea751d127766c8136312ebec0309c1f0261b502e02e8d4f99ed2664bcd81ef3b6778f091002643087073154d903b00033c5507e01240814aba14327b3a8a09690900f8eb1d0b3476cf0873154d903b000,
0x120148eb21f11f00b88f11806885e7f9490940691b94d3607bc001b733a62cc097f2fc59caa09b030df5bd0c30805302e01a4705202502142c52a77d933e874c4844c07abf0da9ca04a221b41b4a0c58c20d71ae88f50218c,
0x104a8bcda4f70832991e98c0a4120a194036076cf091094f264ef44e25e3b00990c21c000ce9541f82491883c0950c8001bb36e5ecb3839081674001b733a62cc097f2f659caa09b0021902e8500348e4a60003ba5f04d801,
0x10946bc8f4fe46e5240d14d080000f59cd36e674bf97b1b43104d88f00274c14d703a35b0ea82eb3e7bd1904a3644627f237292068a68400007acdb9ad33a5fcbd9541ee3686289b042519e981a3ec536cf840471682cf1b5,
0x101e0047a0610007382b85300348cf88f875b3f6cf9f67a6086d1a3a28c85d1904a35e6c88f4fe46e5240d14d080000f59cd36e674bf97b1b426c478014375c19dd8c20148cf88f89fb688ee04d7a663dd318c4744681a217,
0x16fedc5b93d405274c211f67a6084eb98c09076ca013d0553a8f014428c531098003d44d87b8981200e41e1fe17e0c005085104012c7cea40650c001eb3d059c1c81302276c1534c216000bd9711ee3c4480700720387305a,
0x19dc75cc63450904e8a04ea0006e4d793f2663e4788c115a24c3681321c4401c8413626d0129ee2280ba7f0141f246df83f2069401f8bd43aa21814cee3aed14241db2184e8a04ea3a68490d800372620c18fc15a24dbd07f,
0x13a263c148213b0636d51dc2140aad4cef436848fa1d31d6259b190329a8dc310504744d8001883065f87c8ad126240088efa0605c0992f21c0e4d88252667b88a53b05d3f80a0f9236fc1f9034a00fc5ea1d532021814821,
0x19c40a87a1de46e7811ecfb1868e91c873690db9120003d4770e717e12e23deb0731795d2b94d826c30d1d0003c067cbf11d15b6097d9161f00b8f79f33da0681cc4e7b2be88a9b11cc26a1651c01d0c4780ed1cf6947a04d,
0x1294000f59df30c4dc8e89b1341b009b3e6a2f440220210a000f59372684806e89b026045400ec3c003c150f43bc000e71861ee15ced848054630ee4a609b6b43001a4fc534f01409d451031050474000f51df2fc25c4790a,
0x100701002a7200066cc39692863cc3a81d6c96c45507d47c000ef98626e4744d89a05847a6981400068ccd9871241d43982b05476cef8480a4504a20003d66ac7c89447146c253a84623001e1fd0616c10a8341581d8da22f,
0x115aea2baa311800f0fe8304048128d05247cf902093d2866c8da8003064dc9a0dd1b42b44d89a12421e0a82808b4ee921f11f1508771ef25f0e409c092140a8f08523664451e9da2873a8a091523c050001ae3083bc3a873,
0x11e63b03a4ee7e54893800030e5bc9a8ad0ee1d43a5aa3b13bc149f43a61090b21328275ced00035c62c9f9362662b436d10034518a5021068f4d0a1f63184f4a04ea282000d718c2663ec6f0ad3833b9b39cf386000b78f0,
0x1a283b88791d00061cba0f91361dc3b0729dcf50e90293a6109099d72753a8a080035c62c9b0ad9dc74ade0293a76eedd5b922b0e48c91c22c75c9d1b32140a8f085247a50e751413b4000d718415a1d43a3f17e42180018b,
0x11b61c5de1b4078095f75c04081489e9430007ace69bb2f6594a88db15a24844cee9ed4ec8b80033a61cb78ad0ec1cc3e804ae8214180813fb6801e22f0826d4d920447a000f51bb33e5ecb28da15b42c0d1900bb40ea10e6,
0x10fa012ba0851020c2ba9fdb800f118be40946d412dc447a810295c3b7e4509e94342e46ca580030e5d0a89381f22b449076026438880390826c4da0003065446f07104a6c8d8841072444870132140a8f0a3e0007b0a88f9,
0x10ec3d29204d0b217c001cb33c21c011d6b281208d1170006bcd699e2e226c3b013a7243c97d14a2f4928b4ef0b20867394703542cc6a3e090148ee90b3b4782e294b236474f702e3e645ca0143000678c39742702b449076,
0x136e6b0cf1812e254c6e89c12e15c2acea276502e384831b72a7b1da00061cba0fa1361d80990fa720e68b92f9df72010ce728e06ae49ee05c7ce7b1173b442cee80030e5d07d0c51361d88d834a165248d11d00061c62898,
0x16908e5120502724d80c1021d2d8c0709712818c2d006002262e4017266271b52350007a4e59b733c5fc6d88700b69c2923e4653a02535646e30ecc8400312bd1c934b1abfa990f401e271b5235296538a3821316520001e9,
0x146e30c202396dcbfacc85a95e0065318e0be1347a00f2203b0099b121e0e4978f0b9a8541a5c929c52c2f148b96774859e0234450f702e3e645c4e36a46b3d8001872e83e83b5a70a48fa741b204a8c8db84a6ac8dc61840,
0x142a000f599e30c604a99341f23745689c12e15c009db0900a8c61dc94c134300010bc000e69ab1f227000dcc6756c89ddaf9d477ca18520b40042f0003d67a4db99e30c604a98f91ba2704b85700369c2923e4653a025356,
0x1235724a411400061cba09c1281d8d8dcc0723c8978f0478136e68523c2778c79443a20a810cea822764c5940290178a700036e6b0cf1872a23e46d89c12f6b2d7040aea302b99dc1d76bed2dd02804f67523d408512e794e,
0x1a841647480fa287707710f05570cf091429d724a421506852c8d5ce3dc0b8f99171de409b189700c2604e36a46b3d8001ec30e5d04e0860ec182e6d4225f4501c8ee21f70ed91440bc53ae91ee05c7cc8bdce9ec8541a14b,
0x100c2600b933138da91a80035667ccf1832aa5449a11d1f236c5689c12e21c20237472128281b726d10c0c10a1d20a8071de0c616ae80010bc538001b735660caa8f91b6270468530028dc2004a4726dc2851826c18c0c0f3,
0x122f73a7b21506852c8d5c92904509e9439d574c001872e827043876b589f8205751815cc2f80100067cc31832fe4d08e8f915a25c02803b589f8205751815ce8b02131e182925c80b217eea90e072520a7215128409b1897,
0x12864f6755d33dc0b8f9dce9ec5a48a1170bc53ae494806852c8d00030e5d04e076215470150f43bc062e80e9b900383005abae104d90253637588136347a8104b8940a401aea09802e178a7169266271b5235ba47b8171f3,
0x1b5858db41ca7f0becf6c9b1f003c1710e1da7c009c373684488a1174088f49e9d107c4ea751440007a8f01c930c5fcb99341f21d8368590815d6d60c00a15cc318620bf75ee884147a810d905204b70cd890f0724bc785d8,
0x12833aaee0c20808c51b84a42a0d0a714b2904688e9172d2f28da1b7000674c38de15c2703b081772028ff8c1078ef1008462864f4b60ad6d2598001852ca2b8490370727b89782eb907cc001cb33c55488802aea30020573,
0x1178814f083cbb81491711147aef0208ad6d2598a01434021189e96c29a000c298115c268490214eb514a6947000798dd9a230a5544d06d0720e0159da0900aa998003563ec7b89a003041e40fa05c0a6b61d5ad67401f13b,
0x13e5784b6088a0c729b416315ada4b31d107c5a49d11304a000c39832c85589a8dd1b62b84d8920ae3d007c949371317e1fd460000c39832c85589a9111e63ac6e8db13615c0e90fbbe04c855de690189a8881a78ee5190c2,
0x142e128db11429451cb60ad6d2598da0ed22204c8900036e6186e0ae13424836baf05cfe08b8142360841a4ef4247d2f111304a534a505d28e729b41633a20f8b493a3e0000c19652c8558a98dd1b62b84d89a12415ed9917,
0x1276848a492f3de000d79542683c461894adf5b29b5c809a7741556b3b6634a214127617c001b030e6049b8f71e23744a0870aa00c015e386f7911803c3688bc7690e22204c8900030c5945709b13424836814a5446676834,
0x13e23e2c5a6fb914cceddce3ba122d903e9c6758e85e81d804c9790e2246d0a093b47877c2914447c8481a14a000618aa137134252f3533bce174a3a12068528978003025509b8f71e23744d0940ab65eb414882325824141,
0x13600951b1b509485ef50b008c808428304061489f14428e6d11f2313fc000c3166134252abc113ac0524b048a6b4da99839a7243476530bd24650a9494240d0a505d28e6d0a093b40677c2914447c000c316626e2684a523,
0x101431020236094534588003766e4d79a3344614a990f1e23ac4d06d072ebdfc02e39445db40142c644c0e8257da6d90104a0608c0fe83c29a1750b91b0005ccb39652a64e08e9131e6374630ab1353bcfa021a615e486d31,
0x14524e6a0b3e6ba0da912703a77b6de1da3ae120a51474286d4880416968ec8b11c02846c4000a1881011b04a42e534588003726bcd59a3344614c19632a64e04d075072185c10010c41411283abbe8a6a0b7f0bad2d1d880,
0x1000614b31532703744d093a82cf93cb5d7e40da912703e93bc1098dbdc2c42314a28e4f4a01b52201051d91c02846c4000a1881011b04a42e534001b9346614c19632a64e04d0920ea0e4313770a0641128212600e93cddf,
0x13627d08b8002de54ca09161bc2b43b5bb028000c396f26a2b43b875222d6c20839220434001852a6364371dab54120c68219de7d0e9dbb2d97bc8e0142280948821536a105de04a45c7f9188c029451d0b91b274500a1cea,
0x142e12abaa311800f0fe8417c80c11ea040a450c9edc39d4768a0a022d846a855c93e8b00d91b521e0e4d7825228000d71a433c54c8b0dd0ec0c1021fd5000f020be4812000db9812ca54c8f8fb1ba1b4173e73dd3b81cd17,
0x10688e10b84a4045b08d5c93e8638d91b504a450ed848bea62c10ac0a14000dc9a433c54c8b0dd0ec3c007dcd1e8184269dd3c00a8850ec000724db99e2fe3ec6d86e2140a8099de1db29ae88620a16b11d01a080ea01a238,
0x115a2a84486e090760a00299d47449d80035a5c878d33a72068a75f62157d118df73b6122fadc136a6c889825be6808b611d229724fa18e3160856050a000690b795322c1dabb5aeb5880020030a4ea00ff0c00837d204df6,
0x17c971217a36408444875c20a404cf090c3ae50e7514132085c001ae2e6594a893826644c7e0db18c2b4558890da0c1011fd79e0f118a37b52fb91ea040a570c155032143b0ed1439d4504c80219de7d0c600035c620a88db,
0x1bf4074999ee22858ea183405c051b40f97a8f9df91ca02108ced143424d14149d72d0d1ce9cea28264010cef3e86308f0fd06c86c001af35c620b69410b60c1011fd79e0f1f72040a4000f59e739a5f4b29511b62a844dec,
0x10c0000f61cc33c5446dafe4723c0205cd29c1782d01a50263ca389c6d48d4001e939a6dccf17d1b63104b9d0a0c0a44408b898f2cb49ca6d058c0019e30e444798ae25f4901cd421dc43ee1dfc0c0134ee02abf68c51bdaa,
0x140814ae191a2284ccf75febfa4757d8f805c7ccf69d722e4f4a1cea283804001cd35e6787c8aa1361d838a31b801290b834298524da8003d467c9a8da15a262fc9d6b8e120001af35a6784d87625f4901cd421dc43ee19dd,
0x1b8c0941f5c42d08f40e852c0650c9e93a9d57f8eb941bfb8048d11d5f63e0f6dc3c084ccf702e3e645c8a00039a6bccf0f91361d80b92f1de0e68190f000734a88f91121c91c040b415d4605fc29a06b011b504b711f723d,
0x103b818b5846bf07d13f1b59de51812bee27a4e810dc44093a8c7860222438295b209a04cef9d93b8428151db31b816e1e040c21908a1333dc0b8f99170006787c89b0ec018e883ebfc5a40019e30e5bc888aeb6e0681a602,
0x1043429600590021740d60700079ccf1161f22a84d8970ec1b6d021736aea012d757dd7cd188c040843afe05202770f0211d2284ccf702e3e645cb51672c6da0b094d00079ce699e22c3e45509a0ec1b51c040b415d4605fc,
0x1c0b8108a1333dc0b8f9917c0e428ee1d93be0ab0500039a6787c89b0ed814ef1db0006787e0f91361d90bda0aeb6d26c0c07c8104043e536a6c9008b1812094235f3bf04be920f4c104748a16a2ce58db416115eda4b218e,
0x127a4ea755b2b8643c1c92fa493bc2c82100251c2e81ab935e0b416b23a450f72fb1f00b8f99173db81cec82ac146407a60b0006787c8ac1361d8b581d08d81afc6093e84f49d4ef0b93a81080121d6c8c786031a04ee184d,
0x11f226c3b0219de51f0481a21477c1560a32182c0ee0dc18000cf0f913625c3b10fbb770f00001b641767501a2757270321b06d08ce53682c64748a1ee5f63e0171f322e7b7039d9055828c860b0006787c8ae1361d8235f8,
0x1090632e91493dc0b8f991742a8481a14bc1e4688a18f000678b90f91881daeb23d409734978390bc53ae914942a848001cb33e678aa9512683e46d8ad1397e4c65783a6086e4946c1c6430591d5f63e0171f322e7b40019e,
0x1b87736d91449d44e81f61131e178a75d9ba4524f702e3e645d0aa1206852f0791a228000cf0f91881d8280630c575eed5d1082810d911121c3b42902502770cd890fc204f6ff4ea3a24ec2f14ebb2428ef8f409a770151db,
0x14240d0a714b0bc5230791a2287b8171f322e000cf0f90ed50a9206025f8401c8ee21e4f675613ba45250921529c1780019e2a24d07c8db15a2703903925e43ee6dc3c016c8a200036e6accf17f2a23e46d89400a0e48792f,
0x136203e2f8f0b9a854a483429c52c2f11a2284cc4e36a46a780859ddc2a3b08800033c2703b06eaed6baed5f60803d0ef57509a8c460060ae775c209b204b7111ea040a570f0a6062864f49d4eac2663810e12ba57650a949,
0x13da4688e91422e000cf076a7204c979b121f722edce700072cd699e2223144d06fc02634a41dac2a000cf0c60ed7e6bc1d30006b4c416d28216ed385247d3a119356094db91ca37186bfaff85ab3329800b7e31c17c268f4,
0x12344480016f2a22703b0723b00a4241d084b042e0bc8bba3e81282e35e7b88e91422ef2b0d2122320d0a591a0006b4a90c51381d897839b9a43d0a813069858a714b0bc06b0cdc9c3185cee90b3b47830aafb3dc3e0171f3,
0x145cef020a3eae0440851434021189ecea2765b0001ad30e5fcb90dd18a2b8374107903e817029ad8756fcd6b23a45de561a0006b4c38f118a1d91b8406e83085fddc45cf76755dd2773b81f543c3445c8e94ebb28481a14b,
0x19d44ec1f33e2d93b8e861d6bb3d8fa4ef04251ea1e1a22e474001ad1ba3144d076ba12647a00f936444858ed02787aeee1c9dc0f8eb1d0c3b2a30ddd94240d0a714b234452a1e1a22e474001ad18a2703b0401848deee374,
0x13626d31004627acfa7516c39c4ee7703e3a0d770ecf63e93bc1094703587ea1e1a22e474001ad18a25c3b59e94f2647a00fa623b6f28132143beb801747c4c087de09500e4d91afa800948a61f09062ce707f0102c42313d,
0x118a26c4b876a620f2cf1fd94f1fa4cda13bc4683f8081621189e9b59506bc12c9b47a148a1e1a22845c001eb34659c7e0dd13626849076056442a3de022a6c4da117c34118b613d0003b46f0ae1342483b02b22151ef0115,
0x139c68cc19371f2374618920e20aecf4a79323d007d3121c3b6f28132140ab11c9b47a1491f22f225782541b235e0971101a228768a19ce07c1fc040b108c4f59f16c9dc4ea751416bb3d8fa4ef04263310d43c3445c8e800,
0x13652a0d7825228cf8b635d2d350f0d11723a0006e8ae12e2483b4a69338964da3d0a570f0e4a835e096ee94bc48cf8b64ee6bb3d8fa4ef2864e810cea3b4630a0e2122950f0d11723a000628970ec04c850ed0553b4ef000,
0x168a74e775c1c4e4ea756289506bc8982522950f0d11723a637130001ba25c3b1d60915a0a098d0006746309410f67a9890e94f79409c9921526c3f82a47a023118523b42c51f22f224120235e02865009e98d320068a4626,
0x10685271591aa8645c8ecf63a7868001852a83c849076c44cf8e716c07d3b9aecf63a78a89d4eaaa18a40d148c4d50f0d11723a0004b876c44cf8e74ee6badc9a3b45a8645c8e98d2753aaa8629c34068a46260003c44b876,
0x1298000e69af346614b715321e3e44c06d0a40ac0b8186a8de917231180f04320ea002ce879860a06134099dc2140aad090e0b8530c81da090636e49400fe0205884627acf8b635d07a24002888a0d3b89d08979675021214,
0x1a06ceb169ee21a0e7161b1368170a61903b4120c6dc92801fc040b108c4f59f16c6ba0f44800511141a7713a112f2cea0424280d0a4e2b23550c8b91d9ec74f0d0001e4378490766ecde917231180f04320011d439c2d05c,
0x102f26c778ecc5f2a0d7825c5c7682419031b724e991422f86b15940286000790920ecf911e83c0a47f6e1d67a0652d0a1b59506bc8be1a4633f8129142360d08d149c56000f39cd1f23743b055180f05bd13669b3e476813,
0x19fc0948a11b068468a494cc56000e68dd1262483b3be67cd75b934531b0dc109303ba63c7501709ace8778f21d8452a191d0b851a541af22f86918a3b0808de7f11b068468a494cc56000e68f11b424c3b05686f8b098409,
0x10685271591a2744f4a1e30000374498920ed5d039cfb402dba06d8889c46b0d14cc56000ee9dc36e67cb28ad10e1d82a96907d5d2fccfb40276839c0db118bec94a789d8c42e13a27a50f181b59506bc8be1a4628ec20237,
0x10685271591a2744f7180f2000368498920ec15811d741081ce7dc0c6dd0347580e9ea398778f21d98cc20a3e0a5808b483e0a17e43185a318004108613218c91d8404628de544fe36a6c8d782522845f0d05c28c5310b91b,
0x10c61680086109a63e7982131ad167b169c34170a32170685271591a27b8c0001df3925d0b28931241d815823ae821039cfb2d3031b740d07c14218df90c6168c64f347600410dc9080184c823146f8c67f05c28c5310b91b,
0x10c6168200014764d83205c28c530001e033e614b79651e23644c0566743a8c83be042760ed18c0537e4e896c07d3bb1b543c3445c8e85c28d8ac9d6303698d0760f200077cb28931241d82b02b0475d042073818db828431,
0x10478df1c62b2744f7181b4c698d71c8f2000594498920ec15811cfb81b0c43185a0021842698f042635a2cee2ccda456d43c3445c8e85c28c5331593ac60000e48931241d81602307d7e4b498cb5808500990abf0b59d0c3,
0x1162768c602908d7e4e896c07d3bb1da2e3fc8c46063ac7350f0d11723a170a314cc564e89ee301e4000498920ec15811c0c86218c2d0010c2134c7b510140843988231b5d1a29690b8518001c933e5d08e8f113024c1c82b,
0x12a643c7c8f11262343b06d056ef918b7f718dc8c682131eefc268643dd69400ca825e3a87385a02e0384d094c78398778f21d950f0d11723a170a314cc578c0da63400024c490760ac061aa0ea1cede99d07f320020109d8,
0x11262483b02b09a770c782a04276cc6e3e216436d2c5f9504bc780172627c422902468d8db509713a2684a117c34170a362b000614b29551e224c3b0550560902023b46eef9c6372a878688b91d0b85331580039a6bcc2965,
0x1c606d0d8e34000734b28931241d815da10720a88690a000674aa8f91241b83fd7401080458d5f81b17653c4e8be42c151693b80f8ed84dbf2120c798cc34170a614b0685271591a2744f4a06303686c71a63d000734b28c4,
0x129885c1a149c564689d13dc606d0d8e34c7a000b28931241d815b893dc0e51bda1a8b42720a250741e5bd3511020105e080116f141487f08c768ebb716e4120c6821c8150f0d11723a170a314c42e0d0a4e2b2344f4a0143,
0x115b50f0d11723a170a314cc564eb181b1c698f4000931241d81640d9f71387806301e0047a061c34170a662b0007383b0550581ceba351403032af80a81c3041e1698640fa06c31bf218c2d18c00208430990c858fc2e146,
0x107d418b4e46a878688b91d0b85331593a27b8c0d8e3d1808c4ff1100828bb21e453698d0001dd39a24c4908f0ecd4606073ae55d0001dd33e4745688f0720ae06cfb94f13a2f90b05477026e4431e084ed98d68b3b8b3369,
0x11241db23ca789d9230d05cc578c31ea3122010517643c8a6d31a00039a24c4907609a770c782a04276cc6b8c3dcefe5412f1e150f0d11723a170a314cc56000e69b91e22203b06d3dd711c65a1a06762849da0537e4e8888,
0x10ec0f0609fe86402b2340d8191383f0f001003f2261a29885c1a149c56468b60b208c4fb2513d1e8000ee9ce1241d82a969c8c0fa275f91e018cc600f0020847a061321924ff0c0c879171ee1a0b851b1593a27b8c000093,
0x129852c1a1492348f8f085228850cb604627c4f4c782131a120a0e4a28051b158003ba2483b10d77f2a078117c34000e68fa1101d8d7ca8af56287580e1cc3b32585a0021848be1a0b98ad1f1e10a451325143000774e7092,
0x109af10c79b4042096bc9af21b9365411422f868a362b9d593c001cd1101db2682a94e7707904d0c200431e4e31e084c69e1090148a0944c9450ca061a0b851b158001241daafc5d3fd91a7dc0d89d934151dc1e41372661a,
0x1c9e51b0d6502998af2880039a6147d876b106d51757a9be4689f4509f7034a644e1e4134c7821c513ab27946c5786b28651000734c28fb0ec1b42698f1e408653e28ca018400863c34170a362b9d593c001de0ec0a8ee1db,
0x122014ac39e1ca795206c4e1e4134c7821c519430d14629852c1a149c56468a24eac9f944001cd0ec6d6d002545e6d08a14c42e0d0a4e2b234000c307607357e2ea2e0824432914b0685248d13e81b1387904d31e087144ea,
0x1c578688b8000ec39a2700e9503ae1665745c4448be1a0b400430e550b98ac001840ed0381e55f865034a62170685271591a27d3ab27e510005944787622160420ceac9e7782d0010c39542e62b000614c187645d17420a03,
0x11256a01a01aa35740b3202280da4184ea1602b5021e0288de829082b4e85c05356864534618406908e51213917e7f4001eb3b8734bf9672c83dc6e89000313a06ca8ca843476656b039602d0010c277b2ae519d593ca605c,
0x1336618be15326e46c4d86d03af32f294d3fa0f11796b08c4f4001df346618b289b13424836d910904eca08003be734db9af2fa54c8990f1ba25000db34056d0182040a450d1f2122320d0a565900077ccd98626e46c4d89a,
0x1cb417c2698f042778ec98b5016cabc9443688bd1f10b026448001df30c5fcb20941201b6c85b22773ab2d81a2920d08d814226094db2160945391c1b447c7f51865900077ccd986300590a98f99d596e9781a2986d0001df,
0x100077cd597e12e1c029bd33ec0842118fb56134b32133b8da41a65a15ad210b8506f4d2e1923a186102d294c2925182e1b445e3ac9c885060810291439d48f8fe8003be618c197f2c83e44c09312015ca628108018d1d050,
0x13fa8102914347c4f72c8003be66cc317c2c854c4b8920db5d4b30816d20105687d00067cbe11d05805c2523142f9772f01a460808182040a450d1f1fd00077ccd9862f8590a989b12e24836dd0b4a1882801a4745347690b,
0x19b50de269305f47cb329d11100fa83169ae999020662404214182040a450ca013d2759867566047d024da0ed21604c890eb12cd8c819fd461964001df30c5fcb21531201b41098c9df5a8fa1d39aa52ca466340599042830,
0x12d84eade0143ecf4ceb8482813a8c6e59000690630930ef6942e04d03463ca38003923104d8570a70dc981b65f412b2fa38ccc8c085813224259b190300077cc31642a624036df93a66327650842e4640d04a029790db0ef,
0x118c1dc3682b470128201b61870dda93bc4608173553acd68043f808162000f39df39a68cd11832f65547c86d057411bd05017a894001df39a5ecad1551f21b41581740ad4e9d0003be68cd11832f658cac82bbe474edf372,
0x13208480d14906846c0a148cb2000ef9b7346688c316526a46c630a90e60ad1804acd485d12ba80a00683105c6f26d8870250266c49810fcd81fc040b108c44c8b669028520c813d286768241409d55e4c6e5900077cc197b,
0x13fa2fca41903ecf4c001df34660cbd96418c0aec8048bd24eca0cea27a11b3701a2920d08d814226094db2160948e1e604018030ca418d369964001df36e68cc317b2363181d02bc0d1f8f91321d96cf2e93a03b3a8b593e,
0x12826372c8003005946c8c61298a2ca92f2767582414131a000c015418c2508866d082000ef9853065ec630770563c1a6d69acb67d9d4af1d45240c01a0c44d0a685095c10041225470029a9432cde8f9179b42241051822d,
0x12228f423671cd24f4a19da0905027518d4708ec001853005f4bd8d918c24c3b8390568f738052078814ffbb908c50c9ee699d59cc200c010230c89814cb2000ef97b18c1dc1d02b4600f2c822f3637c41ce7221a122bc93b,
0x12920d13991b0006ecbe9351b21e2919f11f13f257e6c77a118b65be78d7c41a1b33605242e0254e64788d915cea640fb3d327a50ced0482813a8c6a3b45e0f219238000600be97b2ca364630930720ac8502aa8a785ad852,
0x145cdeb3ae768659d0a605c4708ec8b1130281fc040b108c5b09ecea15ada4b3190cb2000c017d18c2b84c0930ee5193a021068f4d0a1f60006ecc617d26630c149d33a56ee775beb78050eb93a9d45072c80035c62c56877,
0x131a8e0898143b450e751412d82b5b4966cb2000d71802fa31857077a626c086825cda8f8da22eceb9db3a23b2260503f808162118b613d9d42b5b49660359e8a7659000600be97b18c2b8498779fa6c11290d04b9ab369b4,
0x13666d8d83bc4021189e943cb2000ef9a330a5ec9c0dc13424815a79690435a5803a622f43c03c6a68c0251b336c6c012a3e45e6d11c23b034518a71f49de000d19863005f4bd9441b23081581701a094db1b40954051b67b,
0x121e3b8099110a48f0a201422a094d91b3cb2000e5185308608628981281b47966801e16c7700102639c2d580b027842923c220104a205c03451c001853063104d8943e93beb5821cf2000dd9ad2fa4cc788c51862f7355ef,
0x113025036c0eb4157cdac0daf418c2d001b061849f13b0b85311710c21e04c8880039c6ecc298418a2604a06d0b55e800d830c2137409b22761708610f026444001cb30a610c10c513025036d7a1cf60c07d7b3b83c89d90c,
0x12aa4cc878fb1b22644b86d09ba140a68322a6df4268228e63de9ba62183b809911cb2000c29841882604a06d4075f02957aaf639c079dc1e45102e113cb2000e69ca30a6047d8991302503a06d0b36261c9b3cb2000c20dd,
0x12824ecd79b236a0972c800332614a18dd1b63084b89410e1b42dd213a062f3f82128e528a6e8736f0e48c91322c050a093e3668babc91221843c09911cb2000c20971281dc36d5ea228e86184029d0bc0d000376684c2965,
0x12f637448039043a18a368a22404ebc9110006104a06d3b012292c1eb9a5382f01a31e51c10e8925e7c47c1b58130e41291e22ba20a21412766cebc9120264472c80030825c4a06d3bb84ee694e0bc06a92d263b0120c5944,
0x16e8128212164265281a11b0286d4898252226cc2e149298640fb3d3cb2000c29843025446e8c61301567ed659d2170a49483207d9e9e59000774ce9812a24fc8d8dd18c2644c08f0de15674348696d589c9360006e4c2981,
0x14701290b0342360508994936a094d99b429996400186308604630980a19689b1b445e8f8001dd39a618bf9641ee24000d4ac5117cd893b2223b3459d6090634a0800308378630c312806258cafd1ba311d0c30807f51c21b,
0x11e003c7400e0b4004320502683a4da91823605089825cb2000f49dd3966b4c49812fe5c4a891b1ba36c628991181bc2a8010312c657e8dd2086c211f67a66402e03c45c8bd019df0a48f51f0ec21a04c8891229484d1d040,
0x102844d1c04a42c6d4129b4cb2000f49dd396618a89361b623c4580120148ec61f11f1a4c001dd33a618b89512864d8898f711e004785afadd3f41c9ef05c000ee99d30c5448990f1ee23c00842ad886c174e93de0e6e6ce5,
0x1696d589c936d2ba48c7821d228e8618404701290b2132940d08d93b282052751b522643476203286094098523664451e85c28c524a61123688bd1f659000618c21811303c2e6daf0c32bf4a0183be4ee751430a48f88c11e,
0x11daf4c099f63b8428215a8427a5ed5e982804f49d4ea47a780a2052b4ed586185c28c524a611245e8f87580030c5f84c090023504588ad08cda4b616626c4e40019f2f62b8480132377c81a65900061cb79352662b6d3b48,
0x112e248368560060b8f99163df1380a0391cc4561600ea383c0738eb1dc04f2c8003065544806f0da160171f322c7be270140723988a9b185803a8e0f01da39c7a66809a770850eb31f964001831f03104d890ba19a2d2821,
0x135e6c91c04a36a094d9a160007b0cf1853084d86e8870b36f8fb0487a6634001ab26c31856c1508a47843d240294f8979f11f044c00c098720942f1b70349d13f1b345c528f08522868f4770132223c87365900077cc2136,
0x111e21c3684f0760e400e464033eeaf0003ba67cc297b2ca3ec6c8ad11e1b41ce464033eeaf40d94f1387305900067cce9852f65947d8d915a21c368501861034614c030069bf05e0c2272e68591d2dab0052446a4cca523d,
0x122a5027568bcb2000ce9842f63785688f10e1b42783a003a5f4e1d328d9fc10e680b65391d8e7003531ec4a76da18d1d6a01780291711221804c8893a27a6dc8c98d0916f40a11504a6cca04ead179640019d3085ec6c8ad,
0x100274f3fdbb28e528a6919029964001bb35a5bc628ad1341dc6083cd430cb5122e36e094d980033a610bd8d915a23c4386d09e0074be9c3a651b3f821cd016c73801a985391dca76da18c2040d1864e8db91931a122de814,
0x12744f4a04ead179640019d308364568870db4400d1190284572c80035667c7d8de15a2644b82128d9a00d05e00239c2d0f201d13875ea385fa90c68482816f49d4ead166dc8c81422a094d9e59000674c20d915a21c3684f,
0x13644548d81422650d0084627a5b32c80030836857092a4a7c47c1d239d0e67702823c4569d814227a9edc1b32753ab4592f3df9640019d3085505686dd4a1734fea685fa90c6848b7a4640a11536e094d9a2e22443009911,
0x115ada4b365900060c7c8dd1b62b84d89812406258cafb481711d0404701290b0342360508994936a5332c8003d67346d09b13023e4cdd0000734d599d1f227043855034524a70340808591b8c26e9771de5e047c1491723d,
0x13ea76c17848a1463dd318c0b85309d13d281964001831f23746209b130248448711de03e760ed3a604efc90a3180ab128f43bdaadbd0c30808e02521606970c8dbdd0286d4d791304a524a603e2745a43f8081621189e96c,
0x115c2403fb79010cf858b5d2d211ade116cf19a40a05c2986c0db18d3207d9e99d7cb2000d719f3063e46e0c613024c4487742810a6a9d3bf20f8b4e4640211a8f1329f70340b8631de004078f40c23b426813d347708502a,
0x108b054f88f871a234569ca06cda5b421b3a65b0b3163085a7509ba80684788deae3eced8243d332063410ead0b8518a494c27a500a19b036c000c18f91ba3704d89812422438b57d305b056b692cc000dc9af33e60cbd8f9,
0x1c823b473933260dd9bbeb1360170a41900426302414028dabeba07f0102c50084627a530001b935e68cc18f91b82604902bd604c087915072050f7116361964001832203e46e09b13024873b7c6a83a40c6af138daa57a35,
0x12985009f5740fe02058a0108c4f4001af34660c7c8981240ae818136753e42d00122c19088014ce21048a9b4d59acb5785c2995d03f8081628042313d2906401098c090500a36590006e4d79a33063e44c09205740c09b3a,
0x11daf740792e1df3b08aa14a16108468f43ea0142682f11274cee10aa1463dd3029054084ec1db31bad0e888807d418b4d740fe021008b108c5189d13dcb2000d19831f22604902b2379e81a04042c8df59821318120a3149,
0x11d7adcd90413626d35b0630b40047a06109a7708518f054084ed98d0b8518a613d2805b35a80036060c7c8981240acff646d41034001dd33e614bd8fb1b22b44786d0570368e51e000774d59a43065ec6e86d0b214402813,
0x177cda4b616600077cd79852ca3e45708d0da4cf5381725c0e75d116362094d9913000610568870e81b4f982ed507bc001842a843c5686d06846f4ee69042631db048d705b35a946292500a18003063e44c092057a6c76da5,
0x11ee31443855c82768f984805c5008b4ea029a3c8ae8e3dfa581c91021a3b35e98d042170a3659000610aa8c31316dadc5bdd78190008ea0b4cea819da0905009d4ea86e04f459113668b8c6990cb2000c215518c1b4008ad,
0x13de7582e149299964001cb35e6b0c29843025c4aa0c513021c3c0404745302801a44817832598b9a6d6ce59504b1948a8148f617c2698f28e084eb18bb644ee75203286148f09de3b60a91e9113667bf2c800308604aa0f9,
0x113225c438740aa006afc0d94f138f982e8f64580a6c029817088a2e3de4fa7514028e084c5e5900072cd79ac30a610c09712a83144c0870aa06258e8c6fc8e861861138102e6b6a42c6d6caa352660d012c652364551e9b3,
0x127d3a8a014704262f2c8003966b0c21812a83144b8870aa6d6e68258ca4551e9b30bc53b2c8003966b0c211118a27043878abe30e2727436e7cc1a02505d1ec8c91322c444d9a2e3de52c318010bc06b2c800342610c0954,
0x10ab57e06ca789c7cc1747b22c445171ef27c44345e59000610bd954132250438740aa00760e96d897e4eb04800072cd79ad308604aa0c510e156afc2d47430e17c4e4e86dcda5c8068097611192260536194b0346cd171ef,
0x110e1cc0c4b195e186e6a3d366000ee9cb36e678c217f11e21c0081895ee074606147430ee68404702702536a42c6d51a9330680963291b22a05363696221a2e7514047a6cc2e1492987bf2c8003966b0c215418a2644c087,
0x131851de9ba6d7d17c889efcb2000d8184302554aa0980ab6e3549d00513aafc9ce2774969dec8d188e8618404701290b1f11f06d41a43d04a4788d9150288f4d985c292530c618fd7c76cec696cb2000d818430255488898,
0x1000610aa95413015446805a16224e9df91100fa83169d760509d1159d4097459b22206cf2c80035a610c10c513021c46805a16224e9df91100fa83169c8c806afcfb81b29e2713a3e64627520005db1a3d916d928b82e14c,
0x101c1687314c0c60043084d1e5b34c7ebe0b8000c21552a626046805a16224e9df91100fa83169d4e4e8999159d405e04e8b35e4b886839d9917c8898c7a6e9b5f0003085544c055d941236394731fb2e2f9117a6e98c66be,
0x11d9b35e9ba6319af8888003085544c08d00b42c449d322b7e41288807daa6831693664e8001ad3083145709812423402d0b11274efc88807d418b4ea022a6be0483945c631e9ba686e6cc860132224e89ecead163b2068eb,
0x1a76050f88f822762c12a3d3664bcf7e59000674c21812a83ec778ddb9a5382f01a9ce6d7000250b21488ad242867b80a0ee9d5aeb546bb027a2d1e9113664bf2c800308550628ad12e1b6926a825fb3f670ee9d404f458e6,
0x12205049de59000674c215415a25c4a06e3a19ff5214729bb4c8c81422a6df2c80035a6acce8fb1bc314568970de1b91d464080800a742fd4c0687611036e4640a115cb2000d599d1f63785689912e1bc3708782a0a08f045,
0x10e608659e59000774e69ac1ba314460710a20065a6590006b0ce9541ba316596590006b0ce8dd18a22443c64cb2000ee99d30246c6f0990de1548f5250287c47c113b160976a1d83b7b17621ddd7f8a11e9113664bc7610a,
0x110a1b415c39cb2000c210f1ba36c36a6fcb2000c394426f3572c80034666cc39371240ac0a6590001dc39c1ecb2000d619d3323143c4d3cb2000d199b30e50c4902b6059640018b30e4fc9baf9cb2000c59872e254c9b8f1,
0x10006e4d198530658ca99381342481cdb6cb2000d71841de1cc01db5cb2000cd9872d250c7981db67964001a333661c490730576432c80036e6b0c01712a6376c5e590007a4ce98121e3ec6e8879d9964001a330e60c9b892,
0x13de3b085110000678c215412e1baf3cea3ac5001a533bbc51ca501add5720ee82a25e46cda82522bb788b02e3e67bcd980033c610aa0fb1ee25ee694e0bc8f4d98003966dccf18413821ef965900061cb793515a1def7e59,
0x1d5004f7711125e000c215415a25f769dada40aadc5a12804ea756d5dd844085111000610aa0ad12e1b8c6848da8000d69ab33a3ec6f0ad12e1bc371ddd7fb0ca45973ac1209d9419d450c291e13b7baf6f11605c7cd1e92f,
0x11ba2b84b8940e41b6fcd12a1206912ddf074d203c9196a22076f3b922a6df4c2053a2220128c21782002904607d41b54ddc2864f49d4ead168b8d9a3d2d25b056b692cc4488610f000610570970e41b42cd24d7a3b887ed1,
0x115c268498850dbba040ba8772308ffddc0782b5b496645a1042313d2d8000dc985306594a98ae13424b3f94729ba1d0abe44640f0ff0303a08010283e08c14abc93b27c504a21692d843087a2d3648f0209123dcf7778000,
0x1bf342289119dbc454e88002e43ec6f09c12e0741098c9df7e4fa1d3dc452ca401ade60f89d4eade24b9ee9692d82b5b4966225bc0000dd15c25c3906d425b881a5f0de4528b60ad6d2598d81b604a6c820cea000614c18dd,
0x11261c83684046c3102500a462302ee000376614be8ae1240dda8b480089d45e0800005f4aa8c20da0e015817a829d440021a059ed1d8c408140456b692cc2c42313d9d45b0001e73766bcc297d2aa3e4618ae1261dc3698c,
0x140a0f823052af24ec9f141289be48c916dbc454dbef44786c820ef021e430891692d8000570970e41b73d821081bdc616f828e5340d6f50fe0205888808c0fa8313d2753a8b496c15ada4b311221843cdb915de800057097,
0x12aa3746e0ae13424c4286d0fe0237b8b1042118c6ef827bbda756fb78e454db9b429a51cb496c15ada4b30002aa3e46f0ae1341b4e867f07d5e49d94129a51cdb919dbc454001731bc2684a06dcfe51ca6e873fc0c0e8200,
0x115a2684a06d3e95ad0a4ef3a0ea01083ea5f5e49d941dfa6d812efc2d242c8894725c6bc1c90e0005545709a0e01b77b8210141ff3d8c4236300040407500f058a3646011af222f27bbce7514d28e5b056b692cc6d800183,
0x1294000c18dd1842b44d06d03a5ade8046a52ea11c1b6cee094a693d237ba5f2215d2e5289d4eadfe000c39831ba3645689a0da742b5ee942846dd452f36c6c0129b2082a00ed9f40913bcc5821af3a2ca094429451c000dd,
0x1b6fc03739194240d08de783ec121e998d290087815b82804ea756ff294174a38001ba2b44d06dddf02780946000374610ad1341b5025d70a442d1f01329c17820bddb6e6c8d7f000ba4f4a1946d2e46f749f49de4ea756ff,
0x127a5b056b692cc0d9381f49de470a5a301888ec202360946d812913363bf809efa28dc150b834233b78a514d0003084d0920ee1b4e867fd49c133c679233b788a9b7e06534a380015a268369409d4122bc98d0006b46306d,
0x128e5b056b692cc62cfa4ef1da42c8f3e442a0d08df07294444d8efe027be8a37050003084d0920da786d95209d5c190e8362389c36f14a28e638c59f49de42c09efa28dc14000c21341dc36d411009e4050c01637942367e,
0x1292f341a11b22a528b49ca6d058f82bd3043c24a380030e2683c06d0828b51f03cb654c2757087c88541a11be0e6c77f111216438099f4df53bcc5946295c14000c21341b41e5e2d548c4db6061df4a8f9132dc53b76e13a,
0x10da8c6f284aa028d82067c23685c1a212e1650ced4eae095e4c6948043c2456b692d859b829472945340009a0da8c6f284adf085d1b0c2db61008e67cdbdc28a6f05291c10fb3d39d55e410f0928e000c389a0da04f7d10e,
0x10b41000094c0b9a2c0017f2e23c44c0940da016be9de3b604d401b4225a0010d792765127570ee1a06b861d39de7d08b0003102b84d8740db7e4ed03ed724e8b48ad6d2598001831e22b84c092363b43709b300061087898,
0x1042538a585e291c3c89916e1874d094ef3e85a4b61ca6d058c0018815c1d0368504724d9c64f90be18e9904d5026d0ef3c4708120c7df93185127510e216000dc9af26e43c788eb18825c488700dad3009d7f3b6432c08c3,
0x11870bd39a320787f8182053648b6d90413b2a001570c2884fb4590b0004cc8d8fb12e2503c0700db98875936abc8e861a7485e8c81e1fe060816d93853b2a00151dbe2242c09efae208002313e2893a89d03ebf2858c6034,
0x13bda2c2e00039c2604a06d69f2bd1cedd60817cf8d3209bc44241de3b7c4c870ed027be8e99ca6d058c8aa1606846d090fc06c47b6f7124365049da0008c4f8b618f0435e6754ef3e8000c40ae12e24436e621d64daaf23a,
0x1e1c068a40213197e41f13ae2c4576f7122d3c30e9cef3e8000c40ae0da39ddfd8105476cee38c09bc54f782eb125302e71431e086bce8b9d474e779f4394da0b19152308581a11bdbdc49090003102b84886d0b4006c0861,
0x11201bc368519f7adc001dd33e614bd8fb1b22b44786d07217800f1a0b4000620590a4007340f20b603c008e70b40006209b0b21480091bcf00d0fb69de08f4d097170006acc40c60da43c09ed0222000c20980da097549b3,
0x112e23c36cfb81a18c75801b4a184269dc055ae4858ede3dc60a605c27a63ced848318500000c415a2604906d9f7ade06b6de3bc6cd90411dc430890130b85338c00033e310568980de1b47300f01da6c7590f1dc04c00183,
0x11201b6ba9fe1800f1190404e88b53f0410b444b8e81329c06b8613600067cc193615a25c4806f0db02777800308374568970dbbbefa04136a6c902d5e500148ff20140991a7d8c3474100a701ae18000f399f2f63ec6e8ad,
0x11875d40ea012d611a94be446dc8391f21068538a581ad4dc7ced8483180878c9432804f7862129de7d38b800310248368c0a335d500846a528c8ee0404e80ab3110be443ac9b14e035c875313de18500001361f62b44b892,
0x145bc951942fe1884b8b80033e620be0970da3c67200fb9e2647e0f20bebf98204d5fa1208590e1da778ed8135008f8890413a6510a093bd1663c10d799d5c92779f42960691b23936f0bd0970c000620c097c12e1b5e78c0,
0x1277a2e7572429c0d0a581ae188480019f31025c36edddbc7c48b4af9f2d3c2f85a09aa04240133bc76c864df9f674ca093bd1663c10d799d5c92779f442c0d0a5a121868e82014e035c30001882f625c4786daea7f86003c,
0x19de7d0001881f61b53fa32e4b0bc61729161ca3862129d5c900018812e1b5a205217f5dc0506210a208284ae26c8e861f27080848a268b9d5c90a701ae182c3940003105ec4b86d3b369b317221d64db938c3081c98e9f17,
0x145e44820a3c299c60a213e0007a04c0940db5f901d7d368d29e3da621614809d7f3c276c8672b3b81378a94ce547d41798f74c086bce8b276512757249de7d0e98003101b5df8e7055607459dc09bc579518f0435e675724,
0x143a0157e1d13941084408907cda0fad06e1c5a4b182fe3f429d30216b7c10859dae585189d4eae5c6c820f180006147d0980daefc7382ab027842972d3b8134c7821e2b5e4a2146e300004c0940db63b3393621d5fc09a80,
0x11e9818079f22643bf6fee222242c768ad026da77d16c2cdcb0a581ae63c309d1400002b84906d47c14b979e0d722b5b4966e6050e7572ee300004c06d043a778fe97e58518a493a2813ab9700015a26036cdaa167c846ee6,
0x13064d84906da528c820274e6818026a040be14ae81e13bdccca701ae63c309e940287cc8001a43064d87c8920da9fad600033e5f88e8ad12e00df252946dc8391ea629c06b98f0c27a500a1f32000690c19361f624836eaa,
0x11815d51b040e681802685fba081085852026784ef10c29c06b98f0c27a500a1f32e6e0007e0920dbba53a11536fcb39893ae64000be8de1241b4f0ea60a5c851ef0ce624f4a0143e64000c20920da04c8590ce6bccc001a4,
0x127a52ca701ae63c30000920db98b8e8eb0b5c839a5acaea50f9bea6e724f798f0ce6450061f3a0004744906d180f3eba81d4025ac235297c88d82014e035cdf5373927bcc786732280000be8920da074b5bcf08d4a5f2738,
0x1277a2d0104627d3ab9e0c300067cbf17b2ca3745686d0c55dc2821526cf90296a00788f0d922d082a0398944d173ab9e0c3474000cf97e2f65947d8dd15a1b6bb136e400d293f3608c8079da37187ceb53739e6fcc8a1940,
0x10a0f9293a3946dcfb961482965380d731e185109de8b08c4fa7573c1868e80019f2fc5946e8ad0db5b27cdcf0be134c7a30698085e3b444794ca111d631642c870ed0a4120099e13bc76c8673de58520a581ae63c30a2141,
0x13fa3001857500067cbe16723e47456d77aedc80f08520c480c28030b595d4ff73f4748dc61f31289a2d0104627d3ab9e00033e5f86e8ad0db5b27cdcf0be1357e90b21c3b4ef0135008f88904131e8b410936079088eb18b,
0x1e1851345ceae78000cf8ad0db3e6b6690b9e17c3184d50263e11532a56120ef90b21c3b4ef1db0a404d4023e2241051683c3fdd05f2236081d03961482965380d731e18510a093bd168082313e9d5cf00019f1ba2b43683c,
0x129c06b98f0c2884fb45ceae79d100011b1f61b4ff030d0e814f08522324591e1b2dbc1048a9b136e6d3867312884fb45ceae780008d8de0dbc7288a3a1869d0f0c2f0681488c9164786cb6f04122a6c4db9b4e8452c0d731,
0x1b9fa411814e1da7661172ca6452c9df4421c8f1e390b026430291e128818d4085f09a63c1098b09076ca0ceae785200d731e1877ba28002c846c368620a15dc9b55e47430c2021546cf901e1fe0608142923c3648b420a80,
0x1e900007c0ece900002b16ce8611ba393e9d5cf00006dad92be7c81895c215a2746db217c3184d50263c10d3284462c8705209004cf09de3b6433a2f44160803961482965380d731e18510a093bd173ab9e0003401b6b64f9,
0x122c3e371dc81e07740782a1e8778c874d2824ee751430a5d33a4f4a0007acf48dd12e00acbc993de4be9c81a290084ed9d63160aad91dd31e134a093b0bfd27a474a0007ace68dd12e25001110e90000c110de90000a910a,
0x122dd3f71f501e003c7a1de3205049df4ce92000f49ce1ba25047b6312e4080301813824874b6aa488d47800fe92000cf08f0b247a92ede3e24587c6e33bc3c0078f4e99d24001e939c674b88f51ba7629284823db776f1f1,
0x1128148f8cfd08a4bc99753ea9d47a58003d27746e89411e0040c4b195e000ee9cd33c23c0091edbd494f89161f1b8cec1db091d4b14141277d30001e933a3744a0870724c36c6d7e96000d619d1ba31443848dbbb78ec1f1,
0x133c5946e897128006cbf533de4bfab0213ac62c2453303529940b6d0c68ebaaf512824efa50003d25946e89712823c0084046d9cc25113a6fb790b9f0aaebf41c93b29462ceb048283d2c001cd35e5f4b29531ba3184d097,
0x16ada311b8c3472d2112139e98000f59e83b85f86e89036bb933984029a1200d18d2905049d8002f6594a98dd18c25c4a04046d9cf2e11322db7aab9efb2e084eb18b0914cca501a94ca0431a3a2824ecf9f4a00077cef1cd,
0x12767c01cf4ae96000ef9de39a594a990f1ba25c4a0010c2007ac0630a1d6e7514326c000f59e833c5946e897120007acd95042758c5848a6651c0d14e081d691c9412773a8a1f4a0007acf41dc33c5946e897120006d3a2f,
0x12a63744b89431612010d3328e068a7759081d691c850ebb694f892f1e01162775c5f4259b1c4d2063ac9b757e9c7f81820208c4f8a0cea40650c2974ae92000f59e933e3744bf590428d8c5d910914cc0d4a650218d1d141,
0x10007a4cf8dd12e250f8845ebbd602f84d5f54d84b0636c61408193645c774151e1237b78898253661051f130073d27a5f4ce94000f61db2a63744b894121a311b8c30805380d4e7eb3d5d1c86245c107a60003d2770e5985,
0x10c6a041098e0be137b111edbc4c01cf4b0007a4e59531ea3bc6e8c512e23c399f2a761141413139c05fa78f0ea003c7a7490007a4e70f51de374478890e617c26f57ea3d83afeef2d81189f22e0828f8ee82a3c3d7ba574c,
0x126dd8cec18ddde122dc6a92804ea75761226094ee9da3660a8209e147dd7ba574c0007a4cf8dd12e0387385901e0047a061ec9d24001cb18a25c298030426394084d000734e58c512e00c1453b39c7ca928453e23e27ef54,
0x16d058fa50003d44dc9a91a1ba2bb2d883d30be84b36389a40e751440828f7a4f4c0007a8ef99f2f64dc5709b134242db8344e646f3c14d294068001bb35c62cc18dd15a26c4b892d188dc618404725382801a0c6177b28eb,
0x1ba06382fa043bc8bc20a3d318120ed82a3c050275144ecdd2ba600039467c6e8970946d91b02508044f3e6de23685fb48483b60a8f01409d4511e9f4a0007a8be9351ba31857606b427bde6a120680a8f013a9d4510b49ca,
0x100067c6e8ad12f5d332085e82000cf97c2ce47456f6742852d0b80035c60c9c0dd15a25c493a8aea8c460573068104a574c000724cf98326e4747c8ad134217a0d740816d11c11becf9e3b50640027d82e94a29af4c0d021,
0x1933818f9132e92000e699c30e5f0b78ae137b9b702fa3e824e77bae043740a59483bc630eb8483b60aba4f4a0006acb48f91382240ef6e0805380d76cedbcd10222f0828f4241db2813a8a206009bdacef02a3c1d9ba574c,
0x10908bcef1db2804e82082a9d48f4f0144ecdd2ba674900067c6e89706d9f48e1134e1b78fa4ef080000d19862fa5ec9a8c20ee0ac0b80d36c0942511342fb976ff7146c4e8b60ad6d2598001cd30e5f06e8ae13624acf4a7,
0x128c5309d140287d2fa674a000734dc98c1ba260494a7933037035a03e44c8daf68dbe9cc8df734768e0207723e93bc10f6a2945340d7700e8d905607f010bf0588ad394220233696d1418b61662c7dbc7880f1e6137b598c,
0x16e81051f0523c00a8ed848b7d6e0a5216274500a1f4be99d28001cd3165ec9b1331ba2b44d8920034ec141f239c116b61f19fbb4baa68c47430c2023809444edc23004bb3dba1b30828f8291e005476c2418c042f4cfb05c,
0x104ba7b67ed03661051f1d80a4120781e031803c150211e8778c8146274500a1f49e99d28001ce26c3744c09204a6cf54f0eeec74c217750b8524a621342c000e69361ba26c4c0929fb59769754d188e861840470129181fd,
0x142c51275779e98000c21361ba262929f11f047a7ecfeda4097aa1b3d18104e79d83c28f81f0480a430c31df93b4780200013a7740a705e085ddfbaf782865009d05c29253109a16e97d30001361ba2604976222713adc130,
0x13668c0251b604a44f6f11b42e0d3bd949ee8000f419f1ba011ab082eaa0291d0c30808e0250844602fc183444061491f041ef48082313e2893abbca160b8533ba74c00067c9b0ddeaba311d0c30808e0252306e9a582e14c,
0x1dea2200d03ea0d686f013a9d44f82316c2d3bb377ed0072104d89b4efbd33a474b00067f3c166090da4ed8ad2800ab5ccea3c05102977c47d7c4d99b004a44f6f2142360d3bd949ee9d23a500033e3742313e4053a9a2143,
0x1e91d2c000decfe51ca69b7233b788ae28dd84bce803e2d3bbc1ced00826d0d8f84f0dd33a5f82e900006f09a277e080017227de08001a2283e08001ae289e08001ea9d5dfc00093161df80002c401df80011c27bdf800092,
0x1f07e23a48002fa4cc4b9360a1d5431801f05e0fc40003b60140083c4617ad1784abe26d8d802522606b6f14b2360d13a782e91e20001bb2fa4cc4b84047453b6b42f035e1c8ceecda04476f039082454d89b7369e03a6749,
0x1f06000bf09709a17fa8f5795c208050bf3badd11702a0827851f0c346e8e8a701a29be0bc1f88f03d2ba60003d85f84b80f1e03d3a984dbec774d982a0827851f74e0bfe282f01a4728d8a50400688e10bf89e99d2ba4782,
0x10bc18431f8a0a08e42078e26c84b6f119f17e37a7786f05e13a5788f06000f58971204bf72753091d7299a31034128a723842be2fc6f4e0a5e23c3783f05e13a50003d66004b890eb5d57c5052e9de302f01a474537c4782,
0x13ec759e9dde9cf4cca3a12237b788cf8bf1a774151e1f22259b1903f21e1bc174a0002684b801f21e3fa7788f06000f589703529af5a8108218d17755ea3d5fc4783e99e080009711e006abde782275a4b048a665280d281,
0x1690d2f4613926dd551d237187e53cbf4cf11e0bcaf830005f8a67940005f0a4f940004d02e794000008070e71d603fa88f409a1642ff933ba0a8f0f91e93e0bc1f88e940004ba39081e28a705e035e4bc680012e0076d5e7,
0x1f11e57c10002a63660da300a41291f22f3666daf8825227b788d834f39e07cbf83f35d23c479600054c48052b1c8f917a3008212bbd216f07e17cbf4cf35e53c400026c2411df990007811c7990006f020797f30000bfe99,
0x1361e87d0000f3de7c0015304be23cf8001b60d10b11b095b78da913f2de68000da404d4da22300a41291f1b336d7c412a25eabe77cbf81f37e0fcd748
]

private theorem sym_edge_mem : (8, 84) ∈ E0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem proof_ok :
    (origClauses E0).length == 612 &&
    runWords 11 2047 64 stop proofWords (initDb (origClauses E0)) 612 false 0 0 = true := by
  decide +kernel

private theorem refute (f : ℕ → Fin 3)
    (hE : ∀ e ∈ E0, f e.1 ≠ f e.2)
    (ha : (f 8).val = 0) (hb : (f 84).val = 1) : False := by
  have hP := Bool.and_eq_true_iff.mp proof_ok
  have hLen : (origClauses E0).length = 612 := Nat.eq_of_beq_eq_true hP.1
  have hdb : ∀ i < 612, ClauseSat (asgn f) (dbGet (initDb (origClauses E0)) i) := by
    intro i hi
    have hicap : i < 1984 := by omega
    rw [initDb_get (origClauses E0) hicap]
    have hi' : i < (origClauses E0).length := hLen.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact orig_sat f E0 hE ha hb _ (List.getElem_mem hi')
  exact runWords_good (asgn f) 11 2047 64 (stop_good (asgn f)) proofWords
    (initDb (origClauses E0)) 612 false 0 0
    (initDb_ok (origClauses E0)) hdb (by simp) hP.2

end PEqualNP.Outside.L_lib_27983

theorem PEqualNP.Outside.L_lib_27983 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 13), (0, 25), (0, 76), (0, 79), (1, 21), (1, 27), (1, 31), (1, 72), (2, 3), (2, 17), (2, 57), (2, 77), (3, 7), (3, 9), (3, 47), (4, 39), (4, 40), (4, 53), (4, 60), (5, 13), (5, 16), (5, 22), (5, 62), (6, 26), (6, 49), (6, 50), (6, 78), (7, 17), (7, 55), (7, 69), (8, 16), (8, 62), (8, 84), (9, 57), (9, 59), (9, 63), (10, 11), (10, 12), (10, 20), (10, 30), (10, 34), (10, 67), (10, 75), (11, 52), (11, 87), (12, 52), (12, 54), (13, 14), (13, 23), (14, 18), (14, 22), (14, 76), (15, 44), (15, 45), (15, 53), (15, 60), (16, 23), (16, 83), (17, 84), (18, 41), (18, 56), (18, 64), (19, 36), (19, 45), (19, 51), (19, 53), (20, 48), (20, 54), (21, 34), (21, 42), (21, 46), (22, 56), (22, 68), (23, 79), (23, 80), (24, 61), (24, 69), (24, 71), (24, 81), (25, 32), (25, 51), (25, 63), (26, 52), (26, 54), (26, 86), (27, 50), (27, 58), (27, 66), (28, 43), (28, 55), (28, 61), (28, 69), (29, 33), (29, 74), (29, 82), (29, 87), (30, 49), (30, 50), (31, 32), (31, 42), (31, 70), (32, 58), (32, 71), (32, 76), (32, 85), (33, 48), (33, 49), (33, 78), (34, 70), (34, 82), (34, 85), (35, 44), (35, 62), (35, 84), (36, 56), (36, 64), (36, 73), (37, 44), (37, 60), (37, 84), (38, 39), (38, 60), (38, 84), (39, 43), (39, 61), (40, 61), (40, 65), (40, 71), (41, 71), (41, 76), (41, 81), (42, 58), (42, 66), (43, 84), (44, 68), (45, 56), (45, 68), (46, 65), (46, 66), (46, 70), (47, 59), (47, 69), (47, 81), (48, 67), (48, 74), (49, 67), (50, 86), (51, 65), (51, 73), (52, 78), (53, 65), (54, 74), (55, 84), (57, 79), (57, 80), (58, 72), (59, 64), (59, 73), (62, 68), (63, 73), (63, 79), (64, 81), (66, 85), (70, 72), (72, 85), (74, 86), (75, 82), (75, 87), (77, 80), (77, 84), (78, 87), (80, 83), (82, 86), (83, 84)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let f1 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_27983.swap (col 8) c0 (col v)
  have hf1 : ∀ e ∈ PEqualNP.Outside.L_lib_27983.E0, f1 e.1 ≠ f1 e.2 := fun e he => PEqualNP.Outside.L_lib_27983.swap_ne (h e he)
  have hf1a : f1 8 = c0 := by simp [f1, PEqualNP.Outside.L_lib_27983.swap]
  have hf1ab : f1 84 ≠ c0 := by
    intro heq
    exact hf1 (8, 84) PEqualNP.Outside.L_lib_27983.sym_edge_mem (hf1a.trans heq.symm)
  let f2 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_27983.swap (f1 84) c1 (f1 v)
  have hf2 : ∀ e ∈ PEqualNP.Outside.L_lib_27983.E0, f2 e.1 ≠ f2 e.2 := fun e he => PEqualNP.Outside.L_lib_27983.swap_ne (hf1 e he)
  have hf2a : (f2 8).val = 0 := by
    have h01 : c0 ≠ c1 := by decide
    have hne : c0 ≠ f1 84 := Ne.symm hf1ab
    have hval : f2 8 = c0 := by simp [f2, PEqualNP.Outside.L_lib_27983.swap, hf1a, hne, h01]
    rw [hval]
  have hf2b : (f2 84).val = 1 := by
    have hval : f2 84 = c1 := by simp [f2, PEqualNP.Outside.L_lib_27983.swap]
    rw [hval]
  exact PEqualNP.Outside.L_lib_27983.refute f2 hf2 hf2a hf2b
