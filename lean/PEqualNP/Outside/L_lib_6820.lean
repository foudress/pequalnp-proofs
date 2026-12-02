import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6820

private def point (x : Fin 64) (i : Fin 6) : Bool := x.val.testBit i.val
private def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private theorem code_point : ∀ a : Fin 64, code (point a) = a.val := by decide +kernel

private def column (i : Fin 6) : Nat :=
  ![12297829382473034410, 14757395258967641292, 17361641481138401520,
    18374966859414961920, 18446462603027742720, 18446744069414584320] i

private def literal (i : Fin 6) (d : Fin 3) : Nat :=
  if d = 2 then 18446744073709551615
  else if d = 1 then column i else 18446744073709551615 ^^^ column i

private def cubeMask (c : Fin 6 → Fin 3) : Nat :=
  literal 0 (c 0) &&& literal 1 (c 1) &&& literal 2 (c 2) &&&
  literal 3 (c 3) &&& literal 4 (c 4) &&& literal 5 (c 5)

private theorem literal_bit : ∀ (i : Fin 6) (d : Fin 3) (x : Fin 64),
    (literal i d).testBit x.val = true ↔ d = 2 ∨ d = (if point x i then 1 else 0) := by
  decide +kernel

private theorem cube_bit (c : Fin 6 → Fin 3) (x : Fin 64) :
    (cubeMask c).testBit x.val = true ↔ ∀ i, c i = 2 ∨ c i = (if point x i then 1 else 0) := by
  simp only [cubeMask, Nat.testBit_and, Bool.and_eq_true, literal_bit]
  constructor
  · intro h i
    fin_cases i <;> tauto
  · intro h
    exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

private theorem literal_outside (i : Fin 6) (d : Fin 3) (n : Nat) (hn : 64 ≤ n) :
    (literal i d).testBit n = false := by
  have bound : ∀ (i : Fin 6) (d : Fin 3), literal i d < 2 ^ 64 := by decide
  exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (bound i d) (Nat.pow_le_pow_right (by decide) hn))

private def Fits (small big : Nat) : Prop := small &&& big = small

private theorem fits_of_bits {small big : Nat}
    (h : ∀ n, small.testBit n = true → big.testBit n = true) : Fits small big := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and]
  cases hs : small.testBit n
  · rfl
  · simp only [h n hs, Bool.and_self]

private theorem fits_bit {small big : Nat} (h : Fits small big) {n : Nat}
    (hs : small.testBit n = true) : big.testBit n = true := by
  have eq := congrArg (fun m : Nat => m.testBit n) h
  simpa only [Nat.testBit_and, hs, Bool.true_and] using eq

private def catalogueCheck (table : Nat) (catalogue : List Nat) (cube : Nat) : Bool :=
  if cube &&& table = cube then catalogue.any (fun m => cube &&& m == cube) else true

private theorem catalogue_sound {table : Nat} {catalogue : List Nat} {c : Fin 6 → Fin 3}
    (check : catalogueCheck table catalogue (cubeMask c) = true) (h : Fits (cubeMask c) table) :
    ∃ m ∈ catalogue, Fits (cubeMask c) m := by
  have fits : cubeMask c &&& table = cubeMask c := h
  simpa only [catalogueCheck, if_pos fits, List.any_eq_true, beq_iff_eq, Fits] using check

private def Covers (rows : Nat) (cover : Finset Nat) : Prop :=
  ∀ x : Fin 64, rows.testBit x.val = true → ∃ m ∈ cover, m.testBit x.val = true

private def Impossible (catalogue : List Nat) (rows budget : Nat) : Prop :=
  ∀ cover : Finset Nat, (∀ m ∈ cover, m ∈ catalogue) → cover.card ≤ budget → Covers rows cover → False

private def removeRows (rows cube : Nat) : Nat := rows ^^^ (rows &&& cube)

private theorem branch {catalogue choices : List Nat} {rows budget : Nat} {pivot : Fin 64}
    (hp : rows.testBit pivot.val = true)
    (hc : catalogue.filter (fun m => m.testBit pivot.val) = choices)
    (children : ∀ m ∈ choices, Impossible catalogue (removeRows rows m) budget) :
    Impossible catalogue rows (budget + 1) := by
  intro cover valid card covers
  obtain ⟨m, hm, hit⟩ := covers pivot hp
  have option : m ∈ choices := by
    rw [← hc, List.mem_filter]
    exact ⟨valid m hm, hit⟩
  apply children m option (cover.erase m)
  · intro a ha
    exact valid a (Finset.mem_of_mem_erase ha)
  · rw [Finset.card_erase_of_mem hm]
    omega
  · intro x hx
    have row : rows.testBit x.val = true ∧ m.testBit x.val = false := by
      simp only [removeRows, Nat.testBit_xor, Nat.testBit_and] at hx
      cases hrow : rows.testBit x.val <;> cases hm' : m.testBit x.val <;> simp_all
    obtain ⟨a, ha, hit'⟩ := covers x row.1
    refine ⟨a, Finset.mem_erase.mpr ⟨?_, ha⟩, hit'⟩
    rintro rfl
    simp [row.2] at hit'

private theorem consBranch {catalogue choices : List Nat} {rows budget m : Nat}
    (head : Impossible catalogue (removeRows rows m) budget)
    (tail : ∀ a ∈ choices, Impossible catalogue (removeRows rows a) budget) :
    ∀ a ∈ m :: choices, Impossible catalogue (removeRows rows a) budget := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact head
  · exact tail a ha

private theorem nilBranch {catalogue : List Nat} {rows budget : Nat} :
    ∀ a ∈ ([] : List Nat), Impossible catalogue (removeRows rows a) budget := by simp

private theorem packing {catalogue : List Nat} {rows budget : Nat} {points : Finset (Fin 64)}
    (size : budget < points.card)
    (present : ∀ x ∈ points, rows.testBit x.val = true)
    (check : catalogue.all (fun m => decide ((points.filter (fun x => m.testBit x.val = true)).card ≤ 1)) = true) :
    Impossible catalogue rows budget := by
  classical
  intro cover valid card covers
  let select (x : Fin 64) : Nat := if h : x ∈ points then
    Classical.choose (covers x (present x h)) else 0
  have selected (x : Fin 64) (h : x ∈ points) :
      select x ∈ cover ∧ (select x).testBit x.val = true := by
    simpa only [select, dif_pos h] using Classical.choose_spec (covers x (present x h))
  have inj : Set.InjOn select (↑points : Set (Fin 64)) := by
    intro x hx y hy eq
    have h := List.all_eq_true.mp check _ (valid _ (selected x hx).1)
    have one := Finset.card_le_one.mp (of_decide_eq_true h)
    apply one
    · exact Finset.mem_filter.mpr ⟨hx, (selected x hx).2⟩
    · exact Finset.mem_filter.mpr ⟨hy, eq ▸ (selected y hy).2⟩
  have le := Finset.card_le_card_of_injOn select (fun x hx => (selected x hx).1) inj
  omega

private theorem exactLower {table limit : Nat} {catalogue : List Nat}
    (check : ∀ c, catalogueCheck table catalogue (cubeMask c) = true)
    (root : Impossible catalogue table limit) :
    ¬ (∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ limit ∧ ∀ x : Fin 6 → Bool,
      table.testBit (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6,
        cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  classical
  rintro ⟨cover, hcard, hcover⟩
  have expand (c) (hc : c ∈ cover) : ∃ m ∈ catalogue, Fits (cubeMask c) m := by
    apply catalogue_sound (check c)
    apply fits_of_bits
    intro n h
    by_cases hn : n < 64
    · have hp := (cube_bit c ⟨n, hn⟩).mp h
      simpa only [code_point] using (hcover (point ⟨n, hn⟩)).mpr ⟨c, hc, hp⟩
    · simp [cubeMask, Nat.testBit_and, literal_outside _ _ _ (by omega : 64 ≤ n)] at h
  let select (c : Fin 6 → Fin 3) : Nat :=
    if h : c ∈ cover then Classical.choose (expand c h) else 0
  have selected (c) (hc : c ∈ cover) : select c ∈ catalogue ∧ Fits (cubeMask c) (select c) := by
    simpa only [select, dif_pos hc] using Classical.choose_spec (expand c hc)
  apply root (cover.image select)
  · intro m hm
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
    exact (selected c hc).1
  · exact Finset.card_image_le.trans hcard
  · intro x hx
    have hp : table.testBit (code (point x)) = true := by simpa only [code_point] using hx
    obtain ⟨c, hc, hit⟩ := (hcover (point x)).mp hp
    exact ⟨select c, Finset.mem_image_of_mem select hc, fits_bit (selected c hc).2 ((cube_bit c x).mpr hit)⟩



private def catalogue : List Nat := [1140868096, 2305878194122661888, 8738, 2459528346497712128, 2251834173947912, 578721382569869312, 42949672970, 2814792716779520, 723390690146385920, 12249790986447749120, 217017207043915776, 14355223812243456, 51539607564, 3377751260135424, 15, 4222124650659840, 72057594054705152, 72058693549555712, 4503599628419072, 4503668346847232, 1028, 4611686019501129728, 292057776128, 83886080, 343597383680, 8912896, 13835058055282163712]

private theorem catalogue00 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![0, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue01 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![0, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue02 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![0, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue10 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![1, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue11 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![1, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue12 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![1, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue20 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![2, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue21 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![2, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue22 : ∀ c d e f : Fin 3,
    catalogueCheck 16951313007853987375 catalogue (cubeMask ![2, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem checkedCatalogue (c : Fin 6 → Fin 3) :
    catalogueCheck 16951313007853987375 catalogue (cubeMask c) = true := by
  have eq : c = ![c 0, c 1, c 2, c 3, c 4, c 5] := by
    ext i
    fin_cases i <;> rfl
  conv => lhs; arg 3; arg 1; rw [eq]
  generalize c 0 = a
  generalize c 1 = b
  fin_cases a <;> fin_cases b
  · exact catalogue00 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue01 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue02 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue10 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue11 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue12 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue20 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue21 (c 2) (c 3) (c 4) (c 5)
  · exact catalogue22 (c 2) (c 3) (c 4) (c 5)

private theorem pivot0 :
    catalogue.filter (fun m => m.testBit 0) = [15] := by decide +kernel

private theorem pivot5 :
    catalogue.filter (fun m => m.testBit 5) = [8738] := by decide +kernel

private theorem pivot14 :
    catalogue.filter (fun m => m.testBit 14) = [1140868096] := by decide +kernel

private theorem pivot20 :
    catalogue.filter (fun m => m.testBit 20) = [4503599628419072] := by decide +kernel

private theorem pivot23 :
    catalogue.filter (fun m => m.testBit 23) = [8912896] := by decide +kernel

private theorem pivot24 :
    catalogue.filter (fun m => m.testBit 24) = [72057594054705152, 83886080] := by decide +kernel

private theorem pivot29 :
    catalogue.filter (fun m => m.testBit 29) = [2305878194122661888] := by decide +kernel

private theorem pivot33 :
    catalogue.filter (fun m => m.testBit 33) = [42949672970, 2814792716779520] := by decide +kernel

private theorem pivot34 :
    catalogue.filter (fun m => m.testBit 34) = [51539607564, 3377751260135424, 292057776128] := by decide +kernel

private theorem pivot36 :
    catalogue.filter (fun m => m.testBit 36) = [4503668346847232, 343597383680] := by decide +kernel

private theorem pivot38 :
    catalogue.filter (fun m => m.testBit 38) = [292057776128, 343597383680] := by decide +kernel

private theorem pivot40 :
    catalogue.filter (fun m => m.testBit 40) = [72058693549555712] := by decide +kernel

private theorem pivot43 :
    catalogue.filter (fun m => m.testBit 43) = [578721382569869312] := by decide +kernel

private theorem pivot50 :
    catalogue.filter (fun m => m.testBit 50) = [3377751260135424, 4222124650659840] := by decide +kernel

private theorem pivot53 :
    catalogue.filter (fun m => m.testBit 53) = [2459528346497712128, 14355223812243456] := by decide +kernel

private theorem node0 : Impossible catalogue 13835339530258874368 1 := by
  exact packing (points := {48, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node1 : Impossible catalogue 13979173243358019584 1 := by
  exact packing (points := {57, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node2 : Impossible catalogue 13988461917589471232 2 := by
  exact branch (pivot := 53) (by decide) pivot53
    (consBranch (m := 2459528346497712128) node0 (consBranch (m := 14355223812243456) node1 (nilBranch)))

private theorem node3 : Impossible catalogue 13988180442612760576 1 := by
  exact packing (points := {53, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node4 : Impossible catalogue 13988461917589471232 1 := by
  exact packing (points := {48, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5 : Impossible catalogue 13989587817496313856 2 := by
  exact branch (pivot := 50) (by decide) pivot50
    (consBranch (m := 3377751260135424) node4 (consBranch (m := 4222124650659840) node3 (nilBranch)))

private theorem node6 : Impossible catalogue 13989587834676183040 3 := by
  exact branch (pivot := 34) (by decide) pivot34
    (consBranch (m := 51539607564) node5 (consBranch (m := 3377751260135424) node2 (consBranch (m := 292057776128) node5 (nilBranch))))

private theorem node7 : Impossible catalogue 13989587834676183040 2 := by
  exact packing (points := {34, 48, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node8 : Impossible catalogue 13989588109554089984 3 := by
  exact branch (pivot := 38) (by decide) pivot38
    (consBranch (m := 292057776128) node5 (consBranch (m := 343597383680) node7 (nilBranch)))

private theorem node9 : Impossible catalogue 13989588178273566720 4 := by
  exact branch (pivot := 36) (by decide) pivot36
    (consBranch (m := 4503668346847232) node8 (consBranch (m := 343597383680) node6 (nilBranch)))

private theorem node10 : Impossible catalogue 13989024867542892544 2 := by
  exact branch (pivot := 53) (by decide) pivot53
    (consBranch (m := 2459528346497712128) node0 (consBranch (m := 14355223812243456) node1 (nilBranch)))

private theorem node11 : Impossible catalogue 13989024867542892544 1 := by
  exact packing (points := {48, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node12 : Impossible catalogue 13990150767449735168 2 := by
  exact branch (pivot := 50) (by decide) pivot50
    (consBranch (m := 3377751260135424) node11 (consBranch (m := 4222124650659840) node3 (nilBranch)))

private theorem node13 : Impossible catalogue 13990150784629604352 3 := by
  exact branch (pivot := 34) (by decide) pivot34
    (consBranch (m := 51539607564) node12 (consBranch (m := 3377751260135424) node10 (consBranch (m := 292057776128) node12 (nilBranch))))

private theorem node14 : Impossible catalogue 13990150784629604352 2 := by
  exact packing (points := {34, 48, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node15 : Impossible catalogue 13990151059507511296 3 := by
  exact branch (pivot := 38) (by decide) pivot38
    (consBranch (m := 292057776128) node12 (consBranch (m := 343597383680) node14 (nilBranch)))

private theorem node16 : Impossible catalogue 13990151128226988032 4 := by
  exact branch (pivot := 36) (by decide) pivot36
    (consBranch (m := 4503668346847232) node15 (consBranch (m := 343597383680) node13 (nilBranch)))

private theorem node17 : Impossible catalogue 13990151136816922624 5 := by
  exact branch (pivot := 33) (by decide) pivot33
    (consBranch (m := 42949672970) node16 (consBranch (m := 2814792716779520) node9 (nilBranch)))

private theorem node18 : Impossible catalogue 14568872519386791936 6 := by
  exact branch (pivot := 43) (by decide) pivot43
    (consBranch (m := 578721382569869312) node17 (nilBranch))

private theorem node19 : Impossible catalogue 14568872519403569152 7 := by
  exact branch (pivot := 24) (by decide) pivot24
    (consBranch (m := 72057594054705152) node18 (consBranch (m := 83886080) node18 (nilBranch)))

private theorem node20 : Impossible catalogue 14640931212953124864 8 := by
  exact branch (pivot := 40) (by decide) pivot40
    (consBranch (m := 72058693549555712) node19 (nilBranch))

private theorem node21 : Impossible catalogue 16946809407075778560 9 := by
  exact branch (pivot := 29) (by decide) pivot29
    (consBranch (m := 2305878194122661888) node20 (nilBranch))

private theorem node22 : Impossible catalogue 16946809407084691456 10 := by
  exact branch (pivot := 23) (by decide) pivot23
    (consBranch (m := 8912896) node21 (nilBranch))

private theorem node23 : Impossible catalogue 16951313006713110528 11 := by
  exact branch (pivot := 20) (by decide) pivot20
    (consBranch (m := 4503599628419072) node22 (nilBranch))

private theorem node24 : Impossible catalogue 16951313007853978624 12 := by
  exact branch (pivot := 14) (by decide) pivot14
    (consBranch (m := 1140868096) node23 (nilBranch))

private theorem node25 : Impossible catalogue 16951313007853987360 13 := by
  exact branch (pivot := 5) (by decide) pivot5
    (consBranch (m := 8738) node24 (nilBranch))

private theorem node26 : Impossible catalogue 16951313007853987375 14 := by
  exact branch (pivot := 0) (by decide) pivot0
    (consBranch (m := 15) node25 (nilBranch))

end PEqualNP.Outside.L_lib_6820

theorem PEqualNP.Outside.L_lib_6820 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1704486447 : Nat) + (3946785118 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_6820.exactLower PEqualNP.Outside.L_lib_6820.checkedCatalogue PEqualNP.Outside.L_lib_6820.node26
