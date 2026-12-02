import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6440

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



private def catalogue : List Nat := [4503668347895824, 288234774265332736, 4415226381316, 67372036, 83887360, 1285, 2449995580684894208, 2459528346497712128, 2155905152, 2814749767761920, 14355223812243456, 13245679140864, 13369344, 17660905521152, 269484032, 17, 285212672, 4899916394579099648, 5242880, 131074, 35184372097024, 2251834173423616, 549755814016, 9223372039002259456, 584115552256, 10995116277760, 40960, 11529215046068469760, 3, 52776558133248, 13835058055282163712]

private theorem catalogue00 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![0, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue01 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![0, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue02 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![0, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue10 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![1, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue11 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![1, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue12 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![1, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue20 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![2, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue21 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![2, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue22 : ∀ c d e f : Fin 3,
    catalogueCheck 16589922494599570839 catalogue (cubeMask ![2, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem checkedCatalogue (c : Fin 6 → Fin 3) :
    catalogueCheck 16589922494599570839 catalogue (cubeMask c) = true := by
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
    catalogue.filter (fun m => m.testBit 0) = [1285, 17, 3] := by decide +kernel

private theorem pivot1 :
    catalogue.filter (fun m => m.testBit 1) = [131074, 3] := by decide +kernel

private theorem pivot2 :
    catalogue.filter (fun m => m.testBit 2) = [4415226381316, 67372036, 1285] := by decide +kernel

private theorem pivot4 :
    catalogue.filter (fun m => m.testBit 4) = [4503668347895824, 17] := by decide +kernel

private theorem pivot7 :
    catalogue.filter (fun m => m.testBit 7) = [2155905152, 549755814016] := by decide +kernel

private theorem pivot8 :
    catalogue.filter (fun m => m.testBit 8) = [83887360, 1285] := by decide +kernel

private theorem pivot13 :
    catalogue.filter (fun m => m.testBit 13) = [35184372097024, 40960] := by decide +kernel

private theorem pivot17 :
    catalogue.filter (fun m => m.testBit 17) = [2814749767761920, 131074] := by decide +kernel

private theorem pivot18 :
    catalogue.filter (fun m => m.testBit 18) = [67372036, 13369344] := by decide +kernel

private theorem pivot19 :
    catalogue.filter (fun m => m.testBit 19) = [2814749767761920, 13369344] := by decide +kernel

private theorem pivot24 :
    catalogue.filter (fun m => m.testBit 24) = [83887360, 285212672] := by decide +kernel

private theorem pivot28 :
    catalogue.filter (fun m => m.testBit 28) = [269484032, 285212672] := by decide +kernel

private theorem pivot31 :
    catalogue.filter (fun m => m.testBit 31) = [2155905152, 9223372039002259456] := by decide +kernel

private theorem pivot36 :
    catalogue.filter (fun m => m.testBit 36) = [4503668347895824, 17660905521152] := by decide +kernel

private theorem pivot39 :
    catalogue.filter (fun m => m.testBit 39) = [549755814016, 584115552256] := by decide +kernel

private theorem pivot41 :
    catalogue.filter (fun m => m.testBit 41) = [2449995580684894208, 10995116277760] := by decide +kernel

private theorem pivot43 :
    catalogue.filter (fun m => m.testBit 43) = [13245679140864, 10995116277760] := by decide +kernel

private theorem pivot48 :
    catalogue.filter (fun m => m.testBit 48) = [14355223812243456] := by decide +kernel

private theorem node0 : Impossible catalogue 16575567199910764544 9 := by
  exact packing (points := {13, 18, 24, 34, 39, 41, 44, 51, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node1 : Impossible catalogue 16575531467938758656 8 := by
  exact packing (points := {15, 18, 24, 34, 41, 44, 51, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node2 : Impossible catalogue 16575566652213559296 6 := by
  exact packing (points := {28, 31, 34, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3 : Impossible catalogue 16575566652012232704 6 := by
  exact packing (points := {26, 31, 34, 41, 44, 51, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node4 : Impossible catalogue 16575566652297445376 7 := by
  exact branch (pivot := 24) (by decide) pivot24
    (consBranch (m := 83887360) node2 (consBranch (m := 285212672) node3 (nilBranch)))

private theorem node5 : Impossible catalogue 16575566652230336512 6 := by
  exact packing (points := {24, 31, 34, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node6 : Impossible catalogue 16573314852429234176 6 := by
  exact packing (points := {22, 24, 31, 34, 41, 44, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node7 : Impossible catalogue 16575566652243443712 7 := by
  exact branch (pivot := 19) (by decide) pivot19
    (consBranch (m := 2814749767761920) node6 (consBranch (m := 13369344) node5 (nilBranch)))

private theorem node8 : Impossible catalogue 16575566652310814720 8 := by
  exact branch (pivot := 18) (by decide) pivot18
    (consBranch (m := 67372036) node7 (consBranch (m := 13369344) node4 (nilBranch)))

private theorem node9 : Impossible catalogue 16575566652310855680 9 := by
  exact branch (pivot := 13) (by decide) pivot13
    (consBranch (m := 35184372097024) node1 (consBranch (m := 40960) node8 (nilBranch)))

private theorem node10 : Impossible catalogue 16575567202066669696 10 := by
  exact branch (pivot := 7) (by decide) pivot7
    (consBranch (m := 2155905152) node0 (consBranch (m := 549755814016) node9 (nilBranch)))

private theorem node11 : Impossible catalogue 16575567199826878468 8 := by
  exact packing (points := {2, 13, 19, 28, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node12 : Impossible catalogue 16575567199910764544 8 := by
  exact packing (points := {13, 18, 24, 34, 39, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node13 : Impossible catalogue 16575567199910765828 9 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 83887360) node11 (consBranch (m := 1285) node12 (nilBranch)))

private theorem node14 : Impossible catalogue 16575566652226969604 8 := by
  exact packing (points := {2, 13, 19, 28, 31, 35, 41, 44, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node15 : Impossible catalogue 16575566652310855680 8 := by
  exact packing (points := {13, 18, 24, 31, 34, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node16 : Impossible catalogue 16575566652310856964 9 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 83887360) node14 (consBranch (m := 1285) node15 (nilBranch)))

private theorem node17 : Impossible catalogue 16575567202066670980 10 := by
  exact branch (pivot := 7) (by decide) pivot7
    (consBranch (m := 2155905152) node13 (consBranch (m := 549755814016) node16 (nilBranch)))

private theorem node18 : Impossible catalogue 16575567202066670981 11 := by
  exact branch (pivot := 0) (by decide) pivot0
    (consBranch (m := 1285) node10 (consBranch (m := 17) node17 (consBranch (m := 3) node17 (nilBranch))))

private theorem node19 : Impossible catalogue 16575509423653388288 3 := by
  exact packing (points := {41, 51, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node20 : Impossible catalogue 16575509458013126656 3 := by
  exact packing (points := {35, 41, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node21 : Impossible catalogue 16575510007768940544 4 := by
  exact branch (pivot := 39) (by decide) pivot39
    (consBranch (m := 549755814016) node20 (consBranch (m := 584115552256) node19 (nilBranch)))

private theorem node22 : Impossible catalogue 16575527599954984960 4 := by
  exact packing (points := {35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node23 : Impossible catalogue 16575527668674461696 5 := by
  exact branch (pivot := 36) (by decide) pivot36
    (consBranch (m := 4503668347895824) node22 (consBranch (m := 17660905521152) node21 (nilBranch)))

private theorem node24 : Impossible catalogue 16575527668675510272 5 := by
  exact packing (points := {20, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node25 : Impossible catalogue 16575527668943945728 6 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 269484032) node23 (consBranch (m := 285212672) node24 (nilBranch)))

private theorem node26 : Impossible catalogue 16575532084170326016 6 := by
  exact packing (points := {20, 34, 39, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node27 : Impossible catalogue 16575532084170326020 7 := by
  exact branch (pivot := 2) (by decide) pivot2
    (consBranch (m := 4415226381316) node25 (consBranch (m := 67372036) node26 (consBranch (m := 1285) node26 (nilBranch))))

private theorem node28 : Impossible catalogue 16575532084175044608 7 := by
  exact packing (points := {19, 20, 34, 39, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node29 : Impossible catalogue 16575532084175306756 8 := by
  exact branch (pivot := 18) (by decide) pivot18
    (consBranch (m := 67372036) node28 (consBranch (m := 13369344) node27 (nilBranch)))

private theorem node30 : Impossible catalogue 16575544608025477120 3 := by
  exact packing (points := {41, 51, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node31 : Impossible catalogue 16575544642385215488 3 := by
  exact packing (points := {35, 41, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node32 : Impossible catalogue 16575545192141029376 4 := by
  exact branch (pivot := 39) (by decide) pivot39
    (consBranch (m := 549755814016) node31 (consBranch (m := 584115552256) node30 (nilBranch)))

private theorem node33 : Impossible catalogue 16575562784327073792 4 := by
  exact packing (points := {35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node34 : Impossible catalogue 16575562853046550528 5 := by
  exact branch (pivot := 36) (by decide) pivot36
    (consBranch (m := 4503668347895824) node33 (consBranch (m := 17660905521152) node32 (nilBranch)))

private theorem node35 : Impossible catalogue 16575562853047599104 5 := by
  exact packing (points := {20, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node36 : Impossible catalogue 16575562853316034560 6 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 269484032) node34 (consBranch (m := 285212672) node35 (nilBranch)))

private theorem node37 : Impossible catalogue 16575567268542414848 6 := by
  exact packing (points := {20, 34, 39, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node38 : Impossible catalogue 16575567268542414852 7 := by
  exact branch (pivot := 2) (by decide) pivot2
    (consBranch (m := 4415226381316) node36 (consBranch (m := 67372036) node37 (consBranch (m := 1285) node37 (nilBranch))))

private theorem node39 : Impossible catalogue 16575567268547133440 7 := by
  exact packing (points := {19, 20, 34, 39, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node40 : Impossible catalogue 16575567268547395588 8 := by
  exact branch (pivot := 18) (by decide) pivot18
    (consBranch (m := 67372036) node39 (consBranch (m := 13369344) node38 (nilBranch)))

private theorem node41 : Impossible catalogue 16575567268547403780 9 := by
  exact branch (pivot := 13) (by decide) pivot13
    (consBranch (m := 35184372097024) node29 (consBranch (m := 40960) node40 (nilBranch)))

private theorem node42 : Impossible catalogue 16575567268631289856 9 := by
  exact packing (points := {13, 18, 20, 24, 34, 39, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node43 : Impossible catalogue 16575567268631291140 10 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 83887360) node41 (consBranch (m := 1285) node42 (nilBranch)))

private theorem node44 : Impossible catalogue 16575531536575397892 8 := by
  exact packing (points := {2, 15, 19, 20, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node45 : Impossible catalogue 4902168194392784896 1 := by
  exact packing (points := {51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node46 : Impossible catalogue 4902168228752523264 1 := by
  exact packing (points := {35, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node47 : Impossible catalogue 4902177024845545472 2 := by
  exact branch (pivot := 43) (by decide) pivot43
    (consBranch (m := 13245679140864) node45 (consBranch (m := 10995116277760) node46 (nilBranch)))

private theorem node48 : Impossible catalogue 7352161610414161920 2 := by
  exact packing (points := {35, 45, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node49 : Impossible catalogue 7352172605530439680 3 := by
  exact branch (pivot := 41) (by decide) pivot41
    (consBranch (m := 2449995580684894208) node47 (consBranch (m := 10995116277760) node48 (nilBranch)))

private theorem node50 : Impossible catalogue 7352190197716484096 3 := by
  exact packing (points := {35, 41, 44, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node51 : Impossible catalogue 7352190266435960832 4 := by
  exact branch (pivot := 36) (by decide) pivot36
    (consBranch (m := 4503668347895824) node50 (consBranch (m := 17660905521152) node49 (nilBranch)))

private theorem node52 : Impossible catalogue 16575562303290736640 4 := by
  exact packing (points := {35, 36, 41, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node53 : Impossible catalogue 16575562305438220288 5 := by
  exact branch (pivot := 31) (by decide) pivot31
    (consBranch (m := 2155905152) node52 (consBranch (m := 9223372039002259456) node51 (nilBranch)))

private theorem node54 : Impossible catalogue 16575562305439268864 5 := by
  exact packing (points := {20, 31, 35, 41, 44, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node55 : Impossible catalogue 16575562305707704320 6 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 269484032) node53 (consBranch (m := 285212672) node54 (nilBranch)))

private theorem node56 : Impossible catalogue 16575566720934084608 6 := by
  exact packing (points := {20, 31, 34, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node57 : Impossible catalogue 16575566720934084612 7 := by
  exact branch (pivot := 2) (by decide) pivot2
    (consBranch (m := 4415226381316) node55 (consBranch (m := 67372036) node56 (consBranch (m := 1285) node56 (nilBranch))))

private theorem node58 : Impossible catalogue 16573314921132982272 6 := by
  exact packing (points := {20, 23, 34, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node59 : Impossible catalogue 16575566720947191808 7 := by
  exact branch (pivot := 19) (by decide) pivot19
    (consBranch (m := 2814749767761920) node58 (consBranch (m := 13369344) node56 (nilBranch)))

private theorem node60 : Impossible catalogue 16575566720947453956 8 := by
  exact branch (pivot := 18) (by decide) pivot18
    (consBranch (m := 67372036) node59 (consBranch (m := 13369344) node57 (nilBranch)))

private theorem node61 : Impossible catalogue 16575566720947494916 9 := by
  exact branch (pivot := 13) (by decide) pivot13
    (consBranch (m := 35184372097024) node44 (consBranch (m := 40960) node60 (nilBranch)))

private theorem node62 : Impossible catalogue 16575566721031380992 9 := by
  exact packing (points := {13, 18, 20, 24, 31, 34, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node63 : Impossible catalogue 16575566721031382276 10 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 83887360) node61 (consBranch (m := 1285) node62 (nilBranch)))

private theorem node64 : Impossible catalogue 16575567270787196292 11 := by
  exact branch (pivot := 7) (by decide) pivot7
    (consBranch (m := 2155905152) node43 (consBranch (m := 549755814016) node63 (nilBranch)))

private theorem node65 : Impossible catalogue 16575567270787196309 12 := by
  exact branch (pivot := 4) (by decide) pivot4
    (consBranch (m := 4503668347895824) node18 (consBranch (m := 17) node64 (nilBranch)))

private theorem node66 : Impossible catalogue 16575567199827009540 9 := by
  exact packing (points := {2, 13, 17, 22, 28, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node67 : Impossible catalogue 16575567199910895616 9 := by
  exact packing (points := {13, 17, 18, 24, 34, 39, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node68 : Impossible catalogue 16575567199910896900 10 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 83887360) node66 (consBranch (m := 1285) node67 (nilBranch)))

private theorem node69 : Impossible catalogue 16575566652227100676 9 := by
  exact packing (points := {2, 13, 17, 22, 28, 31, 35, 41, 44, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node70 : Impossible catalogue 16575531467938889728 8 := by
  exact packing (points := {15, 17, 18, 24, 34, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node71 : Impossible catalogue 16573314852399874048 5 := by
  exact packing (points := {28, 31, 34, 41, 44, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node72 : Impossible catalogue 16573314852198547456 5 := by
  exact packing (points := {26, 31, 34, 41, 44, 62}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node73 : Impossible catalogue 16573314852483760128 6 := by
  exact branch (pivot := 24) (by decide) pivot24
    (consBranch (m := 83887360) node71 (consBranch (m := 285212672) node72 (nilBranch)))

private theorem node74 : Impossible catalogue 16573314852496605184 7 := by
  exact branch (pivot := 18) (by decide) pivot18
    (consBranch (m := 67372036) node6 (consBranch (m := 13369344) node73 (nilBranch)))

private theorem node75 : Impossible catalogue 16575566652310814720 7 := by
  exact packing (points := {18, 24, 31, 34, 41, 44, 51, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node76 : Impossible catalogue 16575566652310945792 8 := by
  exact branch (pivot := 17) (by decide) pivot17
    (consBranch (m := 2814749767761920) node74 (consBranch (m := 131074) node75 (nilBranch)))

private theorem node77 : Impossible catalogue 16575566652310986752 9 := by
  exact branch (pivot := 13) (by decide) pivot13
    (consBranch (m := 35184372097024) node70 (consBranch (m := 40960) node76 (nilBranch)))

private theorem node78 : Impossible catalogue 16575566652310988036 10 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 83887360) node69 (consBranch (m := 1285) node77 (nilBranch)))

private theorem node79 : Impossible catalogue 16575567202066802052 11 := by
  exact branch (pivot := 7) (by decide) pivot7
    (consBranch (m := 2155905152) node68 (consBranch (m := 549755814016) node78 (nilBranch)))

private theorem node80 : Impossible catalogue 16573280284360835072 6 := by
  exact packing (points := {20, 34, 39, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node81 : Impossible catalogue 16573280284356640772 6 := by
  exact packing (points := {2, 20, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node82 : Impossible catalogue 16573280284361097220 7 := by
  exact branch (pivot := 18) (by decide) pivot18
    (consBranch (m := 67372036) node80 (consBranch (m := 13369344) node81 (nilBranch)))

private theorem node83 : Impossible catalogue 16575532084175306756 7 := by
  exact packing (points := {2, 19, 20, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node84 : Impossible catalogue 16575532084175437828 8 := by
  exact branch (pivot := 17) (by decide) pivot17
    (consBranch (m := 2814749767761920) node82 (consBranch (m := 131074) node83 (nilBranch)))

private theorem node85 : Impossible catalogue 16573315468732923904 6 := by
  exact packing (points := {20, 34, 39, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node86 : Impossible catalogue 16573315468728729604 6 := by
  exact packing (points := {2, 20, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node87 : Impossible catalogue 16573315468733186052 7 := by
  exact branch (pivot := 18) (by decide) pivot18
    (consBranch (m := 67372036) node85 (consBranch (m := 13369344) node86 (nilBranch)))

private theorem node88 : Impossible catalogue 16575567268547395588 7 := by
  exact packing (points := {2, 19, 20, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node89 : Impossible catalogue 16575567268547526660 8 := by
  exact branch (pivot := 17) (by decide) pivot17
    (consBranch (m := 2814749767761920) node87 (consBranch (m := 131074) node88 (nilBranch)))

private theorem node90 : Impossible catalogue 16575567268547534852 9 := by
  exact branch (pivot := 13) (by decide) pivot13
    (consBranch (m := 35184372097024) node84 (consBranch (m := 40960) node89 (nilBranch)))

private theorem node91 : Impossible catalogue 16575567268631420928 9 := by
  exact packing (points := {13, 17, 18, 20, 24, 34, 39, 41, 44, 58}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node92 : Impossible catalogue 16575567268631422212 10 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 83887360) node90 (consBranch (m := 1285) node91 (nilBranch)))

private theorem node93 : Impossible catalogue 16575566721031513348 10 := by
  exact packing (points := {2, 13, 17, 20, 23, 24, 35, 41, 44, 58, 63}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node94 : Impossible catalogue 16575567270787327364 11 := by
  exact branch (pivot := 7) (by decide) pivot7
    (consBranch (m := 2155905152) node92 (consBranch (m := 549755814016) node93 (nilBranch)))

private theorem node95 : Impossible catalogue 16575567270787327380 12 := by
  exact branch (pivot := 4) (by decide) pivot4
    (consBranch (m := 4503668347895824) node79 (consBranch (m := 17) node94 (nilBranch)))

private theorem node96 : Impossible catalogue 16575567270787327383 13 := by
  exact branch (pivot := 1) (by decide) pivot1
    (consBranch (m := 131074) node65 (consBranch (m := 3) node95 (nilBranch)))

private theorem node97 : Impossible catalogue 16589922494599570839 14 := by
  exact branch (pivot := 48) (by decide) pivot48
    (consBranch (m := 14355223812243456) node96 (nilBranch))

end PEqualNP.Outside.L_lib_6440

theorem PEqualNP.Outside.L_lib_6440 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2514396567 : Nat) + (3862642332 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_6440.exactLower PEqualNP.Outside.L_lib_6440.checkedCatalogue PEqualNP.Outside.L_lib_6440.node97
