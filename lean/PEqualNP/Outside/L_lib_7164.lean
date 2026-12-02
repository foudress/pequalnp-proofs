import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7164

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



private def catalogue : List Nat := [70643622101056, 74766790706176, 75058848464896, 87960930242560, 93458488360960, 9570295237050368, 570434048, 2694840320, 52776558145536, 805318656, 14355223812243456, 855638016, 13245679140864, 224300372066304, 263882790666240, 281474976776192, 65537, 16842752, 67109888, 18014673387388928, 83886080, 22517998136852480, 8589934594, 144115188109410304, 514, 144678138029277184, 9007199256838144, 35321811042304, 576469548396445696, 8388736, 8912896, 42949672960, 720575940379279360, 3, 192]

private theorem catalogue00 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![0, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue01 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![0, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue02 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![0, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue10 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![1, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue11 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![1, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue12 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![1, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue20 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![2, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue21 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![2, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue22 : ∀ c d e f : Fin 3,
    catalogueCheck 753224214670571203 catalogue (cubeMask ![2, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem checkedCatalogue (c : Fin 6 → Fin 3) :
    catalogueCheck 753224214670571203 catalogue (cubeMask c) = true := by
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
    catalogue.filter (fun m => m.testBit 0) = [65537, 3] := by decide +kernel

private theorem pivot6 :
    catalogue.filter (fun m => m.testBit 6) = [70643622101056, 192] := by decide +kernel

private theorem pivot7 :
    catalogue.filter (fun m => m.testBit 7) = [8388736, 192] := by decide +kernel

private theorem pivot9 :
    catalogue.filter (fun m => m.testBit 9) = [570434048, 514] := by decide +kernel

private theorem pivot10 :
    catalogue.filter (fun m => m.testBit 10) = [74766790706176, 67109888] := by decide +kernel

private theorem pivot12 :
    catalogue.filter (fun m => m.testBit 12) = [87960930242560, 52776558145536, 805318656] := by decide +kernel

private theorem pivot14 :
    catalogue.filter (fun m => m.testBit 14) = [70643622101056, 74766790706176, 87960930242560] := by decide +kernel

private theorem pivot16 :
    catalogue.filter (fun m => m.testBit 16) = [281474976776192, 65537, 16842752] := by decide +kernel

private theorem pivot19 :
    catalogue.filter (fun m => m.testBit 19) = [8912896] := by decide +kernel

private theorem pivot24 :
    catalogue.filter (fun m => m.testBit 24) = [855638016, 16842752, 83886080] := by decide +kernel

private theorem pivot26 :
    catalogue.filter (fun m => m.testBit 26) = [67109888, 83886080] := by decide +kernel

private theorem pivot28 :
    catalogue.filter (fun m => m.testBit 28) = [805318656, 855638016] := by decide +kernel

private theorem pivot31 :
    catalogue.filter (fun m => m.testBit 31) = [2694840320] := by decide +kernel

private theorem pivot33 :
    catalogue.filter (fun m => m.testBit 33) = [9570295237050368, 8589934594, 42949672960] := by decide +kernel

private theorem pivot34 :
    catalogue.filter (fun m => m.testBit 34) = [75058848464896, 13245679140864] := by decide +kernel

private theorem pivot40 :
    catalogue.filter (fun m => m.testBit 40) = [93458488360960] := by decide +kernel

private theorem pivot45 :
    catalogue.filter (fun m => m.testBit 45) = [52776558145536, 263882790666240, 35321811042304] := by decide +kernel

private theorem pivot47 :
    catalogue.filter (fun m => m.testBit 47) = [224300372066304, 263882790666240] := by decide +kernel

private theorem node0 : Impossible catalogue 753130478608856706 10 := by
  exact packing (points := {1, 7, 10, 12, 24, 34, 37, 47, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node1 : Impossible catalogue 753130753453216770 9 := by
  exact packing (points := {1, 10, 12, 24, 34, 37, 47, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node2 : Impossible catalogue 753130753402875904 7 := by
  exact packing (points := {12, 25, 33, 34, 47, 48, 54, 59}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3 : Impossible catalogue 753130753419653120 7 := by
  exact packing (points := {12, 24, 33, 34, 47, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node4 : Impossible catalogue 753130753486761984 8 := by
  exact branch (pivot := 26) (by decide) pivot26
    (consBranch (m := 67109888) node3 (consBranch (m := 83886080) node2 (nilBranch)))

private theorem node5 : Impossible catalogue 743375688370757632 3 := by
  exact packing (points := {13, 38, 48, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node6 : Impossible catalogue 743375688370765824 3 := by
  exact packing (points := {14, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node7 : Impossible catalogue 743375688370778112 4 := by
  exact branch (pivot := 12) (by decide) pivot12
    (consBranch (m := 87960930242560) node5 (consBranch (m := 52776558145536) node6 (consBranch (m := 805318656) node6 (nilBranch))))

private theorem node8 : Impossible catalogue 743375688370778112 3 := by
  exact packing (points := {12, 38, 48, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node9 : Impossible catalogue 743410872742866944 4 := by
  exact branch (pivot := 45) (by decide) pivot45
    (consBranch (m := 52776558145536) node6 (consBranch (m := 263882790666240) node8 (consBranch (m := 35321811042304) node8 (nilBranch))))

private theorem node10 : Impossible catalogue 743551610231222272 5 := by
  exact branch (pivot := 47) (by decide) pivot47
    (consBranch (m := 224300372066304) node9 (consBranch (m := 263882790666240) node7 (nilBranch)))

private theorem node11 : Impossible catalogue 753121896878338048 5 := by
  exact packing (points := {12, 37, 38, 47, 48, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node12 : Impossible catalogue 753121905468272640 6 := by
  exact branch (pivot := 33) (by decide) pivot33
    (consBranch (m := 9570295237050368) node10 (consBranch (m := 8589934594) node11 (consBranch (m := 42949672960) node11 (nilBranch))))

private theorem node13 : Impossible catalogue 753130461043105792 5 := by
  exact packing (points := {13, 33, 43, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node14 : Impossible catalogue 753130461043109888 5 := by
  exact packing (points := {12, 33, 43, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node15 : Impossible catalogue 753130461043126272 6 := by
  exact branch (pivot := 14) (by decide) pivot14
    (consBranch (m := 70643622101056) node14 (consBranch (m := 74766790706176) node14 (consBranch (m := 87960930242560) node13 (nilBranch))))

private theorem node16 : Impossible catalogue 753130753100902400 7 := by
  exact branch (pivot := 34) (by decide) pivot34
    (consBranch (m := 75058848464896) node15 (consBranch (m := 13245679140864) node12 (nilBranch)))

private theorem node17 : Impossible catalogue 753130753402892288 7 := by
  exact packing (points := {12, 25, 33, 34, 47, 48, 54, 59}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node18 : Impossible catalogue 753130753419669504 8 := by
  exact branch (pivot := 24) (by decide) pivot24
    (consBranch (m := 855638016) node16 (consBranch (m := 16842752) node17 (consBranch (m := 83886080) node17 (nilBranch))))

private theorem node19 : Impossible catalogue 753130753486779392 9 := by
  exact branch (pivot := 10) (by decide) pivot10
    (consBranch (m := 74766790706176) node4 (consBranch (m := 67109888) node18 (nilBranch)))

private theorem node20 : Impossible catalogue 753130753486779906 10 := by
  exact branch (pivot := 9) (by decide) pivot9
    (consBranch (m := 570434048) node1 (consBranch (m := 514) node19 (nilBranch)))

private theorem node21 : Impossible catalogue 753130753486780098 11 := by
  exact branch (pivot := 6) (by decide) pivot6
    (consBranch (m := 70643622101056) node0 (consBranch (m := 192) node20 (nilBranch)))

private theorem node22 : Impossible catalogue 753130478222966784 5 := by
  exact packing (points := {33, 34, 45, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node23 : Impossible catalogue 753130478223032320 5 := by
  exact packing (points := {16, 33, 34, 45, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node24 : Impossible catalogue 753130478239809536 6 := by
  exact branch (pivot := 24) (by decide) pivot24
    (consBranch (m := 855638016) node23 (consBranch (m := 16842752) node22 (consBranch (m := 83886080) node23 (nilBranch))))

private theorem node25 : Impossible catalogue 753130478223036416 6 := by
  exact packing (points := {12, 16, 33, 34, 47, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node26 : Impossible catalogue 753130478508249088 7 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 805318656) node24 (consBranch (m := 855638016) node25 (nilBranch)))

private theorem node27 : Impossible catalogue 753130478575357952 7 := by
  exact packing (points := {12, 16, 26, 33, 34, 47, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node28 : Impossible catalogue 753130478575358976 8 := by
  exact branch (pivot := 10) (by decide) pivot10
    (consBranch (m := 74766790706176) node27 (consBranch (m := 67109888) node26 (nilBranch)))

private theorem node29 : Impossible catalogue 753130478608921600 8 := by
  exact packing (points := {10, 12, 16, 25, 33, 34, 47, 52, 59}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node30 : Impossible catalogue 753130478608922112 9 := by
  exact branch (pivot := 9) (by decide) pivot9
    (consBranch (m := 570434048) node28 (consBranch (m := 514) node29 (nilBranch)))

private theorem node31 : Impossible catalogue 753130478608922240 10 := by
  exact branch (pivot := 7) (by decide) pivot7
    (consBranch (m := 8388736) node30 (consBranch (m := 192) node30 (nilBranch)))

private theorem node32 : Impossible catalogue 752840430491533312 4 := by
  exact packing (points := {33, 38, 45, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node33 : Impossible catalogue 752848986066386944 4 := by
  exact packing (points := {33, 43, 45, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node34 : Impossible catalogue 752849278124163072 5 := by
  exact branch (pivot := 34) (by decide) pivot34
    (consBranch (m := 75058848464896) node33 (consBranch (m := 13245679140864) node32 (nilBranch)))

private theorem node35 : Impossible catalogue 752849278124167168 5 := by
  exact packing (points := {12, 33, 34, 47, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node36 : Impossible catalogue 752849278392602624 6 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 805318656) node34 (consBranch (m := 855638016) node35 (nilBranch)))

private theorem node37 : Impossible catalogue 753130753369313280 6 := by
  exact packing (points := {12, 33, 34, 47, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node38 : Impossible catalogue 753130753369378816 7 := by
  exact branch (pivot := 16) (by decide) pivot16
    (consBranch (m := 281474976776192) node36 (consBranch (m := 65537) node37 (consBranch (m := 16842752) node37 (nilBranch))))

private theorem node39 : Impossible catalogue 753130753100873728 5 := by
  exact packing (points := {33, 34, 45, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node40 : Impossible catalogue 753130753100939264 5 := by
  exact packing (points := {16, 33, 34, 45, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node41 : Impossible catalogue 753130753117716480 6 := by
  exact branch (pivot := 24) (by decide) pivot24
    (consBranch (m := 855638016) node40 (consBranch (m := 16842752) node39 (consBranch (m := 83886080) node40 (nilBranch))))

private theorem node42 : Impossible catalogue 753130753100943360 6 := by
  exact packing (points := {12, 16, 33, 34, 47, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node43 : Impossible catalogue 753130753386156032 7 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 805318656) node41 (consBranch (m := 855638016) node42 (nilBranch)))

private theorem node44 : Impossible catalogue 753130753453264896 8 := by
  exact branch (pivot := 26) (by decide) pivot26
    (consBranch (m := 67109888) node43 (consBranch (m := 83886080) node38 (nilBranch)))

private theorem node45 : Impossible catalogue 753130753117732864 7 := by
  exact branch (pivot := 14) (by decide) pivot14
    (consBranch (m := 70643622101056) node24 (consBranch (m := 74766790706176) node41 (consBranch (m := 87960930242560) node41 (nilBranch))))

private theorem node46 : Impossible catalogue 752840430491553792 5 := by
  exact packing (points := {12, 33, 38, 47, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node47 : Impossible catalogue 752848986066391040 4 := by
  exact packing (points := {12, 33, 43, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node48 : Impossible catalogue 752848986066407424 5 := by
  exact branch (pivot := 14) (by decide) pivot14
    (consBranch (m := 70643622101056) node47 (consBranch (m := 74766790706176) node47 (consBranch (m := 87960930242560) node33 (nilBranch))))

private theorem node49 : Impossible catalogue 752849278124183552 6 := by
  exact branch (pivot := 34) (by decide) pivot34
    (consBranch (m := 75058848464896) node48 (consBranch (m := 13245679140864) node46 (nilBranch)))

private theorem node50 : Impossible catalogue 753130753100894208 6 := by
  exact packing (points := {12, 33, 34, 47, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node51 : Impossible catalogue 753130753100959744 7 := by
  exact branch (pivot := 16) (by decide) pivot16
    (consBranch (m := 281474976776192) node49 (consBranch (m := 65537) node50 (consBranch (m := 16842752) node50 (nilBranch))))

private theorem node52 : Impossible catalogue 753130753386172416 8 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 805318656) node45 (consBranch (m := 855638016) node51 (nilBranch)))

private theorem node53 : Impossible catalogue 753130753453282304 9 := by
  exact branch (pivot := 10) (by decide) pivot10
    (consBranch (m := 74766790706176) node44 (consBranch (m := 67109888) node52 (nilBranch)))

private theorem node54 : Impossible catalogue 753130753486827520 8 := by
  exact packing (points := {12, 16, 25, 26, 33, 34, 47, 52, 59}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node55 : Impossible catalogue 753130753151287296 7 := by
  exact packing (points := {14, 16, 25, 33, 34, 45, 52, 59}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node56 : Impossible catalogue 752840430491561984 5 := by
  exact packing (points := {12, 33, 38, 47, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node57 : Impossible catalogue 752848986066395136 4 := by
  exact packing (points := {13, 33, 43, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node58 : Impossible catalogue 752848986066399232 4 := by
  exact packing (points := {12, 33, 43, 52, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node59 : Impossible catalogue 752848986066415616 5 := by
  exact branch (pivot := 14) (by decide) pivot14
    (consBranch (m := 70643622101056) node58 (consBranch (m := 74766790706176) node58 (consBranch (m := 87960930242560) node57 (nilBranch))))

private theorem node60 : Impossible catalogue 752849278124191744 6 := by
  exact branch (pivot := 34) (by decide) pivot34
    (consBranch (m := 75058848464896) node59 (consBranch (m := 13245679140864) node56 (nilBranch)))

private theorem node61 : Impossible catalogue 753130753100902400 6 := by
  exact packing (points := {12, 33, 34, 47, 48, 54, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node62 : Impossible catalogue 753130753100967936 7 := by
  exact branch (pivot := 16) (by decide) pivot16
    (consBranch (m := 281474976776192) node60 (consBranch (m := 65537) node61 (consBranch (m := 16842752) node61 (nilBranch))))

private theorem node63 : Impossible catalogue 753130753419735040 8 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 805318656) node55 (consBranch (m := 855638016) node62 (nilBranch)))

private theorem node64 : Impossible catalogue 753130753486844928 9 := by
  exact branch (pivot := 10) (by decide) pivot10
    (consBranch (m := 74766790706176) node54 (consBranch (m := 67109888) node63 (nilBranch)))

private theorem node65 : Impossible catalogue 753130753486845440 10 := by
  exact branch (pivot := 9) (by decide) pivot9
    (consBranch (m := 570434048) node53 (consBranch (m := 514) node64 (nilBranch)))

private theorem node66 : Impossible catalogue 753130753486845632 11 := by
  exact branch (pivot := 6) (by decide) pivot6
    (consBranch (m := 70643622101056) node31 (consBranch (m := 192) node65 (nilBranch)))

private theorem node67 : Impossible catalogue 753130753486845635 12 := by
  exact branch (pivot := 0) (by decide) pivot0
    (consBranch (m := 65537) node21 (consBranch (m := 3) node66 (nilBranch)))

private theorem node68 : Impossible catalogue 753224211975206595 13 := by
  exact branch (pivot := 40) (by decide) pivot40
    (consBranch (m := 93458488360960) node67 (nilBranch))

private theorem node69 : Impossible catalogue 753224214661658307 14 := by
  exact branch (pivot := 31) (by decide) pivot31
    (consBranch (m := 2694840320) node68 (nilBranch))

private theorem node70 : Impossible catalogue 753224214670571203 15 := by
  exact branch (pivot := 19) (by decide) pivot19
    (consBranch (m := 8912896) node69 (nilBranch))

end PEqualNP.Outside.L_lib_7164

theorem PEqualNP.Outside.L_lib_7164 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3081336515 : Nat) + (175373678 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_7164.exactLower PEqualNP.Outside.L_lib_7164.checkedCatalogue PEqualNP.Outside.L_lib_7164.node70
