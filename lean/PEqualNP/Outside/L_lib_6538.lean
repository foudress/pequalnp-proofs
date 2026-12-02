import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6538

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



private def catalogue : List Nat := [3311419785987, 4369, 1125917086973956, 75058848464896, 21474836485, 5519032975360, 33686018, 10995116280320, 2570, 50332416, 211930866253824, 224300372066304, 15, 16492674416640, 67371008, 70368744194048, 4611756387171565568, 83886080, 20480, 9007336693694464, 146028888064, 576469548396445696, 687194767360, 13510798882111488, 2147483648]

private theorem catalogue00 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![0, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue01 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![0, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue02 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![0, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue10 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![1, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue11 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![1, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue12 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![1, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue20 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![2, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue21 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![2, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue22 : ∀ c d e f : Fin 3,
    catalogueCheck 5203012062829501215 catalogue (cubeMask ![2, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem checkedCatalogue (c : Fin 6 → Fin 3) :
    catalogueCheck 5203012062829501215 catalogue (cubeMask c) = true := by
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

private theorem pivot3 :
    catalogue.filter (fun m => m.testBit 3) = [2570, 15] := by decide +kernel

private theorem pivot4 :
    catalogue.filter (fun m => m.testBit 4) = [4369] := by decide +kernel

private theorem pivot14 :
    catalogue.filter (fun m => m.testBit 14) = [70368744194048, 20480] := by decide +kernel

private theorem pivot17 :
    catalogue.filter (fun m => m.testBit 17) = [33686018] := by decide +kernel

private theorem pivot24 :
    catalogue.filter (fun m => m.testBit 24) = [50332416, 83886080] := by decide +kernel

private theorem pivot31 :
    catalogue.filter (fun m => m.testBit 31) = [2147483648] := by decide +kernel

private theorem pivot32 :
    catalogue.filter (fun m => m.testBit 32) = [3311419785987, 21474836485, 5519032975360] := by decide +kernel

private theorem pivot33 :
    catalogue.filter (fun m => m.testBit 33) = [3311419785987, 146028888064] := by decide +kernel

private theorem pivot37 :
    catalogue.filter (fun m => m.testBit 37) = [9007336693694464, 146028888064, 687194767360] := by decide +kernel

private theorem pivot38 :
    catalogue.filter (fun m => m.testBit 38) = [75058848464896, 211930866253824] := by decide +kernel

private theorem pivot50 :
    catalogue.filter (fun m => m.testBit 50) = [1125917086973956] := by decide +kernel

private theorem pivot52 :
    catalogue.filter (fun m => m.testBit 52) = [13510798882111488] := by decide +kernel

private theorem pivot59 :
    catalogue.filter (fun m => m.testBit 59) = [576469548396445696] := by decide +kernel

private theorem pivot62 :
    catalogue.filter (fun m => m.testBit 62) = [4611756387171565568] := by decide +kernel

private theorem node0 : Impossible catalogue 140737488355328 0 := by
  exact packing (points := {47}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node1 : Impossible catalogue 4398046511104 0 := by
  exact packing (points := {42}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node2 : Impossible catalogue 145410412773376 1 := by
  exact branch (pivot := 38) (by decide) pivot38
    (consBranch (m := 75058848464896) node0 (consBranch (m := 211930866253824) node1 (nilBranch)))

private theorem node3 : Impossible catalogue 141287244169216 0 := by
  exact packing (points := {39}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node4 : Impossible catalogue 145960168587264 1 := by
  exact branch (pivot := 38) (by decide) pivot38
    (consBranch (m := 75058848464896) node3 (consBranch (m := 211930866253824) node1 (nilBranch)))

private theorem node5 : Impossible catalogue 146097607540736 2 := by
  exact branch (pivot := 37) (by decide) pivot37
    (consBranch (m := 9007336693694464) node4 (consBranch (m := 146028888064) node4 (consBranch (m := 687194767360) node2 (nilBranch))))

private theorem node6 : Impossible catalogue 2199023255552 0 := by
  exact packing (points := {41}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node7 : Impossible catalogue 7696581394432 0 := by
  exact packing (points := {40}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node8 : Impossible catalogue 7700876361728 1 := by
  exact branch (pivot := 32) (by decide) pivot32
    (consBranch (m := 3311419785987) node1 (consBranch (m := 21474836485) node7 (consBranch (m := 5519032975360) node6 (nilBranch))))

private theorem node9 : Impossible catalogue 144590074019840 1 := by
  exact packing (points := {32, 39}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node10 : Impossible catalogue 149262998437888 2 := by
  exact branch (pivot := 38) (by decide) pivot38
    (consBranch (m := 75058848464896) node9 (consBranch (m := 211930866253824) node8 (nilBranch)))

private theorem node11 : Impossible catalogue 149409027325952 3 := by
  exact branch (pivot := 33) (by decide) pivot33
    (consBranch (m := 3311419785987) node5 (consBranch (m := 146028888064) node10 (nilBranch)))

private theorem node12 : Impossible catalogue 149409094434816 3 := by
  exact packing (points := {26, 32, 37, 38}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node13 : Impossible catalogue 149409111212032 4 := by
  exact branch (pivot := 24) (by decide) pivot24
    (consBranch (m := 50332416) node12 (consBranch (m := 83886080) node11 (nilBranch)))

private theorem node14 : Impossible catalogue 149409111214080 4 := by
  exact packing (points := {11, 24, 32, 37, 38}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node15 : Impossible catalogue 149409111214088 5 := by
  exact branch (pivot := 3) (by decide) pivot3
    (consBranch (m := 2570) node13 (consBranch (m := 15) node14 (nilBranch)))

private theorem node16 : Impossible catalogue 149409111230472 6 := by
  exact branch (pivot := 14) (by decide) pivot14
    (consBranch (m := 70368744194048) node15 (consBranch (m := 20480) node15 (nilBranch)))

private theorem node17 : Impossible catalogue 4611905796282796040 7 := by
  exact branch (pivot := 62) (by decide) pivot62
    (consBranch (m := 4611756387171565568) node16 (nilBranch))

private theorem node18 : Impossible catalogue 5188375344679241736 8 := by
  exact branch (pivot := 59) (by decide) pivot59
    (consBranch (m := 576469548396445696) node17 (nilBranch))

private theorem node19 : Impossible catalogue 5201886143561353224 9 := by
  exact branch (pivot := 52) (by decide) pivot52
    (consBranch (m := 13510798882111488) node18 (nilBranch))

private theorem node20 : Impossible catalogue 5203012060648327180 10 := by
  exact branch (pivot := 50) (by decide) pivot50
    (consBranch (m := 1125917086973956) node19 (nilBranch))

private theorem node21 : Impossible catalogue 5203012062795810828 11 := by
  exact branch (pivot := 31) (by decide) pivot31
    (consBranch (m := 2147483648) node20 (nilBranch))

private theorem node22 : Impossible catalogue 5203012062829496846 12 := by
  exact branch (pivot := 17) (by decide) pivot17
    (consBranch (m := 33686018) node21 (nilBranch))

private theorem node23 : Impossible catalogue 5203012062829501215 13 := by
  exact branch (pivot := 4) (by decide) pivot4
    (consBranch (m := 4369) node22 (nilBranch))

end PEqualNP.Outside.L_lib_6538

theorem PEqualNP.Outside.L_lib_6538 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2265340703 : Nat) + (1211420647 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_6538.exactLower PEqualNP.Outside.L_lib_6538.checkedCatalogue PEqualNP.Outside.L_lib_6538.node23
