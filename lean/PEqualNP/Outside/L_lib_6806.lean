import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6806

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



private def catalogue : List Nat := [15728880, 286326784, 5497558140160, 83887360, 144678138062962688, 9007336695791648, 35321811050528, 9570149210390528, 149533581412352, 168427520, 175921860485120, 41120, 11141120, 186916976721920, 50528256, 206158430256, 3342336, 13194139536384, 201329664, 224300372066304, 16492674416640, 251658240, 1103806595072, 73014444032, 18014398513676288, 19140298416324608, 144117387099111424, 8830452760576, 9223512774343131136]

private theorem catalogue00 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![0, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue01 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![0, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue02 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![0, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue10 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![1, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue11 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![1, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue12 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![1, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue20 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![2, 0, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue21 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![2, 1, c, d, e, f]) = true := by
  decide +kernel

private theorem catalogue22 : ∀ c d e f : Fin 3,
    catalogueCheck 9396460701183880688 catalogue (cubeMask ![2, 2, c, d, e, f]) = true := by
  decide +kernel

private theorem checkedCatalogue (c : Fin 6 → Fin 3) :
    catalogueCheck 9396460701183880688 catalogue (cubeMask c) = true := by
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

private theorem pivot6 :
    catalogue.filter (fun m => m.testBit 6) = [15728880] := by decide +kernel

private theorem pivot8 :
    catalogue.filter (fun m => m.testBit 8) = [5497558140160, 83887360] := by decide +kernel

private theorem pivot11 :
    catalogue.filter (fun m => m.testBit 11) = [149533581412352, 13194139536384, 201329664] := by decide +kernel

private theorem pivot19 :
    catalogue.filter (fun m => m.testBit 19) = [168427520, 11141120] := by decide +kernel

private theorem pivot26 :
    catalogue.filter (fun m => m.testBit 26) = [83887360, 201329664, 251658240] := by decide +kernel

private theorem pivot28 :
    catalogue.filter (fun m => m.testBit 28) = [286326784] := by decide +kernel

private theorem pivot32 :
    catalogue.filter (fun m => m.testBit 32) = [1103806595072, 73014444032] := by decide +kernel

private theorem pivot35 :
    catalogue.filter (fun m => m.testBit 35) = [8830452760576] := by decide +kernel

private theorem pivot37 :
    catalogue.filter (fun m => m.testBit 37) = [9007336695791648, 35321811050528, 206158430256] := by decide +kernel

private theorem pivot40 :
    catalogue.filter (fun m => m.testBit 40) = [5497558140160, 16492674416640, 1103806595072] := by decide +kernel

private theorem pivot46 :
    catalogue.filter (fun m => m.testBit 46) = [224300372066304] := by decide +kernel

private theorem pivot49 :
    catalogue.filter (fun m => m.testBit 49) = [144678138062962688, 9570149210390528] := by decide +kernel

private theorem pivot50 :
    catalogue.filter (fun m => m.testBit 50) = [19140298416324608] := by decide +kernel

private theorem pivot63 :
    catalogue.filter (fun m => m.testBit 63) = [9223512774343131136] := by decide +kernel

private theorem node0 : Impossible catalogue 9044720089079808 2 := by
  exact packing (points := {13, 41, 53}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node1 : Impossible catalogue 144117387099144192 1 := by
  exact packing (points := {15, 41}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node2 : Impossible catalogue 144152571471241216 1 := by
  exact packing (points := {13, 41}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3 : Impossible catalogue 144152708910194688 2 := by
  exact branch (pivot := 37) (by decide) pivot37
    (consBranch (m := 9007336695791648) node2 (consBranch (m := 35321811050528) node1 (consBranch (m := 206158430256) node2 (nilBranch))))

private theorem node4 : Impossible catalogue 153722858118356992 3 := by
  exact branch (pivot := 49) (by decide) pivot49
    (consBranch (m := 144678138062962688) node0 (consBranch (m := 9570149210390528) node3 (nilBranch)))

private theorem node5 : Impossible catalogue 153722926837833728 3 := by
  exact packing (points := {13, 36, 41, 49}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node6 : Impossible catalogue 153722931132801024 4 := by
  exact branch (pivot := 32) (by decide) pivot32
    (consBranch (m := 1103806595072) node5 (consBranch (m := 73014444032) node4 (nilBranch)))

private theorem node7 : Impossible catalogue 153722931132803072 4 := by
  exact packing (points := {11, 13, 32, 41, 49}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node8 : Impossible catalogue 153722931199911936 5 := by
  exact branch (pivot := 26) (by decide) pivot26
    (consBranch (m := 83887360) node7 (consBranch (m := 201329664) node6 (consBranch (m := 251658240) node7 (nilBranch))))

private theorem node9 : Impossible catalogue 153722931367684096 5 := by
  exact packing (points := {11, 13, 25, 32, 41, 53}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node10 : Impossible catalogue 153722931368339456 6 := by
  exact branch (pivot := 19) (by decide) pivot19
    (consBranch (m := 168427520) node8 (consBranch (m := 11141120) node9 (nilBranch)))

private theorem node11 : Impossible catalogue 153722926837800960 3 := by
  exact packing (points := {13, 36, 41, 49}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node12 : Impossible catalogue 9042521065791488 1 := by
  exact packing (points := {13, 53}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node13 : Impossible catalogue 144150509886906368 1 := by
  exact packing (points := {13, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node14 : Impossible catalogue 153720659095068672 2 := by
  exact branch (pivot := 49) (by decide) pivot49
    (consBranch (m := 144678138062962688) node12 (consBranch (m := 9570149210390528) node13 (nilBranch)))

private theorem node15 : Impossible catalogue 153722858118324224 2 := by
  exact packing (points := {13, 41, 49}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node16 : Impossible catalogue 153723957629952000 3 := by
  exact branch (pivot := 40) (by decide) pivot40
    (consBranch (m := 5497558140160) node15 (consBranch (m := 16492674416640) node14 (consBranch (m := 1103806595072) node15 (nilBranch))))

private theorem node17 : Impossible catalogue 153724030644396032 4 := by
  exact branch (pivot := 32) (by decide) pivot32
    (consBranch (m := 1103806595072) node11 (consBranch (m := 73014444032) node16 (nilBranch)))

private theorem node18 : Impossible catalogue 9042521065824256 1 := by
  exact packing (points := {13, 53}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node19 : Impossible catalogue 144150509886939136 1 := by
  exact packing (points := {13, 57}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node20 : Impossible catalogue 153720659095101440 2 := by
  exact branch (pivot := 49) (by decide) pivot49
    (consBranch (m := 144678138062962688) node18 (consBranch (m := 9570149210390528) node19 (nilBranch)))

private theorem node21 : Impossible catalogue 153722858118356992 2 := by
  exact packing (points := {13, 41, 49}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node22 : Impossible catalogue 153723957629984768 3 := by
  exact branch (pivot := 40) (by decide) pivot40
    (consBranch (m := 5497558140160) node21 (consBranch (m := 16492674416640) node20 (consBranch (m := 1103806595072) node21 (nilBranch))))

private theorem node23 : Impossible catalogue 153724030644428800 4 := by
  exact branch (pivot := 32) (by decide) pivot32
    (consBranch (m := 1103806595072) node5 (consBranch (m := 73014444032) node22 (nilBranch)))

private theorem node24 : Impossible catalogue 153724030644430848 5 := by
  exact branch (pivot := 11) (by decide) pivot11
    (consBranch (m := 149533581412352) node17 (consBranch (m := 13194139536384) node23 (consBranch (m := 201329664) node23 (nilBranch))))

private theorem node25 : Impossible catalogue 153724030812203008 5 := by
  exact packing (points := {11, 13, 25, 32, 41, 53}) (by decide) (by decide +kernel) (by decide +kernel)

private theorem node26 : Impossible catalogue 153724030812858368 6 := by
  exact branch (pivot := 19) (by decide) pivot19
    (consBranch (m := 168427520) node24 (consBranch (m := 11141120) node25 (nilBranch)))

private theorem node27 : Impossible catalogue 153724030879968512 7 := by
  exact branch (pivot := 8) (by decide) pivot8
    (consBranch (m := 5497558140160) node10 (consBranch (m := 83887360) node26 (nilBranch)))

private theorem node28 : Impossible catalogue 9377096067734744320 8 := by
  exact branch (pivot := 63) (by decide) pivot63
    (consBranch (m := 9223512774343131136) node27 (nilBranch))

private theorem node29 : Impossible catalogue 9396236366151068928 9 := by
  exact branch (pivot := 50) (by decide) pivot50
    (consBranch (m := 19140298416324608) node28 (nilBranch))

private theorem node30 : Impossible catalogue 9396451870430113024 10 := by
  exact branch (pivot := 46) (by decide) pivot46
    (consBranch (m := 224300372066304) node29 (nilBranch))

private theorem node31 : Impossible catalogue 9396460700882873600 11 := by
  exact branch (pivot := 35) (by decide) pivot35
    (consBranch (m := 8830452760576) node30 (nilBranch))

private theorem node32 : Impossible catalogue 9396460701168151808 12 := by
  exact branch (pivot := 28) (by decide) pivot28
    (consBranch (m := 286326784) node31 (nilBranch))

private theorem node33 : Impossible catalogue 9396460701183880688 13 := by
  exact branch (pivot := 6) (by decide) pivot6
    (consBranch (m := 15728880) node32 (nilBranch))

end PEqualNP.Outside.L_lib_6806

theorem PEqualNP.Outside.L_lib_6806 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((536587760 : Nat) + (2187783993 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_6806.exactLower PEqualNP.Outside.L_lib_6806.checkedCatalogue PEqualNP.Outside.L_lib_6806.node33
