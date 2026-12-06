import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31133

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[13, 14], [15, 16], [3, 17], [4, 18], [5, 6], [19, 20, 21], [22, 23, 24, 25, 26], [8, 27], [9, 28], [10, 29], [11, 30], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 4], [4, 5], [6, 7, 20, 21], [6, 7, 21], [6, 7], [7, 8, 23, 24, 25, 26], [7, 8, 24, 25, 26], [7, 8, 25, 26], [7, 8, 26], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12]]

def dom0 : List Nat := [2147459070, 2147385341, 2147352563, 2147221479, 2147483535, 3670016, 130023424, 2013265535, 1879047423, 1610611199, 1073738751, 2147477502, 2147479548, 16390, 2147467257, 65548, 2147418099, 2147352551, 2147221455, 3145920, 2097344, 2145386303, 125829504, 117440896, 100663680, 67109248, 2080374399, 2013265151, 1879046655, 1610609663, 1073735679]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 22 ∧ q 0 = 27 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 31, ∃ w < 31, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 31) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 31).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 22 && b.testBit 27 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 31) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 31 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 31 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 22 < 31) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 27 < 31) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1350341930, 797141717, 0, 0), (0, 1350350122, 797133525, 0, 0), (0, 1350358314, 797125333, 0, 0), (0, 1350407466, 797076181, 0, 0), (0, 1358730538, 788753109, 0, 0), (0, 1367119146, 780364501, 0, 0), (0, 1383896362, 763587285, 0, 0), (0, 1417450794, 730032853, 0, 0), (0, 1472501194, 674982453, 0, 0), (0, 1472509386, 674974261, 0, 0), (0, 1472517578, 674966069, 0, 0), (0, 1472566730, 674916917, 0, 0), (0, 1473025482, 674458165, 0, 0), (0, 1473549770, 673933877, 0, 0), (0, 1348769098, 798714549, 0, 0), (0, 1472239050, 675244597, 0, 0), (0, 1472247242, 675236405, 0, 0), (0, 1472255434, 675228213, 0, 0), (0, 1472304586, 675179061, 0, 0), (0, 1472763338, 674720309, 0, 0), (0, 1473287626, 674196021, 0, 0), (0, 1348506954, 798976693, 0, 0), (0, 1472271810, 675211837, 0, 0), (0, 1472304578, 675179069, 0, 0), (0, 1472312770, 675170877, 0, 0), (0, 1472320962, 675162685, 0, 0), (0, 1472828866, 674654781, 0, 0), (0, 1473353154, 674130493, 0, 0), (0, 1475974642, 671509005, 0, 0), (0, 1346606418, 800877229, 0, 0), (0, 1346737490, 800746157, 0, 0), (0, 1472206274, 675277373, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1472214466, 675269181, 0, 0), (0, 1472222658, 675260989, 0, 0), (0, 1472730562, 674753085, 0, 0), (0, 1473254850, 674228797, 0, 0), (0, 1475876338, 671607309, 0, 0), (0, 1346508114, 800975533, 0, 0), (0, 1346639186, 800844461, 0, 0), (0, 1472206272, 675277375, 0, 0), (0, 1472730560, 674753087, 0, 0), (0, 1473254848, 674228799, 0, 0), (0, 1475876336, 671607311, 0, 0), (0, 1476269564, 671214083, 0, 0), (0, 1476277756, 671205891, 0, 0), (0, 1476285948, 671197699, 0, 0), (0, 1476302332, 671181315, 0, 0), (0, 1346573652, 800909995, 0, 0), (0, 1350342058, 671312405, 0, 0), (0, 1347196330, 674458133, 0, 0), (0, 1347720618, 673933845, 0, 0), (0, 1350374826, 671279637, 0, 0), (0, 1350341994, 797141653, 0, 0), (0, 4255583, 263979168, 0, 0), (0, 1346699039, 263717088, 0, 0), (0, 4386647, 264044712, 0, 0), (0, 4419415, 264011944, 0, 0), (0, 4337493, 1337839786, 0, 0), (0, 4345685, 1337831594, 0, 0), (0, 935553877, 1211929770, 0, 0), (0, 667118421, 1480365226, 0, 0), (0, 1472202176, 675281471, 0, 0), (0, 1472726464, 674757183, 0, 0), (0, 1473250752, 674232895, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1475872240, 671611407, 0, 0), (0, 1476388351, 671095296, 0, 0), (0, 398460352, 1749023295, 0, 0), (0, 398984640, 1748499007, 0, 0), (0, 399508928, 1747974719, 0, 0), (0, 402130416, 1745353231, 0, 0), (0, 402646527, 1744837120, 0, 0), (0, 1346672026, 671312389, 0, 0), (0, 1346409946, 671574533, 0, 0), (0, 1346704794, 671279621, 0, 0), (0, 1346671898, 800811749, 0, 0), (0, 1346567943, 264044792, 0, 0), (0, 1346672026, 671181317, 0, 0), (0, 1346704794, 671148549, 0, 0), (0, 1346671898, 800680677, 0, 0), (0, 1346409818, 800942757, 0, 0), (0, 1346436951, 264175784, 0, 0), (0, 398459328, 1749024319, 0, 0), (0, 398983616, 1748500031, 0, 0), (0, 399507904, 1747975743, 0, 0), (0, 402129392, 1745354255, 0, 0), (0, 402645503, 1744838144, 0, 0), (0, 402651647, 1744832000, 0, 0), (0, 809642325, 1337841322, 0, 0), (0, 1346513237, 800970410, 0, 0), (0, 1346737566, 671115777, 0, 0), (0, 1346672030, 671181313, 0, 0), (0, 1346737438, 800615137, 0, 0), (0, 1346475358, 800877217, 0, 0), (0, 1346409814, 801073833, 0, 0), (0, 1346540806, 800942841, 0, 0), (0, 1346442582, 801041065, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1346404097, 264208638, 0, 0), (0, 1346737566, 671091201, 0, 0), (0, 1346672030, 671156737, 0, 0), (0, 1346737438, 800590561, 0, 0), (0, 1346475358, 800852641, 0, 0), (0, 1346409814, 801049257, 0, 0), (0, 1346540806, 800918265, 0, 0), (0, 1346442582, 801016489, 0, 0), (0, 1346672031, 671091200, 0, 0), (0, 1346671903, 800590560, 0, 0), (0, 1346409815, 801049256, 0, 0), (0, 1346540807, 800918264, 0, 0), (0, 1346442583, 801016488, 0, 0), (0, 1346393345, 801090302, 0, 0), (0, 1346522964, 264089771, 0, 0), (0, 1346516309, 800967338, 0, 0), (0, 1346375040, 671089152, 0, 0), (0, 272690655, 1744830976, 0, 0), (0, 1346374912, 801108735, 0, 0), (0, 809501440, 1337982207, 0, 0), (0, 4194432, 2143289215, 0, 0), (0, 4194496, 2143289151, 0, 0), (0, 4718720, 2142764927, 0, 0), (0, 5243008, 2142240639, 0, 0), (0, 6291584, 2141192063, 0, 0), (0, 12583040, 2134900607, 0, 0), (0, 20971648, 2126511999, 0, 0), (0, 37748864, 2109734783, 0, 0), (0, 71303296, 2076180351, 0, 0), (0, 8380671, 2139102976, 0, 0), (0, 1619001087, 528482560, 0, 0), (0, 1350341802, 797141845, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 1619001087, 126, 127), (2, 7, 8380671, 125, 128), (2, 7, 71303296, 124, 129), (2, 7, 37748864, 123, 130), (2, 7, 20971648, 122, 131), (2, 7, 12583040, 121, 132), (2, 7, 6291584, 120, 133), (2, 7, 5243008, 119, 134), (2, 7, 4718720, 118, 135), (2, 7, 4194496, 117, 136), (2, 7, 4194432, 116, 137), (2, 27, 1337982207, 115, 138), (2, 29, 801108735, 114, 139), (2, 29, 1744830976, 113, 140), (2, 29, 671089152, 112, 141), (2, 11, 800967338, 111, 142), (2, 27, 264089771, 110, 143), (2, 11, 801090302, 109, 144), (2, 11, 801016488, 108, 145), (2, 11, 800918264, 107, 146), (2, 11, 801049256, 106, 147), (2, 11, 800590560, 105, 148), (2, 11, 671091200, 104, 149), (2, 0, 801016489, 103, 150), (2, 0, 800918265, 102, 151), (2, 0, 801049257, 101, 152), (2, 0, 800852641, 100, 153), (2, 0, 800590561, 99, 154), (2, 0, 671156737, 98, 155), (2, 0, 671091201, 97, 156), (2, 27, 264208638, 96, 157), (2, 14, 801041065, 95, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 800942841, 94, 159), (2, 14, 801073833, 93, 160), (2, 14, 800877217, 92, 161), (2, 14, 800615137, 91, 162), (2, 14, 671181313, 90, 163), (2, 14, 671115777, 89, 164), (2, 28, 1346513237, 88, 165), (2, 28, 809642325, 87, 166), (2, 28, 402651647, 86, 167), (2, 28, 402645503, 85, 168), (2, 28, 402129392, 84, 169), (2, 28, 399507904, 83, 170), (2, 28, 398983616, 82, 171), (2, 28, 398459328, 81, 172), (2, 27, 264175784, 80, 173), (2, 2, 800942757, 79, 174), (2, 2, 800680677, 78, 175), (2, 2, 671148549, 77, 176), (2, 2, 671181317, 76, 177), (2, 27, 264044792, 75, 178), (2, 17, 800811749, 74, 179), (2, 17, 671279621, 73, 180), (2, 17, 671574533, 72, 181), (2, 17, 671312389, 71, 182), (2, 10, 402646527, 70, 183), (2, 10, 402130416, 69, 184), (2, 10, 399508928, 68, 185), (2, 10, 398984640, 67, 186), (2, 10, 398460352, 66, 187), (2, 30, 1476388351, 65, 188), (2, 30, 1475872240, 64, 189), (2, 30, 1473250752, 63, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 30, 1472726464, 62, 191), (2, 30, 1472202176, 61, 192), (2, 27, 1480365226, 60, 193), (2, 27, 1211929770, 59, 194), (2, 27, 1337831594, 58, 195), (2, 27, 1337839786, 57, 196), (2, 27, 264011944, 56, 197), (2, 27, 264044712, 55, 198), (2, 27, 263717088, 54, 199), (2, 27, 263979168, 53, 200), (2, 4, 797141653, 52, 201), (2, 4, 671279637, 51, 202), (2, 4, 673933845, 50, 203), (2, 4, 674458133, 49, 204), (2, 4, 671312405, 48, 205), (2, 12, 1346573652, 47, 206), (2, 12, 1476302332, 46, 207), (2, 12, 1476285948, 45, 208), (2, 12, 1476277756, 44, 209), (2, 12, 1476269564, 43, 210), (2, 12, 1475876336, 42, 211), (2, 12, 1473254848, 41, 212), (2, 12, 1472730560, 40, 213), (2, 12, 1472206272, 39, 214), (2, 1, 1346639186, 38, 215), (2, 1, 1346508114, 37, 216), (2, 1, 1475876338, 36, 217), (2, 1, 1473254850, 35, 218), (2, 1, 1472730562, 34, 219), (2, 1, 1472222658, 33, 220), (2, 1, 1472214466, 32, 221), (2, 1, 1472206274, 31, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 1346737490, 30, 223), (2, 16, 1346606418, 29, 224), (2, 16, 1475974642, 28, 225), (2, 16, 1473353154, 27, 226), (2, 16, 1472828866, 26, 227), (2, 16, 1472320962, 25, 228), (2, 16, 1472312770, 24, 229), (2, 16, 1472304578, 23, 230), (2, 16, 1472271810, 22, 231), (2, 3, 1348506954, 21, 232), (2, 3, 1473287626, 20, 233), (2, 3, 1472763338, 19, 234), (2, 3, 1472304586, 18, 235), (2, 3, 1472255434, 17, 236), (2, 3, 1472247242, 16, 237), (2, 3, 1472239050, 15, 238), (2, 18, 1348769098, 14, 239), (2, 18, 1473549770, 13, 240), (2, 18, 1473025482, 12, 241), (2, 18, 1472566730, 11, 242), (2, 18, 1472517578, 10, 243), (2, 18, 1472509386, 9, 244), (2, 18, 1472501194, 8, 245), (2, 21, 1417450794, 7, 246), (2, 21, 1383896362, 6, 247), (2, 21, 1367119146, 5, 248), (2, 21, 1358730538, 4, 249), (2, 21, 1350407466, 3, 250), (2, 21, 1350358314, 2, 251), (2, 21, 1350350122, 1, 252), (2, 21, 1350341930, 0, 253)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 31) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 31) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 31
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 31) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 31).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 31).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 31).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 31) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 31, (∀ w ∈ m x, w < 31 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 129 254 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 31, (∀ w ∈ m v, w < 31 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 31, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 129 254 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31133

theorem PEqualNP.Outside.L_lib_31133 : let N : List (List ℕ) := [[13, 14], [15, 16], [3, 17], [4, 18], [5, 6], [19, 20, 21], [22, 23, 24, 25, 26], [8, 27], [9, 28], [10, 29], [11, 30], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 4], [4, 5], [6, 7, 20, 21], [6, 7, 21], [6, 7], [7, 8, 23, 24, 25, 26], [7, 8, 24, 25, 26], [7, 8, 25, 26], [7, 8, 26], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12]]
∀ M : List (List ℕ), M.length = 31 →
  (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 22 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31133.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
