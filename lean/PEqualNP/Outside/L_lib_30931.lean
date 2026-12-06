import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30931

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 19], [7, 8], [8, 20], [9, 21], [22, 23], [24, 25], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [8, 9], [9, 10], [0, 10, 23], [0, 10], [0, 1, 25], [0, 1]]

def dom0 : List Nat := [67106812, 67104761, 67084283, 67076071, 66912239, 66584479, 67108415, 66059903, 65010943, 54525439, 16776191, 67106809, 67104755, 16408, 67092455, 67076047, 393312, 262240, 66846623, 66584383, 66059519, 65010175, 8389633, 58719230, 33554435, 33554428]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 26, ∃ w < 26, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 26) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 26).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 26) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 26 ∧ s.testBit y = true}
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 18949462, 48159401, 0, 0), (0, 35726678, 31382185, 0, 0), (0, 19014998, 48093865, 0, 0), (0, 18949462, 48157353, 0, 0), (0, 35726678, 31380137, 0, 0), (0, 19014998, 48091817, 0, 0), (0, 5810861, 61298002, 0, 0), (0, 10005165, 57103698, 0, 0), (0, 5810861, 61293906, 0, 0), (0, 10005165, 57099602, 0, 0), (0, 31532885, 35575978, 0, 0), (0, 48310101, 18798762, 0, 0), (0, 4270933, 62837930, 0, 0), (0, 8465237, 58643626, 0, 0), (0, 31598421, 35510442, 0, 0), (0, 52503895, 14602920, 0, 0), (0, 18949461, 48159402, 0, 0), (0, 35726677, 31382186, 0, 0), (0, 14754644, 52354219, 0, 0), (0, 1122516, 65986347, 0, 0), (0, 1188052, 65920811, 0, 0), (0, 1122516, 65462059, 0, 0), (0, 1188052, 65396523, 0, 0), (0, 52569431, 14537384, 0, 0), (0, 1122548, 65068811, 0, 0), (0, 5319349, 61789514, 0, 0), (0, 30517199, 933936, 0, 0), (0, 30517199, 409648, 0, 0), (0, 5843509, 61265354, 0, 0), (0, 5384885, 61723978, 0, 0), (0, 5286413, 61822450, 0, 0), (0, 5286413, 61818354, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5284367, 61818352, 0, 0), (0, 9478671, 57624048, 0, 0), (0, 35726676, 31382187, 0, 0), (0, 52505940, 14602923, 0, 0), (0, 1122548, 65036043, 0, 0), (0, 5319349, 61756746, 0, 0), (0, 5317295, 61785424, 0, 0), (0, 5843509, 61232586, 0, 0), (0, 5384885, 61691210, 0, 0), (0, 5253805, 61855058, 0, 0), (0, 5253805, 61850962, 0, 0), (0, 5251759, 11519312, 0, 0), (0, 9446063, 7325008, 0, 0), (0, 5775919, 10995152, 0, 0), (0, 5284367, 11486704, 0, 0), (0, 2172244, 64936619, 0, 0), (0, 2174292, 64934571, 0, 0), (0, 52503895, 2020008, 0, 0), (0, 18949461, 35576490, 0, 0), (0, 35726677, 18799274, 0, 0), (0, 52569431, 1954472, 0, 0), (0, 13645487, 3129680, 0, 0), (0, 14169647, 2605520, 0, 0), (0, 13678095, 3097072, 0, 0), (0, 2171220, 64937643, 0, 0), (0, 2173271, 64935592, 0, 0), (0, 10559828, 56549035, 0, 0), (0, 6367575, 60741288, 0, 0), (0, 18950487, 48158376, 0, 0), (0, 35727701, 31381162, 0, 0), (0, 13645487, 1032528, 0, 0), (0, 14169647, 508368, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13678095, 999920, 0, 0), (0, 74068, 67034795, 0, 0), (0, 76119, 67032744, 0, 0), (0, 4270423, 62838440, 0, 0), (0, 8464727, 58644136, 0, 0), (0, 16853335, 50255528, 0, 0), (0, 33630549, 33478314, 0, 0), (0, 5257135, 1032272, 0, 0), (0, 5289743, 999536, 0, 0), (0, 73812, 67035051, 0, 0), (0, 75863, 67033000, 0, 0), (0, 1122388, 65986475, 0, 0), (0, 62991959, 4116904, 0, 0), (0, 6367829, 60741034, 0, 0), (0, 5781295, 508112, 0, 0), (0, 65584815, 1524048, 0, 0), (0, 5289743, 999664, 0, 0), (0, 18949973, 34527402, 0, 0), (0, 35727189, 17750186, 0, 0), (0, 4270933, 61789354, 0, 0), (0, 4268791, 3199240, 0, 0), (0, 40972, 67063793, 0, 0), (0, 40972, 67067891, 0, 0), (0, 40972, 67061745, 0, 0), (0, 40972, 16729072, 0, 0), (0, 40972, 2048240, 0, 0), (0, 4268757, 62840106, 0, 0), (0, 40972, 4145648, 0, 0), (0, 1056940, 66047827, 0, 0), (0, 40972, 67063795, 0, 0), (0, 8463188, 57597099, 0, 0), (0, 598068, 66478027, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8463060, 58121515, 0, 0), (0, 8397484, 58705232, 0, 0), (0, 1056940, 66045776, 0, 0), (0, 1056940, 3130192, 0, 0), (0, 8397484, 8373584, 0, 0), (0, 1056940, 15714128, 0, 0), (0, 13999, 507920, 0, 0), (0, 335892, 66772971, 0, 0), (0, 466965, 66641898, 0, 0), (0, 469015, 66639848, 0, 0), (0, 991252, 66117611, 0, 0), (0, 1515540, 65593323, 0, 0), (0, 8855572, 58253291, 0, 0), (0, 29828757, 37280106, 0, 0), (0, 30877589, 36231274, 0, 0), (0, 32974741, 34134122, 0, 0), (0, 34021397, 33087466, 0, 0), (0, 8212, 67100651, 0, 0), (0, 13999, 49168, 0, 0), (0, 8213, 67100650, 0, 0), (0, 10263, 67098600, 0, 0), (0, 532500, 66576363, 0, 0), (0, 1056788, 66052075, 0, 0), (0, 8396820, 58712043, 0, 0), (0, 29370005, 37738858, 0, 0), (0, 30418837, 36690026, 0, 0), (0, 32515989, 34592874, 0, 0), (0, 33562645, 33546218, 0, 0), (0, 6, 67108857, 0, 0), (0, 2052, 67106811, 0, 0), (0, 4100, 67104763, 0, 0), (0, 7, 67108856, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5802669, 61306194, 0, 0), (0, 61277526, 5831337, 0, 0), (2, 2, 5802669, 128, 129), (2, 2, 7, 127, 130), (2, 2, 4100, 126, 131), (2, 2, 2052, 125, 132), (2, 2, 6, 124, 133), (2, 4, 33562645, 123, 134), (2, 4, 32515989, 122, 135), (2, 4, 30418837, 121, 136), (2, 4, 29370005, 120, 137), (2, 4, 8396820, 119, 138), (2, 4, 1056788, 118, 139), (2, 4, 532500, 117, 140), (2, 4, 10263, 116, 141), (2, 4, 8213, 115, 142), (2, 4, 49168, 114, 143), (2, 4, 8212, 113, 144), (2, 18, 34021397, 112, 145), (2, 18, 32974741, 111, 146), (2, 18, 30877589, 110, 147), (2, 18, 29828757, 109, 148), (2, 18, 8855572, 108, 149), (2, 18, 1515540, 107, 150), (2, 18, 991252, 106, 151), (2, 18, 469015, 105, 152), (2, 18, 466965, 104, 153), (2, 18, 335892, 103, 154), (2, 18, 507920, 102, 155), (2, 10, 15714128, 101, 156), (2, 10, 8373584, 100, 157), (2, 9, 3130192, 99, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 25, 66045776, 98, 159), (2, 25, 58705232, 97, 160), (2, 5, 58121515, 96, 161), (2, 3, 66478027, 95, 162), (2, 7, 57597099, 94, 163), (2, 1, 67063795, 93, 164), (2, 1, 66047827, 92, 165), (2, 21, 4145648, 91, 166), (2, 19, 62840106, 90, 167), (2, 20, 2048240, 89, 168), (2, 23, 16729072, 88, 169), (2, 0, 67061745, 87, 170), (2, 12, 67067891, 86, 171), (2, 11, 67063793, 85, 172), (2, 15, 3199240, 84, 173), (2, 7, 61789354, 83, 174), (2, 7, 17750186, 82, 175), (2, 7, 34527402, 81, 176), (2, 7, 999664, 80, 177), (2, 8, 1524048, 79, 178), (2, 7, 508112, 78, 179), (2, 6, 6367829, 77, 180), (2, 6, 62991959, 76, 181), (2, 6, 1122388, 75, 182), (2, 6, 75863, 74, 183), (2, 6, 73812, 73, 184), (2, 6, 999536, 72, 185), (2, 6, 1032272, 71, 186), (2, 8, 33630549, 70, 187), (2, 8, 16853335, 69, 188), (2, 8, 8464727, 68, 189), (2, 8, 4270423, 67, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 76119, 66, 191), (2, 8, 74068, 65, 192), (2, 8, 999920, 64, 193), (2, 8, 508368, 63, 194), (2, 8, 1032528, 62, 195), (2, 21, 35727701, 61, 196), (2, 21, 18950487, 60, 197), (2, 21, 6367575, 59, 198), (2, 21, 10559828, 58, 199), (2, 21, 2173271, 57, 200), (2, 21, 2171220, 56, 201), (2, 21, 3097072, 55, 202), (2, 21, 2605520, 54, 203), (2, 21, 3129680, 53, 204), (2, 9, 1954472, 52, 205), (2, 9, 18799274, 51, 206), (2, 9, 35576490, 50, 207), (2, 9, 2020008, 49, 208), (2, 10, 2174292, 48, 209), (2, 10, 2172244, 47, 210), (2, 10, 11486704, 46, 211), (2, 10, 10995152, 45, 212), (2, 10, 7325008, 44, 213), (2, 10, 11519312, 43, 214), (2, 1, 61850962, 42, 215), (2, 12, 61855058, 41, 216), (2, 3, 61691210, 40, 217), (2, 3, 61232586, 39, 218), (2, 25, 61785424, 38, 219), (2, 3, 61756746, 37, 220), (2, 3, 65036043, 36, 221), (2, 25, 52505940, 35, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 25, 35726676, 34, 223), (2, 25, 57624048, 33, 224), (2, 25, 61818352, 32, 225), (2, 1, 61818354, 31, 226), (2, 12, 61822450, 30, 227), (2, 15, 61723978, 29, 228), (2, 15, 61265354, 28, 229), (2, 5, 409648, 27, 230), (2, 19, 933936, 26, 231), (2, 15, 61789514, 25, 232), (2, 15, 65068811, 24, 233), (2, 23, 14537384, 23, 234), (2, 5, 65396523, 22, 235), (2, 5, 65462059, 21, 236), (2, 19, 65920811, 20, 237), (2, 19, 65986347, 19, 238), (2, 20, 52354219, 18, 239), (2, 23, 31382186, 17, 240), (2, 23, 48159402, 16, 241), (2, 23, 14602920, 15, 242), (2, 20, 35510442, 14, 243), (2, 20, 58643626, 13, 244), (2, 20, 62837930, 12, 245), (2, 20, 18798762, 11, 246), (2, 20, 35575978, 10, 247), (2, 1, 57099602, 9, 248), (2, 1, 61293906, 8, 249), (2, 12, 57103698, 7, 250), (2, 12, 61298002, 6, 251), (2, 0, 48091817, 5, 252), (2, 0, 31380137, 4, 253), (2, 0, 48157353, 3, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 48093865, 2, 255), (2, 11, 31382185, 1, 256), (2, 11, 48159401, 0, 257)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 26) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 26) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 26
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 26) (hI : Inv m d)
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
    (List.range 26).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 26).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 26).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 26) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 26, (∀ w ∈ m x, w < 26 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 131 258 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 131 258 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30931

theorem PEqualNP.Outside.L_lib_30931 : let N : List (List ℕ) := [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 19], [7, 8], [8, 20], [9, 21], [22, 23], [24, 25], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [8, 9], [9, 10], [0, 10, 23], [0, 10], [0, 1, 25], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30931.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
