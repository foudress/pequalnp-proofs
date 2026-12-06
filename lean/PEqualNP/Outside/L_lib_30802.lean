import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30802

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[13, 14], [2, 15], [3, 4], [16, 17], [5, 18], [19, 20], [7, 21], [8, 22], [9, 10], [10, 23], [11, 24], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3], [4, 5, 17], [4, 5], [5, 6], [6, 7, 20], [6, 7], [7, 8], [8, 9], [10, 11], [11, 12]]

def dom0 : List Nat := [33529854, 33521657, 33554403, 33357815, 33292239, 31981535, 31457087, 29359743, 33552639, 25164287, 16774143, 33548286, 33550332, 16390, 33538041, 33521651, 131120, 33423311, 33292191, 1048768, 32505663, 31456895, 29359359, 25162751, 16771071]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 25) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 25 ∧ s.testBit y = true}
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13191849, 20362582, 0, 0), (0, 13200041, 20354390, 0, 0), (0, 13232809, 20321622, 0, 0), (0, 13331113, 20223318, 0, 0), (0, 14248617, 19305814, 0, 0), (0, 13314749, 20239682, 0, 0), (0, 13322941, 20231490, 0, 0), (0, 13839037, 19715394, 0, 0), (0, 13183661, 20370770, 0, 0), (0, 13249197, 20305234, 0, 0), (0, 13175465, 20378966, 0, 0), (0, 13208233, 20346198, 0, 0), (0, 13306537, 20247894, 0, 0), (0, 14224041, 19330390, 0, 0), (0, 13314749, 20206914, 0, 0), (0, 13322941, 20198722, 0, 0), (0, 13839037, 19682626, 0, 0), (0, 13183661, 20338002, 0, 0), (0, 13249197, 20272466, 0, 0), (0, 13175464, 20378967, 0, 0), (0, 13208238, 20346193, 0, 0), (0, 13306536, 20247895, 0, 0), (0, 14224040, 19330391, 0, 0), (0, 13216430, 20338001, 0, 0), (0, 13224618, 20329813, 0, 0), (0, 13331135, 20190528, 0, 0), (0, 13855423, 19666240, 0, 0), (0, 13200047, 20321616, 0, 0), (0, 13183659, 20370772, 0, 0), (0, 13191851, 20362580, 0, 0), (0, 13265583, 20256080, 0, 0), (0, 13173416, 20381015, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13206190, 20348241, 0, 0), (0, 13304488, 20249943, 0, 0), (0, 14221992, 19332439, 0, 0), (0, 13234863, 20319568, 0, 0), (0, 29987498, 3566933, 0, 0), (0, 4784808, 28769623, 0, 0), (0, 4817582, 28736849, 0, 0), (0, 4915880, 28638551, 0, 0), (0, 5833384, 27721047, 0, 0), (0, 4846255, 28708176, 0, 0), (0, 21598890, 11955541, 0, 0), (0, 13310648, 20186432, 0, 0), (0, 13834936, 19662144, 0, 0), (0, 13179560, 20374871, 0, 0), (0, 13245096, 20309335, 0, 0), (0, 13310648, 3409216, 0, 0), (0, 13834936, 2884928, 0, 0), (0, 13179560, 3597655, 0, 0), (0, 13245096, 3532119, 0, 0), (0, 14229480, 450583, 0, 0), (0, 14260202, 17197077, 0, 0), (0, 31000552, 456727, 0, 0), (0, 18454506, 8808469, 0, 0), (0, 18453994, 13003285, 0, 0), (0, 19502442, 14051989, 0, 0), (0, 20026730, 13527701, 0, 0), (0, 33226735, 327696, 0, 0), (0, 4784296, 28770135, 0, 0), (0, 4817070, 28737361, 0, 0), (0, 4915368, 28639063, 0, 0), (0, 5832872, 27721559, 0, 0), (0, 4845743, 28708688, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21626031, 11928400, 0, 0), (0, 29988010, 3566421, 0, 0), (0, 589992, 32964439, 0, 0), (0, 622766, 32931665, 0, 0), (0, 721064, 32833367, 0, 0), (0, 1638568, 31915863, 0, 0), (0, 651439, 32902992, 0, 0), (0, 17431727, 16122704, 0, 0), (0, 25793706, 7760725, 0, 0), (0, 13311672, 3408192, 0, 0), (0, 13835960, 2883904, 0, 0), (0, 13180584, 3596631, 0, 0), (0, 13211306, 20343125, 0, 0), (0, 4812463, 11927888, 0, 0), (0, 5870058, 25587221, 0, 0), (0, 29951656, 3602775, 0, 0), (0, 13246120, 3531095, 0, 0), (0, 65564, 33488867, 0, 0), (0, 196636, 33357795, 0, 0), (0, 73756, 33480675, 0, 0), (0, 81948, 33472483, 0, 0), (0, 1114152, 32440279, 0, 0), (0, 1638440, 31915991, 0, 0), (0, 1671214, 31883217, 0, 0), (0, 1769512, 31784919, 0, 0), (0, 1699887, 31854544, 0, 0), (0, 26869551, 6684880, 0, 0), (0, 20550954, 13003477, 0, 0), (0, 22648106, 10906325, 0, 0), (0, 4915640, 3407936, 0, 0), (0, 5439928, 2883648, 0, 0), (0, 4784552, 28769879, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 618415, 7733328, 0, 0), (0, 2687080, 30867351, 0, 0), (0, 4850088, 28704343, 0, 0), (0, 65576, 33488855, 0, 0), (0, 33144795, 393248, 0, 0), (0, 98350, 33456081, 0, 0), (0, 2162728, 31391703, 0, 0), (0, 127023, 33427408, 0, 0), (0, 25296687, 8257744, 0, 0), (0, 21075242, 12479189, 0, 0), (0, 4915640, 1310784, 0, 0), (0, 5439928, 786496, 0, 0), (0, 4784552, 26672727, 0, 0), (0, 17405354, 14051925, 0, 0), (0, 17405290, 16149141, 0, 0), (0, 4850088, 26607191, 0, 0), (0, 12, 33554419, 0, 0), (0, 32776, 33521655, 0, 0), (0, 61455, 33492976, 0, 0), (0, 31522767, 2031664, 0, 0), (0, 32047055, 1507376, 0, 0), (0, 19961162, 13593269, 0, 0), (0, 131080, 33423351, 0, 0), (0, 196616, 33357815, 0, 0), (0, 196620, 33357811, 0, 0), (0, 229384, 33325047, 0, 0), (0, 258063, 33296368, 0, 0), (0, 31719375, 1835056, 0, 0), (0, 32243663, 1310768, 0, 0), (0, 20157770, 13396661, 0, 0), (0, 18086975, 15467456, 0, 0), (0, 17038399, 16516032, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21757119, 11797312, 0, 0), (0, 17562815, 15991616, 0, 0), (0, 16907295, 16647136, 0, 0), (0, 31588319, 1966112, 0, 0), (0, 32112607, 1441824, 0, 0), (0, 3211356, 30343075, 0, 0), (0, 1142687, 7209056, 0, 0), (2, 21, 3211356, 133, 134), (2, 4, 32112607, 132, 135), (2, 4, 31588319, 131, 136), (2, 4, 16907295, 130, 137), (2, 7, 17562815, 129, 138), (2, 22, 21757119, 128, 139), (2, 5, 17038399, 127, 140), (2, 20, 18086975, 126, 141), (0, 13304504, 20217153, 0, 0), (0, 13304504, 20188480, 0, 0), (0, 13304504, 20192577, 0, 0), (0, 13304504, 20249923, 0, 0), (0, 13304504, 20217155, 0, 0), (0, 13304504, 20192576, 0, 0), (0, 13304504, 20249927, 0, 0), (0, 13828792, 19725639, 0, 0), (0, 13173432, 20380999, 0, 0), (0, 67612, 33486819, 0, 0), (0, 81949, 33472482, 0, 0), (0, 163864, 33390567, 0, 0), (0, 163866, 33390565, 0, 0), (0, 19043674, 14510757, 0, 0), (0, 19567962, 13986469, 0, 0), (0, 13697688, 3014752, 0, 0), (0, 13697688, 917600, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13697688, 3015008, 0, 0), (0, 12649112, 1966112, 0, 0), (0, 1245240, 32309187, 0, 0), (0, 12649112, 20905315, 0, 0), (2, 15, 32309187, 162, 163), (2, 20, 1966112, 161, 164), (2, 4, 3211356, 133, 165), (2, 8, 3015008, 160, 166), (2, 6, 917600, 159, 167), (2, 21, 3014752, 158, 168), (2, 4, 19567962, 157, 169), (2, 4, 19043674, 156, 170), (2, 4, 163866, 155, 171), (2, 4, 163864, 154, 172), (2, 4, 81949, 153, 173), (2, 4, 67612, 152, 174), (2, 2, 20380999, 151, 175), (2, 2, 19725639, 150, 176), (2, 2, 20249927, 149, 177), (2, 12, 20192576, 148, 178), (2, 1, 20217155, 147, 179), (2, 15, 20249923, 146, 180), (2, 0, 20192577, 145, 181), (2, 11, 20188480, 144, 182), (2, 14, 20217153, 143, 183), (2, 23, 15467456, 142, 184), (2, 17, 20157770, 125, 185), (2, 17, 32243663, 124, 186), (2, 17, 31719375, 123, 187), (2, 17, 258063, 122, 188), (2, 17, 229384, 121, 189), (2, 17, 196620, 120, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 196616, 119, 191), (2, 17, 131080, 118, 192), (2, 3, 19961162, 117, 193), (2, 3, 32047055, 116, 194), (2, 3, 31522767, 115, 195), (2, 3, 61455, 114, 196), (2, 3, 32776, 113, 197), (2, 3, 12, 112, 198), (2, 6, 26607191, 111, 199), (2, 18, 16149141, 110, 200), (2, 6, 14051925, 109, 201), (2, 6, 26672727, 108, 202), (2, 6, 786496, 107, 203), (2, 6, 1310784, 106, 204), (2, 5, 21075242, 105, 205), (2, 5, 25296687, 104, 206), (2, 5, 127023, 103, 207), (2, 5, 2162728, 102, 208), (2, 5, 98350, 101, 209), (2, 5, 393248, 100, 210), (2, 5, 65576, 99, 211), (2, 21, 28704343, 98, 212), (2, 18, 30867351, 97, 213), (2, 21, 7733328, 96, 214), (2, 21, 28769879, 95, 215), (2, 21, 2883648, 94, 216), (2, 21, 3407936, 93, 217), (2, 20, 22648106, 92, 218), (2, 20, 20550954, 91, 219), (2, 20, 26869551, 90, 220), (2, 20, 1699887, 89, 221), (2, 20, 1769512, 88, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 20, 1671214, 87, 223), (2, 20, 1638440, 86, 224), (2, 20, 1114152, 85, 225), (2, 4, 81948, 84, 226), (2, 4, 73756, 83, 227), (2, 4, 196636, 82, 228), (2, 4, 65564, 81, 229), (2, 8, 3531095, 80, 230), (2, 8, 3602775, 79, 231), (2, 18, 25587221, 78, 232), (2, 8, 11927888, 77, 233), (2, 8, 20343125, 76, 234), (2, 8, 3596631, 75, 235), (2, 8, 2883904, 74, 236), (2, 8, 3408192, 73, 237), (2, 7, 25793706, 72, 238), (2, 7, 17431727, 71, 239), (2, 7, 651439, 70, 240), (2, 7, 1638568, 69, 241), (2, 7, 721064, 68, 242), (2, 7, 622766, 67, 243), (2, 7, 589992, 66, 244), (2, 22, 29988010, 65, 245), (2, 22, 21626031, 64, 246), (2, 22, 4845743, 63, 247), (2, 22, 5832872, 62, 248), (2, 22, 4915368, 61, 249), (2, 22, 4817070, 60, 250), (2, 22, 4784296, 59, 251), (2, 18, 327696, 58, 252), (2, 18, 13527701, 57, 253), (2, 18, 14051989, 56, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 13003285, 55, 255), (2, 18, 8808469, 54, 256), (2, 18, 456727, 53, 257), (2, 18, 17197077, 52, 258), (2, 18, 450583, 51, 259), (2, 10, 3532119, 50, 260), (2, 10, 3597655, 49, 261), (2, 10, 2884928, 48, 262), (2, 10, 3409216, 47, 263), (2, 24, 20309335, 46, 264), (2, 24, 20374871, 45, 265), (2, 24, 19662144, 44, 266), (2, 24, 20186432, 43, 267), (2, 9, 21598890, 42, 268), (2, 9, 4846255, 41, 269), (2, 9, 5833384, 40, 270), (2, 9, 4915880, 39, 271), (2, 9, 4817582, 38, 272), (2, 9, 4784808, 37, 273), (2, 23, 29987498, 36, 274), (2, 23, 13234863, 35, 275), (2, 23, 14221992, 34, 276), (2, 23, 13304488, 33, 277), (2, 23, 13206190, 32, 278), (2, 23, 13173416, 31, 279), (2, 12, 20256080, 30, 280), (2, 12, 20362580, 29, 281), (2, 12, 20370772, 28, 282), (2, 12, 20321616, 27, 283), (2, 12, 19666240, 26, 284), (2, 12, 20190528, 25, 285), (2, 11, 13224618, 24, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 13216430, 23, 287), (2, 11, 14224040, 22, 288), (2, 11, 13306536, 21, 289), (2, 11, 13208238, 20, 290), (2, 11, 13175464, 19, 291), (2, 1, 20272466, 18, 292), (2, 1, 20338002, 17, 293), (2, 1, 19682626, 16, 294), (2, 1, 20198722, 15, 295), (2, 1, 20206914, 14, 296), (2, 0, 14224041, 13, 297), (2, 0, 13306537, 12, 298), (2, 0, 13208233, 11, 299), (2, 0, 13175465, 10, 300), (2, 15, 20305234, 9, 301), (2, 15, 20370770, 8, 302), (2, 15, 19715394, 7, 303), (2, 15, 20231490, 6, 304), (2, 15, 20239682, 5, 305), (2, 14, 14248617, 4, 306), (2, 14, 13331113, 3, 307), (2, 14, 13232809, 2, 308), (2, 14, 13200041, 1, 309), (2, 14, 13191849, 0, 310)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 25) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 25) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 25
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 25) (hI : Inv m d)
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
    (List.range 25).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 25).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 25).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 25) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 25, (∀ w ∈ m x, w < 25 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 150 311 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 150 311 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30802

theorem PEqualNP.Outside.L_lib_30802 : let N : List (List ℕ) := [[13, 14], [2, 15], [3, 4], [16, 17], [5, 18], [19, 20], [7, 21], [8, 22], [9, 10], [10, 23], [11, 24], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3], [4, 5, 17], [4, 5], [5, 6], [6, 7, 20], [6, 7], [7, 8], [8, 9], [10, 11], [11, 12]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30802.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
