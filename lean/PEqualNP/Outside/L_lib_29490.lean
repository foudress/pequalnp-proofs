import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29490

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [6, 7], [0, 10], [0, 1]]

def dom0 : List Nat := [4188158, 4169725, 4095995, 4063207, 3932111, 3669919, 4193855, 4193407, 4192511, 3144191, 2096126, 4102, 4190201, 16396, 4177907, 65560, 4128743, 4063183, 3932063, 3669823, 3144702, 2097148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 9 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 9 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1608373, 2585930, 0, 0), (0, 1641141, 2553162, 0, 0), (0, 1610421, 2583882, 0, 0), (0, 1608373, 2454858, 0, 0), (0, 1641141, 2422090, 0, 0), (0, 1610421, 2452810, 0, 0), (0, 1673917, 2389314, 0, 0), (0, 1608365, 2585938, 0, 0), (0, 1739405, 2454898, 0, 0), (0, 1641133, 2553170, 0, 0), (0, 1675965, 2387266, 0, 0), (0, 1673917, 2364738, 0, 0), (0, 1608365, 2561362, 0, 0), (0, 1739405, 2430322, 0, 0), (0, 1641133, 2528594, 0, 0), (0, 1675965, 2362690, 0, 0), (0, 1612463, 2557264, 0, 0), (0, 1743503, 2426224, 0, 0), (0, 1645231, 2524496, 0, 0), (0, 1714859, 2479444, 0, 0), (0, 1600131, 2594172, 0, 0), (0, 1591939, 2602364, 0, 0), (0, 1602179, 2592124, 0, 0), (0, 1083925, 3110378, 0, 0), (0, 1084053, 3110250, 0, 0), (0, 1088021, 3106282, 0, 0), (0, 1092117, 3102186, 0, 0), (0, 1100309, 3093994, 0, 0), (0, 1149461, 3044842, 0, 0), (0, 1608341, 2585962, 0, 0), (0, 1116677, 3077626, 0, 0), (0, 1149445, 3044858, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1149573, 3044730, 0, 0), (0, 1153541, 3040762, 0, 0), (0, 1157637, 3036666, 0, 0), (0, 1165829, 3028474, 0, 0), (0, 1673893, 2520410, 0, 0), (0, 1804933, 2389370, 0, 0), (0, 1051141, 3143162, 0, 0), (0, 1051269, 3143034, 0, 0), (0, 1055237, 3139066, 0, 0), (0, 1059333, 3134970, 0, 0), (0, 1067525, 3126778, 0, 0), (0, 1575589, 2618714, 0, 0), (0, 1706629, 2487674, 0, 0), (0, 2342751, 786592, 0, 0), (0, 1053185, 3141118, 0, 0), (0, 1055233, 3139070, 0, 0), (0, 1055361, 3138942, 0, 0), (0, 1710777, 2483526, 0, 0), (0, 1718969, 2475334, 0, 0), (0, 1596033, 2598270, 0, 0), (0, 1743545, 2450758, 0, 0), (0, 1776297, 2418006, 0, 0), (0, 1049089, 3145214, 0, 0), (0, 1049217, 3145086, 0, 0), (0, 1704633, 2489670, 0, 0), (0, 1712825, 2481478, 0, 0), (0, 1589889, 2604414, 0, 0), (0, 1737401, 2456902, 0, 0), (0, 1770153, 2424150, 0, 0), (0, 638655, 262464, 0, 0), (0, 1752719, 328048, 0, 0), (0, 1621679, 459088, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1646255, 426320, 0, 0), (0, 667307, 381268, 0, 0), (0, 1601155, 495996, 0, 0), (0, 1592963, 504188, 0, 0), (0, 3671680, 522623, 0, 0), (0, 2848426, 1345877, 0, 0), (0, 1054209, 3140094, 0, 0), (0, 1117701, 3076602, 0, 0), (0, 1050113, 3144190, 0, 0), (0, 1084949, 3109354, 0, 0), (0, 1052165, 3142138, 0, 0), (0, 1752719, 327696, 0, 0), (0, 1621679, 458768, 0, 0), (0, 1646255, 426000, 0, 0), (0, 143083, 380948, 0, 0), (0, 1601155, 495644, 0, 0), (0, 1592963, 503836, 0, 0), (0, 145131, 378900, 0, 0), (0, 3671680, 522271, 0, 0), (0, 2238186, 1431573, 0, 0), (0, 2342751, 786464, 0, 0), (0, 3931967, 262336, 0, 0), (0, 2342751, 262176, 0, 0), (0, 1752719, 327728, 0, 0), (0, 1777295, 294960, 0, 0), (0, 1601155, 495676, 0, 0), (0, 1592963, 503868, 0, 0), (0, 1603203, 493628, 0, 0), (0, 3671680, 522303, 0, 0), (0, 638655, 262208, 0, 0), (0, 3260351, 786496, 0, 0), (0, 1752719, 327792, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1621679, 458832, 0, 0), (0, 1646255, 426064, 0, 0), (0, 667307, 381012, 0, 0), (0, 1601155, 495740, 0, 0), (0, 1592963, 503932, 0, 0), (0, 669355, 378964, 0, 0), (0, 3671680, 522367, 0, 0), (0, 2762410, 1431637, 0, 0), (0, 640, 4193663, 0, 0), (0, 768, 4193535, 0, 0), (0, 778942, 3415361, 0, 0), (0, 832, 4193471, 0, 0), (0, 780990, 3413313, 0, 0), (0, 668330, 3525973, 0, 0), (0, 2761386, 1432917, 0, 0), (0, 1536, 4192767, 0, 0), (0, 1050112, 3144191, 0, 0), (0, 3146241, 1048062, 0, 0), (0, 3930767, 263536, 0, 0), (0, 3701379, 492924, 0, 0), (0, 3699331, 494972, 0, 0), (0, 685738, 3508309, 0, 0), (0, 1799850, 2394453, 0, 0), (0, 3407423, 786880, 0, 0), (0, 3341839, 852464, 0, 0), (0, 3165699, 1028604, 0, 0), (0, 3194383, 999920, 0, 0), (0, 3259935, 934368, 0, 0), (0, 3259999, 934304, 0, 0), (0, 3391007, 803296, 0, 0), (0, 1694613, 2499690, 0, 0), (0, 114303, 934272, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 102013, 3043714, 0, 0), (0, 1170037, 3024266, 0, 0), (0, 3227143, 967160, 0, 0), (0, 3259975, 934328, 0, 0), (0, 1056321, 3137982, 0, 0), (0, 3153409, 1040894, 0, 0), (0, 2098688, 2095615, 0, 0), (0, 3147264, 1047039, 0, 0), (0, 1052163, 3142140, 0, 0), (0, 1050177, 3144126, 0, 0), (0, 3926671, 267632, 0, 0), (0, 3857035, 337268, 0, 0), (0, 3848843, 345460, 0, 0), (0, 1064455, 3129848, 0, 0), (0, 1064519, 3129784, 0, 0), (0, 3161607, 1032696, 0, 0), (0, 114463, 3031264, 0, 0), (0, 48919, 3096808, 0, 0), (0, 57111, 3088616, 0, 0), (0, 81687, 3064040, 0, 0), (0, 102173, 3043554, 0, 0), (0, 104221, 3041506, 0, 0), (0, 3390237, 804066, 0, 0), (0, 2324266, 1345749, 0, 0), (0, 114367, 786752, 0, 0), (0, 3698243, 496060, 0, 0), (0, 3849807, 344496, 0, 0), (0, 3671616, 262560, 0, 0), (0, 1621583, 2572720, 0, 0), (0, 1574464, 262560, 0, 0), (0, 1576515, 2617788, 0, 0), (0, 165518, 852016, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3866415, 327888, 0, 0), (0, 2815834, 1378469, 0, 0), (0, 2881370, 1312933, 0, 0), (0, 1950, 917536, 0, 0), (0, 198286, 819248, 0, 0), (0, 18050, 4175933, 0, 0), (0, 2778922, 1415381, 0, 0), (2, 19, 4175933, 165, 166), (2, 19, 819248, 164, 167), (2, 19, 917536, 163, 168), (2, 2, 1312933, 162, 169), (2, 16, 1378469, 161, 170), (2, 7, 327888, 160, 171), (2, 19, 852016, 159, 172), (2, 1, 1576515, 158, 173), (2, 10, 1574464, 157, 174), (2, 3, 1621583, 156, 175), (2, 21, 3671616, 155, 176), (2, 17, 3849807, 154, 177), (2, 14, 3698243, 153, 178), (2, 8, 786752, 152, 179), (2, 5, 2324266, 151, 180), (2, 7, 804066, 150, 181), (2, 7, 3041506, 149, 182), (2, 7, 3043554, 148, 183), (2, 7, 3064040, 147, 184), (2, 7, 3088616, 146, 185), (2, 7, 3096808, 145, 186), (2, 7, 3031264, 144, 187), (2, 2, 3161607, 143, 188), (2, 2, 1064519, 142, 189), (2, 2, 1064455, 141, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 345460, 140, 191), (2, 10, 337268, 139, 192), (2, 10, 267632, 138, 193), (2, 0, 1050177, 137, 194), (2, 1, 1052163, 136, 195), (2, 21, 3147264, 135, 196), (2, 21, 2098688, 134, 197), (2, 12, 3153409, 133, 198), (2, 12, 1056321, 132, 199), (2, 16, 3259975, 131, 200), (2, 16, 3227143, 130, 201), (2, 18, 3024266, 129, 202), (2, 18, 3043714, 128, 203), (2, 18, 934272, 127, 204), (2, 6, 2499690, 126, 205), (2, 4, 3391007, 125, 206), (2, 4, 3259999, 124, 207), (2, 4, 3259935, 123, 208), (2, 3, 3194383, 122, 209), (2, 14, 3165699, 121, 210), (2, 17, 3341839, 120, 211), (2, 5, 3407423, 119, 212), (2, 8, 2394453, 118, 213), (2, 6, 3508309, 117, 214), (2, 10, 494972, 116, 215), (2, 10, 492924, 115, 216), (2, 10, 263536, 114, 217), (2, 0, 3146241, 113, 218), (2, 10, 1050112, 112, 219), (2, 10, 1536, 111, 220), (2, 9, 2761386, 110, 221), (2, 9, 668330, 109, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 780990, 108, 223), (2, 9, 832, 107, 224), (2, 9, 778942, 106, 225), (2, 9, 768, 105, 226), (2, 9, 640, 104, 227), (2, 6, 1431637, 103, 228), (2, 6, 522367, 102, 229), (2, 6, 378964, 101, 230), (2, 6, 503932, 100, 231), (2, 6, 495740, 99, 232), (2, 6, 381012, 98, 233), (2, 6, 426064, 97, 234), (2, 6, 458832, 96, 235), (2, 6, 327792, 95, 236), (2, 6, 786496, 94, 237), (2, 6, 262208, 93, 238), (2, 5, 522303, 92, 239), (2, 5, 493628, 91, 240), (2, 5, 503868, 90, 241), (2, 5, 495676, 89, 242), (2, 5, 294960, 88, 243), (2, 5, 327728, 87, 244), (2, 5, 262176, 86, 245), (2, 7, 262336, 85, 246), (2, 19, 786464, 84, 247), (2, 18, 1431573, 83, 248), (2, 18, 522271, 82, 249), (2, 18, 378900, 81, 250), (2, 18, 503836, 80, 251), (2, 18, 495644, 79, 252), (2, 18, 380948, 78, 253), (2, 18, 426000, 77, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 458768, 76, 255), (2, 18, 327696, 75, 256), (2, 2, 1052165, 74, 257), (2, 4, 1084949, 73, 258), (2, 0, 1050113, 72, 259), (2, 16, 1117701, 71, 260), (2, 12, 1054209, 70, 261), (2, 8, 1345877, 69, 262), (2, 8, 522623, 68, 263), (2, 8, 504188, 67, 264), (2, 8, 495996, 66, 265), (2, 8, 381268, 65, 266), (2, 8, 426320, 64, 267), (2, 8, 459088, 63, 268), (2, 8, 328048, 62, 269), (2, 8, 262464, 61, 270), (2, 0, 1770153, 60, 271), (2, 0, 1737401, 59, 272), (2, 0, 1589889, 58, 273), (2, 0, 1712825, 57, 274), (2, 0, 1704633, 56, 275), (2, 0, 1049217, 55, 276), (2, 0, 1049089, 54, 277), (2, 12, 1776297, 53, 278), (2, 12, 1743545, 52, 279), (2, 12, 1596033, 51, 280), (2, 12, 1718969, 50, 281), (2, 12, 1710777, 49, 282), (2, 12, 1055361, 48, 283), (2, 12, 1055233, 47, 284), (2, 12, 1053185, 46, 285), (2, 7, 786592, 45, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 1706629, 44, 287), (2, 2, 1575589, 43, 288), (2, 2, 1067525, 42, 289), (2, 2, 1059333, 41, 290), (2, 2, 1055237, 40, 291), (2, 2, 1051269, 39, 292), (2, 2, 1051141, 38, 293), (2, 16, 1804933, 37, 294), (2, 16, 1673893, 36, 295), (2, 16, 1165829, 35, 296), (2, 16, 1157637, 34, 297), (2, 16, 1153541, 33, 298), (2, 16, 1149573, 32, 299), (2, 16, 1149445, 31, 300), (2, 16, 1116677, 30, 301), (2, 4, 1608341, 29, 302), (2, 4, 1149461, 28, 303), (2, 4, 1100309, 27, 304), (2, 4, 1092117, 26, 305), (2, 4, 1088021, 25, 306), (2, 4, 1084053, 24, 307), (2, 4, 1083925, 23, 308), (2, 21, 2592124, 22, 309), (2, 21, 2602364, 21, 310), (2, 21, 2594172, 20, 311), (2, 21, 2479444, 19, 312), (2, 21, 2524496, 18, 313), (2, 21, 2426224, 17, 314), (2, 21, 2557264, 16, 315), (2, 1, 2362690, 15, 316), (2, 1, 2528594, 14, 317), (2, 1, 2430322, 13, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 2561362, 12, 319), (2, 1, 2364738, 11, 320), (2, 14, 2387266, 10, 321), (2, 14, 2553170, 9, 322), (2, 14, 2454898, 8, 323), (2, 14, 2585938, 7, 324), (2, 14, 2389314, 6, 325), (2, 3, 2452810, 5, 326), (2, 3, 2422090, 4, 327), (2, 3, 2454858, 3, 328), (2, 17, 2583882, 2, 329), (2, 17, 2553162, 1, 330), (2, 17, 2585930, 0, 331)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 168 332 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 168 332 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29490

theorem PEqualNP.Outside.L_lib_29490 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [6, 7], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29490.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
