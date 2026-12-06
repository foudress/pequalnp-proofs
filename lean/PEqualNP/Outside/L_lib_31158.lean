import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31158

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16, 30], [16, 17, 30], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27, 29], [27, 28, 29], [0, 28], [0, 1], [0, 28], [17, 18]]

def dom0 : List Nat := [2147483640, 2147483633, 2147483619, 2147483591, 2147483535, 2147483423, 2147483199, 2147482751, 2147481855, 2147480063, 2147476479, 2147469311, 2147454975, 2147426303, 1073840128, 1073938432, 2147024895, 2146566143, 2145648639, 2143813631, 2140143615, 2132803583, 2118123519, 2088763391, 2030043135, 738197504, 939524096, 1744830462, 1879048188, 1342177278, 1073348607]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 31, ∃ w < 31, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 31) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 31).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 12 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 31) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 12 < 31) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 179023189, 1968460458, 0, 0), (0, 581676373, 1565807274, 0, 0), (0, 223718741, 1923764906, 0, 0), (0, 178957653, 1968525994, 0, 0), (0, 179020629, 1968463018, 0, 0), (0, 581673813, 1565809834, 0, 0), (0, 223716181, 1923767466, 0, 0), (0, 178955093, 1968528554, 0, 0), (0, 179019989, 1968463658, 0, 0), (0, 581673173, 1565810474, 0, 0), (0, 223715541, 1923768106, 0, 0), (0, 178954453, 1968529194, 0, 0), (0, 179019829, 1968463818, 0, 0), (0, 581673013, 1565810634, 0, 0), (0, 223715381, 1923768266, 0, 0), (0, 178954293, 1968529354, 0, 0), (0, 179019791, 1968463856, 0, 0), (0, 581672975, 1565810672, 0, 0), (0, 223715343, 1923768304, 0, 0), (0, 178954255, 1968529392, 0, 0), (0, 179022507, 1968461140, 0, 0), (0, 581672975, 1297375216, 0, 0), (0, 357933071, 1252679664, 0, 0), (0, 581607439, 1297440752, 0, 0), (0, 581675691, 1297372500, 0, 0), (0, 179019791, 1700028400, 0, 0), (0, 223715343, 1655332848, 0, 0), (0, 178954255, 1700093936, 0, 0), (0, 179022507, 1700025684, 0, 0), (0, 794140687, 1084907504, 0, 0), (0, 1867816975, 11231216, 0, 0), (0, 2136255147, 11228500, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 782999567, 1096048624, 0, 0), (0, 782934031, 1096114160, 0, 0), (0, 2125114027, 22369620, 0, 0), (0, 802529295, 1076518896, 0, 0), (0, 1876205583, 2842608, 0, 0), (0, 2144643755, 2839892, 0, 0), (0, 967548943, 1079271408, 0, 0), (0, 967483407, 1079336944, 0, 0), (0, 2141891243, 5592404, 0, 0), (0, 804626447, 1074421744, 0, 0), (0, 1878302735, 745456, 0, 0), (0, 2146740907, 742740, 0, 0), (0, 971743247, 1075077104, 0, 0), (0, 971677711, 1075142640, 0, 0), (0, 2146085547, 1398100, 0, 0), (0, 805150735, 1073897456, 0, 0), (0, 1072930831, 1074552816, 0, 0), (0, 1070309391, 1077174256, 0, 0), (0, 1059823631, 1087660016, 0, 0), (0, 1878827023, 221168, 0, 0), (0, 805153451, 1073894740, 0, 0), (0, 972791823, 1074028528, 0, 0), (0, 972726287, 1074094064, 0, 0), (0, 972988431, 90096, 0, 0), (0, 972991147, 87380, 0, 0), (0, 973053967, 1073766384, 0, 0), (0, 973056683, 1073763668, 0, 0), (0, 2046795791, 8176, 0, 0), (0, 2046814891, 5460, 0, 0), (0, 1367, 2147482280, 0, 0), (0, 134219095, 2013264552, 0, 0), (0, 536872279, 1610611368, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 178996567, 1968487080, 0, 0), (0, 223610199, 1923873448, 0, 0), (0, 1252656471, 894827176, 0, 0), (0, 268436821, 1879046826, 0, 0), (0, 179021141, 1968462506, 0, 0), (0, 2047, 2147481600, 0, 0), (0, 2047, 1342175232, 0, 0), (0, 2047, 1744828416, 0, 0), (0, 2047, 1107294208, 0, 0), (0, 2047, 1090516992, 0, 0), (0, 2047, 1082128384, 0, 0), (0, 2047, 1077934080, 0, 0), (0, 2047, 1075836928, 0, 0), (0, 2047, 1074788352, 0, 0), (0, 2047, 1074264064, 0, 0), (0, 972794539, 1074025812, 0, 0), (0, 2047, 1074001920, 0, 0), (0, 2047, 129024, 0, 0), (0, 2047, 1073805312, 0, 0), (0, 343, 2147483304, 0, 0), (0, 134218071, 2013265576, 0, 0), (0, 536871255, 1610612392, 0, 0), (0, 179022167, 1968461480, 0, 0), (0, 178995543, 1968488104, 0, 0), (0, 223609175, 1923874472, 0, 0), (0, 1252655447, 894828200, 0, 0), (0, 268435797, 1879047850, 0, 0), (0, 87, 2147483560, 0, 0), (0, 134217815, 2013265832, 0, 0), (0, 536870999, 1610612648, 0, 0), (0, 179023447, 1968460200, 0, 0), (0, 178995287, 1968488360, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 223608919, 1923874728, 0, 0), (0, 1252655191, 894828456, 0, 0), (0, 268435541, 1879048106, 0, 0), (0, 23, 2147483624, 0, 0), (0, 134217751, 2013265896, 0, 0), (0, 536870935, 1610612712, 0, 0), (0, 179023767, 1968459880, 0, 0), (0, 178995223, 1968488424, 0, 0), (0, 223608855, 1923874792, 0, 0), (0, 1252655127, 894828520, 0, 0), (0, 268435477, 1879048170, 0, 0), (0, 2047, 14336, 0, 0), (0, 134217729, 2013265918, 0, 0), (0, 268435457, 1879048190, 0, 0), (0, 536870913, 1610612734, 0, 0), (0, 179022505, 1968461142, 0, 0), (0, 179023841, 1968459806, 0, 0), (0, 178995201, 1968488446, 0, 0), (0, 223608833, 1923874814, 0, 0), (0, 1252655105, 894828542, 0, 0), (0, 3, 2147483644, 0, 0), (0, 13, 2147483634, 0, 0), (0, 55, 2147483592, 0, 0), (0, 1527, 2147482120, 0, 0), (0, 2039, 2147481608, 0, 0), (0, 119, 2147483528, 0, 0), (0, 759, 2147482888, 0, 0), (0, 1015, 2147482632, 0, 0), (0, 183, 2147483464, 0, 0), (0, 247, 2147483400, 0, 0), (0, 375, 2147483272, 0, 0), (0, 503, 2147483144, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3063, 2147480584, 0, 0), (0, 4087, 2147479560, 0, 0), (0, 134221815, 2013261832, 0, 0), (0, 536874999, 1610608648, 0, 0), (0, 178999287, 1968484360, 0, 0), (0, 223612919, 1923870728, 0, 0), (0, 1252659191, 894824456, 0, 0), (0, 268439541, 1879044106, 0, 0), (0, 1535, 14848, 0, 0), (0, 2046790655, 13312, 0, 0), (0, 2046790399, 13568, 0, 0), (0, 1407, 14976, 0, 0), (0, 2046790335, 13632, 0, 0), (0, 1375, 15008, 0, 0), (0, 2046790319, 13648, 0, 0), (0, 2046790315, 13652, 0, 0), (0, 134217731, 2013265916, 0, 0), (0, 536870915, 1610612732, 0, 0), (0, 179019811, 1968463836, 0, 0), (0, 179019789, 1968463858, 0, 0), (2, 1, 179019811, 146, 147), (2, 1, 536870915, 145, 148), (2, 1, 134217731, 144, 149), (2, 13, 13652, 143, 150), (2, 13, 13648, 142, 151), (2, 13, 15008, 141, 152), (2, 13, 13632, 140, 153), (2, 13, 14976, 139, 154), (2, 13, 13568, 138, 155), (2, 13, 13312, 137, 156), (2, 13, 14848, 136, 157), (2, 11, 268439541, 135, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 1252659191, 134, 159), (2, 11, 223612919, 133, 160), (2, 11, 178999287, 132, 161), (2, 11, 536874999, 131, 162), (2, 11, 134221815, 130, 163), (2, 11, 4087, 129, 164), (2, 11, 3063, 128, 165), (2, 8, 503, 127, 166), (2, 8, 375, 126, 167), (2, 7, 247, 125, 168), (2, 7, 183, 124, 169), (2, 9, 1015, 123, 170), (2, 9, 759, 122, 171), (2, 6, 119, 121, 172), (2, 10, 2039, 120, 173), (2, 10, 1527, 119, 174), (2, 5, 55, 118, 175), (2, 3, 13, 117, 176), (2, 1, 3, 116, 177), (2, 0, 1252655105, 115, 178), (2, 0, 223608833, 114, 179), (2, 0, 178995201, 113, 180), (2, 0, 179023841, 112, 181), (2, 0, 179022505, 111, 182), (2, 0, 536870913, 110, 183), (2, 0, 268435457, 109, 184), (2, 0, 134217729, 108, 185), (2, 13, 14336, 107, 186), (2, 4, 268435477, 106, 187), (2, 4, 1252655127, 105, 188), (2, 4, 223608855, 104, 189), (2, 4, 178995223, 103, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 179023767, 102, 191), (2, 4, 536870935, 101, 192), (2, 4, 134217751, 100, 193), (2, 4, 23, 99, 194), (2, 6, 268435541, 98, 195), (2, 6, 1252655191, 97, 196), (2, 6, 223608919, 96, 197), (2, 6, 178995287, 95, 198), (2, 6, 179023447, 94, 199), (2, 6, 536870999, 93, 200), (2, 6, 134217815, 92, 201), (2, 6, 87, 91, 202), (2, 8, 268435797, 90, 203), (2, 8, 1252655447, 89, 204), (2, 8, 223609175, 88, 205), (2, 8, 178995543, 87, 206), (2, 8, 179022167, 86, 207), (2, 8, 536871255, 85, 208), (2, 8, 134218071, 84, 209), (2, 8, 343, 83, 210), (2, 30, 1073805312, 82, 211), (2, 16, 129024, 81, 212), (2, 17, 1074001920, 80, 213), (2, 18, 1074025812, 79, 214), (2, 18, 1074264064, 78, 215), (2, 19, 1074788352, 77, 216), (2, 20, 1075836928, 76, 217), (2, 21, 1077934080, 75, 218), (2, 22, 1082128384, 74, 219), (2, 23, 1090516992, 73, 220), (2, 24, 1107294208, 72, 221), (2, 29, 1744828416, 71, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 27, 1342175232, 70, 223), (2, 28, 2147481600, 69, 224), (2, 10, 179021141, 68, 225), (2, 10, 268436821, 67, 226), (2, 10, 1252656471, 66, 227), (2, 10, 223610199, 65, 228), (2, 10, 178996567, 64, 229), (2, 10, 536872279, 63, 230), (2, 10, 134219095, 62, 231), (2, 10, 1367, 61, 232), (2, 12, 5460, 60, 233), (2, 12, 8176, 59, 234), (2, 30, 1073763668, 58, 235), (2, 30, 1073766384, 57, 236), (2, 16, 87380, 56, 237), (2, 16, 90096, 55, 238), (2, 18, 1074094064, 54, 239), (2, 18, 1074028528, 53, 240), (2, 17, 1073894740, 52, 241), (2, 17, 221168, 51, 242), (2, 23, 1087660016, 50, 243), (2, 21, 1077174256, 49, 244), (2, 19, 1074552816, 48, 245), (2, 17, 1073897456, 47, 246), (2, 20, 1398100, 46, 247), (2, 20, 1075142640, 45, 248), (2, 20, 1075077104, 44, 249), (2, 19, 742740, 43, 250), (2, 19, 745456, 42, 251), (2, 19, 1074421744, 41, 252), (2, 22, 5592404, 40, 253), (2, 22, 1079336944, 39, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 1079271408, 38, 255), (2, 21, 2839892, 37, 256), (2, 21, 2842608, 36, 257), (2, 21, 1076518896, 35, 258), (2, 24, 22369620, 34, 259), (2, 24, 1096114160, 33, 260), (2, 24, 1096048624, 32, 261), (2, 23, 11228500, 31, 262), (2, 23, 11231216, 30, 263), (2, 23, 1084907504, 29, 264), (2, 29, 1700025684, 28, 265), (2, 29, 1700093936, 27, 266), (2, 29, 1655332848, 26, 267), (2, 29, 1700028400, 25, 268), (2, 27, 1297372500, 24, 269), (2, 27, 1297440752, 23, 270), (2, 27, 1252679664, 22, 271), (2, 27, 1297375216, 21, 272), (2, 28, 1968461140, 20, 273), (2, 28, 1968529392, 19, 274), (2, 28, 1923768304, 18, 275), (2, 28, 1565810672, 17, 276), (2, 28, 1968463856, 16, 277), (2, 3, 1968529354, 15, 278), (2, 3, 1923768266, 14, 279), (2, 3, 1565810634, 13, 280), (2, 3, 1968463818, 12, 281), (2, 5, 1968529194, 11, 282), (2, 5, 1923768106, 10, 283), (2, 5, 1565810474, 9, 284), (2, 5, 1968463658, 8, 285), (2, 7, 1968528554, 7, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 1923767466, 6, 287), (2, 7, 1565809834, 5, 288), (2, 7, 1968463018, 4, 289), (2, 9, 1968525994, 3, 290), (2, 9, 1923764906, 2, 291), (2, 9, 1565807274, 1, 292), (2, 9, 1968460458, 0, 293)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 149 294 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 31, (∀ w ∈ m v, w < 31 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 31, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 149 294 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31158

theorem PEqualNP.Outside.L_lib_31158 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16, 30], [16, 17, 30], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27, 29], [27, 28, 29], [0, 28], [0, 1], [0, 28], [17, 18]]
∀ M : List (List ℕ), M.length = 31 →
  (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31158.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
