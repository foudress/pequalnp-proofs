import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31206

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 9], [0, 11], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 2], [0, 12], [1, 13], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [0, 1]]

def dom0 : List Nat := [134217716, 134217209, 134215674, 134217701, 134217675, 134217629, 134217531, 134217341, 134217465, 134216187, 134216698, 134211582, 134205437, 134193150, 134168573, 134119422, 134021117, 133824510, 133431293, 132644862, 131071997, 127926270, 121634813, 109051902, 83886077, 33554430, 67108860]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 27, ∃ w < 27, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 27) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 27).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 13 && b.testBit 19 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 27) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 27 ∧ s.testBit y = true}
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
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 13 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 19 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8221, 134209506, 0, 0), (0, 30210, 134187517, 0, 0), (0, 8221, 134208482, 0, 0), (0, 29186, 134188541, 0, 0), (0, 8221, 134207970, 0, 0), (0, 28674, 134189053, 0, 0), (0, 9247, 134201344, 0, 0), (0, 9247, 67092480, 0, 0), (0, 9247, 33538048, 0, 0), (0, 9247, 16760832, 0, 0), (0, 9247, 8372224, 0, 0), (0, 8697, 134209030, 0, 0), (0, 9209, 134208518, 0, 0), (0, 9721, 134208006, 0, 0), (0, 41465, 134176262, 0, 0), (0, 139769, 134077958, 0, 0), (0, 2105849, 132111878, 0, 0), (0, 8397305, 125820422, 0, 0), (0, 33563129, 100654598, 0, 0), (0, 100671993, 33545734, 0, 0), (0, 57849, 134159878, 0, 0), (0, 238073, 133979654, 0, 0), (0, 14688761, 119528966, 0, 0), (0, 58728953, 75488774, 0, 0), (0, 30726, 134187001, 0, 0), (0, 14841, 134202886, 0, 0), (0, 9247, 4177920, 0, 0), (0, 8441, 134209286, 0, 0), (0, 8953, 134208774, 0, 0), (0, 9465, 134208262, 0, 0), (0, 41209, 134176518, 0, 0), (0, 139513, 134078214, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2105593, 132112134, 0, 0), (0, 8397049, 125820678, 0, 0), (0, 33562873, 100654854, 0, 0), (0, 100671737, 33545990, 0, 0), (0, 57593, 134160134, 0, 0), (0, 237817, 133979910, 0, 0), (0, 14688505, 119529222, 0, 0), (0, 58728697, 75489030, 0, 0), (0, 30726, 134186745, 0, 0), (0, 9247, 2080768, 0, 0), (0, 8313, 134209414, 0, 0), (0, 8825, 134208902, 0, 0), (0, 9337, 134208390, 0, 0), (0, 41081, 134176646, 0, 0), (0, 139385, 134078342, 0, 0), (0, 2105465, 132112262, 0, 0), (0, 8396921, 125820806, 0, 0), (0, 33562745, 100654982, 0, 0), (0, 100671609, 33546118, 0, 0), (0, 57465, 134160262, 0, 0), (0, 237689, 133980038, 0, 0), (0, 14688377, 119529350, 0, 0), (0, 58728569, 75489158, 0, 0), (0, 30726, 134186617, 0, 0), (0, 516096, 133701631, 0, 0), (0, 520192, 133697535, 0, 0), (0, 522244, 133695483, 0, 0), (0, 522268, 133695459, 0, 0), (0, 522356, 133695371, 0, 0), (0, 522436, 133695291, 0, 0), (0, 522496, 133695231, 0, 0), (0, 522756, 133694971, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 523768, 133693959, 0, 0), (0, 9247, 1032192, 0, 0), (0, 8249, 134209478, 0, 0), (0, 8761, 134208966, 0, 0), (0, 9273, 134208454, 0, 0), (0, 41017, 134176710, 0, 0), (0, 139321, 134078406, 0, 0), (0, 2105401, 132112326, 0, 0), (0, 8396857, 125820870, 0, 0), (0, 33562681, 100655046, 0, 0), (0, 100671545, 33546182, 0, 0), (0, 57401, 134160326, 0, 0), (0, 237625, 133980102, 0, 0), (0, 14688313, 119529414, 0, 0), (0, 58728505, 75489222, 0, 0), (0, 30726, 134186553, 0, 0), (0, 253952, 133963775, 0, 0), (0, 258048, 133959679, 0, 0), (0, 260100, 133957627, 0, 0), (0, 260124, 133957603, 0, 0), (0, 260212, 133957515, 0, 0), (0, 260292, 133957435, 0, 0), (0, 260352, 133957375, 0, 0), (0, 260612, 133957115, 0, 0), (0, 261624, 133956103, 0, 0), (0, 8217, 134209510, 0, 0), (0, 8729, 134208998, 0, 0), (0, 9241, 134208486, 0, 0), (0, 40985, 134176742, 0, 0), (0, 139289, 134078438, 0, 0), (0, 2105369, 132112358, 0, 0), (0, 8396825, 125820902, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 33562649, 100655078, 0, 0), (0, 100671513, 33546214, 0, 0), (0, 57369, 134160358, 0, 0), (0, 237593, 133980134, 0, 0), (0, 14688281, 119529446, 0, 0), (0, 58728473, 75489254, 0, 0), (0, 30726, 134186521, 0, 0), (0, 122880, 134094847, 0, 0), (0, 126976, 134090751, 0, 0), (0, 129028, 134088699, 0, 0), (0, 129052, 134088675, 0, 0), (0, 129140, 134088587, 0, 0), (0, 129220, 134088507, 0, 0), (0, 129280, 134088447, 0, 0), (0, 129540, 134088187, 0, 0), (0, 130552, 134087175, 0, 0), (0, 8201, 134209526, 0, 0), (0, 9225, 134208502, 0, 0), (0, 40969, 134176758, 0, 0), (0, 139273, 134078454, 0, 0), (0, 2105353, 132112374, 0, 0), (0, 8396809, 125820918, 0, 0), (0, 33562633, 100655094, 0, 0), (0, 100671497, 33546230, 0, 0), (0, 9737, 134207990, 0, 0), (0, 57353, 134160374, 0, 0), (0, 237577, 133980150, 0, 0), (0, 14688265, 119529462, 0, 0), (0, 58728457, 75489270, 0, 0), (0, 30726, 134186505, 0, 0), (0, 57344, 134160383, 0, 0), (0, 61440, 134156287, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 63492, 134154235, 0, 0), (0, 63516, 134154211, 0, 0), (0, 63604, 134154123, 0, 0), (0, 63684, 134154043, 0, 0), (0, 63744, 134153983, 0, 0), (0, 64004, 134153723, 0, 0), (0, 65016, 134152711, 0, 0), (0, 8193, 134209534, 0, 0), (0, 8197, 134209530, 0, 0), (0, 9217, 134208510, 0, 0), (0, 10245, 134207482, 0, 0), (0, 14341, 134203386, 0, 0), (0, 40961, 134176766, 0, 0), (0, 139265, 134078462, 0, 0), (0, 2105345, 132112382, 0, 0), (0, 8396801, 125820926, 0, 0), (0, 33562625, 100655102, 0, 0), (0, 100671489, 33546238, 0, 0), (0, 8261, 134209466, 0, 0), (0, 14533, 134203194, 0, 0), (0, 14597, 134203130, 0, 0), (0, 9729, 134207998, 0, 0), (0, 57345, 134160382, 0, 0), (0, 30218, 134187509, 0, 0), (0, 29194, 134188533, 0, 0), (0, 28682, 134189045, 0, 0), (0, 14829, 134202898, 0, 0), (0, 8205, 134209522, 0, 0), (0, 10253, 134207474, 0, 0), (0, 14349, 134203378, 0, 0), (0, 8685, 134209042, 0, 0), (0, 8269, 134209458, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 14541, 134203186, 0, 0), (0, 14605, 134203122, 0, 0), (0, 8301, 134209426, 0, 0), (0, 14765, 134202962, 0, 0), (0, 8237, 134209490, 0, 0), (0, 10285, 134207442, 0, 0), (0, 14381, 134203346, 0, 0), (0, 8621, 134209106, 0, 0), (0, 14509, 134203218, 0, 0), (0, 14633, 134203090, 0, 0), (2, 5, 14509, 168, 169), (2, 6, 134209106, 167, 170), (2, 5, 14381, 166, 171), (2, 5, 10285, 165, 172), (2, 5, 8237, 164, 173), (2, 6, 134202962, 163, 174), (2, 4, 134209426, 162, 175), (2, 3, 14605, 161, 176), (2, 3, 14541, 160, 177), (2, 3, 8269, 159, 178), (2, 4, 134209042, 158, 179), (2, 3, 14349, 157, 180), (2, 3, 10253, 156, 181), (2, 3, 8205, 155, 182), (2, 4, 134202898, 154, 183), (2, 1, 28682, 153, 184), (2, 9, 29194, 152, 185), (2, 10, 30218, 151, 186), (2, 0, 57345, 150, 187), (2, 0, 9729, 149, 188), (2, 0, 14597, 148, 189), (2, 0, 14533, 147, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 8261, 146, 191), (2, 0, 100671489, 145, 192), (2, 0, 33562625, 144, 193), (2, 0, 8396801, 143, 194), (2, 0, 2105345, 142, 195), (2, 0, 139265, 141, 196), (2, 0, 40961, 140, 197), (2, 0, 14341, 139, 198), (2, 0, 10245, 138, 199), (2, 0, 9217, 137, 200), (2, 0, 8197, 136, 201), (2, 0, 8193, 135, 202), (2, 15, 65016, 134, 203), (2, 15, 64004, 133, 204), (2, 15, 63744, 132, 205), (2, 15, 63684, 131, 206), (2, 15, 63604, 130, 207), (2, 15, 63516, 129, 208), (2, 15, 63492, 128, 209), (2, 15, 61440, 127, 210), (2, 15, 57344, 126, 211), (2, 3, 134186505, 125, 212), (2, 3, 58728457, 124, 213), (2, 3, 14688265, 123, 214), (2, 3, 237577, 122, 215), (2, 3, 57353, 121, 216), (2, 3, 9737, 120, 217), (2, 3, 100671497, 119, 218), (2, 3, 33562633, 118, 219), (2, 3, 8396809, 117, 220), (2, 3, 2105353, 116, 221), (2, 3, 139273, 115, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 40969, 114, 223), (2, 3, 9225, 113, 224), (2, 3, 8201, 112, 225), (2, 16, 130552, 111, 226), (2, 16, 129540, 110, 227), (2, 16, 129280, 109, 228), (2, 16, 129220, 108, 229), (2, 16, 129140, 107, 230), (2, 16, 129052, 106, 231), (2, 16, 129028, 105, 232), (2, 16, 126976, 104, 233), (2, 16, 122880, 103, 234), (2, 4, 134186521, 102, 235), (2, 4, 58728473, 101, 236), (2, 4, 14688281, 100, 237), (2, 4, 237593, 99, 238), (2, 4, 57369, 98, 239), (2, 4, 100671513, 97, 240), (2, 4, 33562649, 96, 241), (2, 4, 8396825, 95, 242), (2, 4, 2105369, 94, 243), (2, 4, 139289, 93, 244), (2, 4, 40985, 92, 245), (2, 4, 9241, 91, 246), (2, 4, 8729, 90, 247), (2, 4, 8217, 89, 248), (2, 17, 261624, 88, 249), (2, 17, 260612, 87, 250), (2, 17, 260352, 86, 251), (2, 17, 260292, 85, 252), (2, 17, 260212, 84, 253), (2, 17, 260124, 83, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 260100, 82, 255), (2, 17, 258048, 81, 256), (2, 17, 253952, 80, 257), (2, 5, 134186553, 79, 258), (2, 5, 58728505, 78, 259), (2, 5, 14688313, 77, 260), (2, 5, 237625, 76, 261), (2, 5, 57401, 75, 262), (2, 5, 100671545, 74, 263), (2, 5, 33562681, 73, 264), (2, 5, 8396857, 72, 265), (2, 5, 2105401, 71, 266), (2, 5, 139321, 70, 267), (2, 5, 41017, 69, 268), (2, 5, 9273, 68, 269), (2, 5, 8761, 67, 270), (2, 5, 8249, 66, 271), (2, 19, 1032192, 65, 272), (2, 18, 523768, 64, 273), (2, 18, 522756, 63, 274), (2, 18, 522496, 62, 275), (2, 18, 522436, 61, 276), (2, 18, 522356, 60, 277), (2, 18, 522268, 59, 278), (2, 18, 522244, 58, 279), (2, 18, 520192, 57, 280), (2, 18, 516096, 56, 281), (2, 6, 134186617, 55, 282), (2, 6, 58728569, 54, 283), (2, 6, 14688377, 53, 284), (2, 6, 237689, 52, 285), (2, 6, 57465, 51, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 100671609, 50, 287), (2, 6, 33562745, 49, 288), (2, 6, 8396921, 48, 289), (2, 6, 2105465, 47, 290), (2, 6, 139385, 46, 291), (2, 6, 41081, 45, 292), (2, 6, 9337, 44, 293), (2, 6, 8825, 43, 294), (2, 6, 8313, 42, 295), (2, 20, 2080768, 41, 296), (2, 7, 134186745, 40, 297), (2, 7, 58728697, 39, 298), (2, 7, 14688505, 38, 299), (2, 7, 237817, 37, 300), (2, 7, 57593, 36, 301), (2, 7, 100671737, 35, 302), (2, 7, 33562873, 34, 303), (2, 7, 8397049, 33, 304), (2, 7, 2105593, 32, 305), (2, 7, 139513, 31, 306), (2, 7, 41209, 30, 307), (2, 7, 9465, 29, 308), (2, 7, 8953, 28, 309), (2, 7, 8441, 27, 310), (2, 21, 4177920, 26, 311), (2, 2, 134202886, 25, 312), (2, 8, 134187001, 24, 313), (2, 8, 58728953, 23, 314), (2, 8, 14688761, 22, 315), (2, 8, 238073, 21, 316), (2, 8, 57849, 20, 317), (2, 8, 100671993, 19, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 33563129, 18, 319), (2, 8, 8397305, 17, 320), (2, 8, 2105849, 16, 321), (2, 8, 139769, 15, 322), (2, 8, 41465, 14, 323), (2, 8, 9721, 13, 324), (2, 8, 9209, 12, 325), (2, 8, 8697, 11, 326), (2, 22, 8372224, 10, 327), (2, 23, 16760832, 9, 328), (2, 24, 33538048, 8, 329), (2, 25, 67092480, 7, 330), (2, 26, 134201344, 6, 331), (2, 1, 28674, 5, 332), (2, 1, 134207970, 4, 333), (2, 9, 29186, 3, 334), (2, 9, 134208482, 2, 335), (2, 10, 30210, 1, 336), (2, 10, 134209506, 0, 337)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 27) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 27) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 27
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
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 27) (hI : Inv m d)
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
    (List.range 27).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 27).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 27).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 27) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 27, (∀ w ∈ m x, w < 27 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 171 338 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 171 338 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31206

theorem PEqualNP.Outside.L_lib_31206 : let N : List (List ℕ) := [[1, 3], [2, 9], [0, 11], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 2], [0, 12], [1, 13], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31206.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
