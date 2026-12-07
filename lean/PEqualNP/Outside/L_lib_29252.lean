import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29252

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [6, 7], [7, 18], [8, 9], [9, 19], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [7, 8], [9, 10], [0, 1]]

def dom0 : List Nat := [2091006, 2088953, 2047995, 2031591, 1966031, 2096927, 1834815, 2096255, 1572095, 2095614, 1047550, 4102, 2093049, 2088947, 32792, 2064359, 2031567, 1965983, 1834623, 1571327, 1048572]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 21) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 21 ∧ s.testBit y = true}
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
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1983828, 113323, 0, 0), (0, 1985876, 111275, 0, 0), (0, 1987924, 109227, 0, 0), (0, 2016596, 80555, 0, 0), (0, 935252, 1161899, 0, 0), (0, 937300, 1159851, 0, 0), (0, 939348, 1157803, 0, 0), (0, 968020, 1129131, 0, 0), (0, 19445, 1684490, 0, 0), (0, 21493, 1682442, 0, 0), (0, 19189, 1946890, 0, 0), (0, 19125, 2078026, 0, 0), (0, 35829, 1668106, 0, 0), (0, 934228, 1162923, 0, 0), (0, 940375, 1156776, 0, 0), (0, 966996, 1130155, 0, 0), (0, 1984853, 112298, 0, 0), (0, 409940, 1687211, 0, 0), (0, 416087, 1681064, 0, 0), (0, 442708, 1654443, 0, 0), (0, 1460565, 636586, 0, 0), (0, 2016606, 72353, 0, 0), (0, 1983830, 113321, 0, 0), (0, 2000214, 96937, 0, 0), (0, 409684, 1687467, 0, 0), (0, 415831, 1681320, 0, 0), (0, 442452, 1654699, 0, 0), (0, 412245, 1684906, 0, 0), (0, 413269, 1683882, 0, 0), (0, 936533, 1160618, 0, 0), (0, 1465943, 631208, 0, 0), (0, 2016606, 66209, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1983830, 107177, 0, 0), (0, 2000214, 90793, 0, 0), (0, 24590, 2072561, 0, 0), (0, 26638, 2070513, 0, 0), (0, 57358, 2039793, 0, 0), (0, 147540, 1949611, 0, 0), (0, 153687, 1943464, 0, 0), (0, 180308, 1916843, 0, 0), (0, 150101, 1947050, 0, 0), (0, 151125, 1946026, 0, 0), (0, 674389, 1422762, 0, 0), (0, 1203799, 893352, 0, 0), (0, 2016607, 66208, 0, 0), (0, 1983831, 107176, 0, 0), (0, 937301, 1159850, 0, 0), (0, 936948, 1160203, 0, 0), (0, 939349, 1157802, 0, 0), (0, 2000215, 90792, 0, 0), (0, 147476, 1949675, 0, 0), (0, 153623, 1943528, 0, 0), (0, 180244, 1916907, 0, 0), (0, 150421, 1946730, 0, 0), (0, 151061, 1946090, 0, 0), (0, 412309, 1684842, 0, 0), (0, 674325, 1422826, 0, 0), (0, 1203735, 893416, 0, 0), (0, 16404, 2080747, 0, 0), (0, 1988589, 98320, 0, 0), (0, 22551, 2074600, 0, 0), (0, 19349, 2077802, 0, 0), (0, 19989, 2077162, 0, 0), (0, 281237, 1815914, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 543253, 1553898, 0, 0), (0, 1072663, 1024488, 0, 0), (0, 847197, 197280, 0, 0), (0, 1893726, 203425, 0, 0), (0, 1893726, 197281, 0, 0), (0, 844636, 196768, 0, 0), (0, 934740, 1162411, 0, 0), (0, 412501, 1684650, 0, 0), (0, 278772, 1818379, 0, 0), (0, 951124, 1146027, 0, 0), (0, 319708, 196640, 0, 0), (0, 409812, 1687339, 0, 0), (0, 150485, 1946666, 0, 0), (0, 16436, 2080715, 0, 0), (0, 426196, 1670955, 0, 0), (0, 6, 2097145, 0, 0), (0, 2052, 2095099, 0, 0), (0, 4100, 2093051, 0, 0), (0, 8196, 2088955, 0, 0), (0, 2053, 2095098, 0, 0), (0, 265189, 1831962, 0, 0), (0, 3589, 2093562, 0, 0), (0, 133797, 1963354, 0, 0), (0, 526853, 1570298, 0, 0), (0, 1056263, 1040888, 0, 0), (0, 32772, 2064379, 0, 0), (0, 49156, 2047995, 0, 0), (0, 49158, 2047993, 0, 0), (0, 51204, 2045947, 0, 0), (0, 53252, 2043899, 0, 0), (0, 57350, 2039801, 0, 0), (0, 51205, 2045946, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 314341, 1782810, 0, 0), (0, 52741, 2044410, 0, 0), (0, 182949, 1914202, 0, 0), (0, 576005, 1521146, 0, 0), (0, 1105415, 991736, 0, 0), (0, 57372, 2039777, 0, 0), (0, 57372, 984032, 0, 0), (0, 57372, 2033632, 0, 0), (0, 57372, 983520, 0, 0), (0, 57372, 458976, 0, 0), (0, 57372, 458848, 0, 0), (0, 57372, 2033633, 0, 0), (0, 57372, 985056, 0, 0), (0, 57372, 459232, 0, 0), (0, 57372, 196704, 0, 0), (0, 57372, 2039779, 0, 0), (0, 24604, 2072547, 0, 0), (0, 25934, 2071217, 0, 0), (0, 157006, 1940145, 0, 0), (0, 1856173, 229392, 0, 0), (0, 286734, 1810417, 0, 0), (0, 548878, 1548273, 0, 0), (0, 1073166, 1023985, 0, 0), (0, 21165, 2067794, 0, 0), (0, 37549, 2051410, 0, 0), (0, 24596, 2072555, 0, 0), (0, 155668, 1941483, 0, 0), (0, 417876, 1679275, 0, 0), (0, 942420, 1154731, 0, 0), (0, 1992020, 105131, 0, 0), (0, 155732, 1941419, 0, 0), (0, 418132, 1679019, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 943444, 1153707, 0, 0), (0, 49180, 2047971, 0, 0), (0, 4781, 2092370, 0, 0), (0, 16412, 2080739, 0, 0), (0, 37549, 2059602, 0, 0), (2, 13, 2080739, 131, 132), (2, 2, 4781, 130, 133), (2, 13, 2047971, 129, 134), (2, 10, 943444, 128, 135), (2, 8, 418132, 127, 136), (2, 6, 155732, 126, 137), (2, 20, 1992020, 125, 138), (2, 19, 942420, 124, 139), (2, 18, 417876, 123, 140), (2, 17, 155668, 122, 141), (2, 4, 24596, 121, 142), (2, 1, 2051410, 120, 143), (2, 1, 2067794, 119, 144), (2, 3, 1073166, 118, 145), (2, 3, 548878, 117, 146), (2, 3, 286734, 116, 147), (2, 17, 229392, 115, 148), (2, 3, 157006, 114, 149), (2, 3, 25934, 113, 150), (2, 1, 2072547, 112, 151), (2, 1, 2039779, 111, 152), (2, 6, 196704, 110, 153), (2, 8, 459232, 109, 154), (2, 10, 985056, 108, 155), (2, 0, 2033633, 107, 156), (2, 18, 458848, 106, 157), (2, 7, 458976, 105, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 983520, 104, 159), (2, 20, 2033632, 103, 160), (2, 9, 984032, 102, 161), (2, 12, 2039777, 101, 162), (0, 188444, 1908705, 0, 0), (0, 188444, 852960, 0, 0), (0, 188444, 1902560, 0, 0), (0, 188444, 852448, 0, 0), (0, 188444, 327904, 0, 0), (0, 188444, 327776, 0, 0), (0, 319580, 722848, 0, 0), (0, 319580, 197024, 0, 0), (0, 188444, 65632, 0, 0), (0, 58718, 2032289, 0, 0), (0, 581980, 1509025, 0, 0), (0, 319580, 1771425, 0, 0), (0, 188444, 1902561, 0, 0), (0, 1107292, 989859, 0, 0), (0, 581980, 1515171, 0, 0), (0, 319580, 1777571, 0, 0), (0, 188444, 1908707, 0, 0), (0, 1074524, 1022627, 0, 0), (0, 155662, 1941489, 0, 0), (0, 286804, 1810347, 0, 0), (0, 811348, 1285803, 0, 0), (0, 1860948, 236203, 0, 0), (0, 24660, 2072491, 0, 0), (0, 287060, 1810091, 0, 0), (0, 812372, 1284779, 0, 0), (0, 1099100, 998051, 0, 0), (0, 573788, 1523363, 0, 0), (0, 311388, 1785763, 0, 0)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 180252, 1916899, 0, 0), (0, 1066332, 1030819, 0, 0), (2, 13, 1030819, 193, 132), (2, 13, 1916899, 192, 194), (2, 13, 1785763, 191, 195), (2, 13, 1523363, 190, 196), (2, 2, 4781, 130, 197), (2, 13, 998051, 189, 198), (2, 10, 812372, 188, 199), (2, 8, 287060, 187, 200), (2, 6, 24660, 186, 201), (2, 20, 1860948, 185, 202), (2, 19, 811348, 184, 203), (2, 18, 286804, 183, 204), (2, 17, 155668, 122, 205), (2, 1, 2051410, 120, 206), (2, 1, 2067794, 119, 207), (2, 3, 1073166, 118, 208), (2, 3, 548878, 117, 209), (2, 3, 286734, 116, 210), (2, 3, 155662, 182, 211), (2, 3, 25934, 113, 212), (2, 1, 1022627, 181, 213), (2, 1, 1908707, 180, 214), (2, 1, 1777571, 179, 215), (2, 1, 1515171, 178, 216), (2, 1, 989859, 177, 217), (2, 0, 1902561, 176, 218), (2, 0, 1771425, 175, 219), (2, 0, 1509025, 174, 220), (2, 0, 2032289, 173, 221), (2, 6, 65632, 172, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 197024, 171, 223), (2, 10, 722848, 170, 224), (2, 18, 327776, 169, 225), (2, 7, 327904, 168, 226), (2, 19, 852448, 167, 227), (2, 20, 1902560, 166, 228), (2, 9, 852960, 165, 229), (2, 12, 1908705, 164, 230), (0, 1867759, 229392, 0, 0), (0, 155694, 1941457, 0, 0), (0, 150477, 98352, 0, 0), (2, 5, 155694, 233, 234), (2, 3, 1867759, 232, 235), (2, 17, 1244703, 231, 236), (2, 4, 1113119, 163, 237), (2, 15, 1105415, 100, 238), (2, 15, 576005, 99, 239), (2, 15, 182949, 98, 240), (2, 15, 52741, 97, 241), (2, 15, 314341, 96, 242), (2, 15, 51205, 95, 243), (2, 15, 57350, 94, 244), (2, 15, 53252, 93, 245), (2, 15, 51204, 92, 246), (2, 15, 49158, 91, 247), (2, 15, 49156, 90, 248), (2, 15, 32772, 89, 249), (2, 2, 1056263, 88, 250), (2, 2, 526853, 87, 251), (2, 2, 133797, 86, 252), (2, 2, 3589, 85, 253), (2, 2, 265189, 84, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 2053, 83, 255), (2, 2, 8196, 82, 256), (2, 2, 4100, 81, 257), (2, 2, 2052, 80, 258), (2, 2, 6, 79, 259), (2, 5, 1670955, 78, 260), (2, 16, 2080715, 77, 261), (2, 5, 1946666, 76, 262), (2, 5, 1687339, 75, 263), (2, 5, 196640, 74, 264), (2, 7, 1146027, 73, 265), (2, 16, 1818379, 72, 266), (2, 7, 1684650, 71, 267), (2, 7, 1162411, 70, 268), (2, 7, 196768, 69, 269), (2, 0, 197281, 68, 270), (2, 12, 203425, 67, 271), (2, 9, 197280, 66, 272), (2, 4, 1072663, 65, 273), (2, 4, 543253, 64, 274), (2, 4, 281237, 63, 275), (2, 4, 19989, 62, 276), (2, 4, 19349, 61, 277), (2, 4, 22551, 60, 278), (2, 4, 98320, 59, 279), (2, 4, 16404, 58, 280), (2, 17, 1203735, 57, 281), (2, 17, 674325, 56, 282), (2, 17, 412309, 55, 283), (2, 17, 151061, 54, 284), (2, 17, 150421, 53, 285), (2, 17, 180244, 52, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 153623, 51, 287), (2, 17, 147476, 50, 288), (2, 9, 90792, 49, 289), (2, 9, 1157802, 48, 290), (2, 16, 1160203, 47, 291), (2, 9, 1159850, 46, 292), (2, 9, 107176, 45, 293), (2, 9, 66208, 44, 294), (2, 6, 1203799, 43, 295), (2, 6, 674389, 42, 296), (2, 6, 151125, 41, 297), (2, 6, 150101, 40, 298), (2, 6, 180308, 39, 299), (2, 6, 153687, 38, 300), (2, 6, 147540, 37, 301), (2, 3, 57358, 36, 302), (2, 3, 26638, 35, 303), (2, 3, 24590, 34, 304), (2, 0, 90793, 33, 305), (2, 0, 107177, 32, 306), (2, 0, 66209, 31, 307), (2, 18, 1465943, 30, 308), (2, 18, 936533, 29, 309), (2, 18, 413269, 28, 310), (2, 18, 412245, 27, 311), (2, 18, 442452, 26, 312), (2, 18, 415831, 25, 313), (2, 18, 409684, 24, 314), (2, 12, 96937, 23, 315), (2, 12, 113321, 22, 316), (2, 12, 72353, 21, 317), (2, 8, 1460565, 20, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 442708, 19, 319), (2, 8, 416087, 18, 320), (2, 8, 409940, 17, 321), (2, 19, 1984853, 16, 322), (2, 19, 966996, 15, 323), (2, 19, 940375, 14, 324), (2, 19, 934228, 13, 325), (2, 16, 1668106, 12, 326), (2, 16, 2078026, 11, 327), (2, 16, 1946890, 10, 328), (2, 16, 1682442, 9, 329), (2, 16, 1684490, 8, 330), (2, 10, 968020, 7, 331), (2, 10, 939348, 6, 332), (2, 10, 937300, 5, 333), (2, 10, 935252, 4, 334), (2, 20, 2016596, 3, 335), (2, 20, 1987924, 2, 336), (2, 20, 1985876, 1, 337), (2, 20, 1983828, 0, 338)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 21) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 21) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 21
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
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 21) (hI : Inv m d)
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
    (List.range 21).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 21).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 21).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 21) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 21, (∀ w ∈ m x, w < 21 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 143 339 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 143 339 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29252

theorem PEqualNP.Outside.L_lib_29252 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [6, 7], [7, 18], [8, 9], [9, 19], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [7, 8], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29252.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
