import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30119

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 93, 0, 0, 93, 27, 93, 63, 69, 93, 0, 94, 93, 93]), (13, [0, 0, 95, 96, 97, 97, 97, 2, 98, 25, 26, 99, 100, 0]), (12, [101, 101, 102, 103, 104, 0, 0, 3, 105, 101, 101, 106, 0, 14]), (8, [107, 0, 0, 108, 4, 109, 110, 111, 0, 112, 113, 13, 114, 115]), (5, [0, 5, 116, 117, 118, 0, 0, 119, 120, 8, 11, 121, 122, 123]), (0, [0, 0, 124, 6, 125, 7, 125, 0, 126, 127, 128, 129, 125, 130]), (11, [131, 132, 132, 0, 0, 133, 134, 132, 132, 132, 132, 0, 135, 136]), (11, [131, 137, 137, 0, 0, 138, 139, 137, 137, 137, 137, 0, 140, 141]), (1, [142, 0, 0, 9, 143, 10, 144, 145, 145, 0, 146, 147, 148, 149]), (11, [150, 151, 152, 0, 0, 153, 154, 152, 152, 155, 156, 0, 157, 158]), (11, [159, 151, 160, 0, 0, 138, 161, 160, 160, 162, 163, 0, 164, 165]), (11, [166, 167, 168, 0, 0, 138, 169, 168, 168, 167, 12, 0, 170, 171]), (9, [172, 172, 0, 173, 172, 172, 174, 175, 175, 0, 0, 176, 177, 178]), (2, [179, 180, 0, 0, 180, 181, 182, 183, 183, 184, 185, 0, 186, 187]), (8, [107, 0, 0, 108, 15, 109, 110, 111, 0, 112, 113, 24, 114, 115]), (5, [0, 16, 116, 117, 118, 0, 0, 119, 120, 19, 22, 121, 122, 123]), (0, [0, 0, 124, 17, 125, 18, 125, 0, 126, 127, 128, 129, 125, 130]), (11, [131, 132, 132, 0, 0, 133, 134, 132, 132, 132, 132, 0, 135, 136]), (11, [131, 137, 137, 0, 0, 138, 139, 137, 137, 137, 137, 0, 140, 141]), (1, [142, 0, 0, 20, 143, 21, 144, 145, 145, 0, 146, 147, 148, 149]), (11, [150, 151, 152, 0, 0, 153, 154, 152, 152, 155, 156, 0, 157, 158]), (11, [159, 151, 160, 0, 0, 138, 161, 160, 160, 162, 163, 0, 164, 165]), (11, [166, 167, 168, 0, 0, 138, 169, 168, 168, 167, 23, 0, 170, 171]), (9, [172, 172, 0, 173, 172, 172, 174, 175, 175, 0, 0, 176, 177, 178]), (2, [179, 180, 0, 0, 180, 181, 182, 183, 183, 184, 185, 0, 186, 187]), (1, [188, 0, 0, 189, 190, 191, 190, 192, 192, 0, 193, 194, 190, 190]), (9, [195, 196, 0, 197, 198, 199, 198, 196, 196, 0, 0, 200, 198, 198]), (13, [0, 0, 201, 202, 203, 28, 203, 47, 204, 61, 62, 205, 203, 0]), (9, [206, 207, 0, 29, 198, 38, 198, 207, 207, 0, 0, 200, 198, 198]), (3, [208, 209, 210, 0, 0, 0, 30, 210, 210, 209, 209, 210, 33, 35]), (5, [0, 211, 212, 31, 213, 0, 0, 32, 214, 215, 216, 217, 218, 219]), (11, [220, 221, 221, 0, 0, 222, 223, 221, 221, 221, 221, 0, 224, 225])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 226, 227, 228, 228, 125, 0, 229, 230, 231, 232, 233, 130]), (12, [234, 235, 236, 236, 104, 0, 0, 236, 236, 235, 235, 236, 0, 34]), (6, [0, 237, 238, 238, 239, 239, 0, 238, 238, 240, 241, 238, 238, 0]), (6, [0, 242, 243, 244, 245, 245, 0, 36, 246, 247, 248, 249, 250, 0]), (11, [251, 252, 253, 0, 0, 222, 254, 253, 253, 252, 173, 0, 255, 37]), (5, [0, 256, 257, 225, 258, 0, 0, 259, 260, 261, 262, 263, 264, 259]), (3, [208, 209, 265, 0, 0, 0, 39, 265, 265, 209, 266, 265, 42, 44]), (5, [0, 267, 212, 40, 213, 0, 0, 41, 214, 268, 216, 217, 218, 219]), (11, [220, 221, 221, 0, 0, 138, 223, 221, 221, 221, 221, 0, 224, 225]), (0, [0, 0, 226, 227, 228, 228, 125, 0, 229, 269, 231, 232, 233, 130]), (12, [234, 235, 270, 270, 104, 0, 0, 270, 270, 235, 271, 270, 0, 43]), (6, [0, 272, 273, 273, 239, 239, 0, 273, 273, 274, 275, 273, 273, 0]), (6, [0, 276, 243, 244, 245, 245, 0, 45, 246, 277, 248, 249, 250, 0]), (11, [251, 252, 278, 0, 0, 138, 279, 278, 278, 252, 172, 0, 280, 46]), (5, [0, 281, 257, 225, 258, 0, 0, 282, 260, 283, 262, 263, 264, 282]), (8, [107, 0, 0, 108, 48, 109, 110, 111, 0, 284, 285, 60, 114, 115]), (3, [286, 49, 210, 0, 0, 0, 287, 210, 210, 51, 55, 210, 288, 289]), (0, [0, 0, 290, 50, 291, 291, 292, 0, 293, 294, 295, 296, 297, 298]), (11, [299, 132, 132, 0, 0, 138, 134, 132, 132, 132, 132, 0, 135, 136]), (0, [0, 0, 290, 52, 291, 291, 292, 0, 293, 53, 295, 296, 297, 298]), (11, [299, 132, 132, 0, 0, 138, 134, 132, 132, 132, 132, 0, 135, 136]), (1, [300, 0, 0, 54, 300, 300, 301, 302, 302, 0, 303, 304, 305, 306]), (11, [307, 308, 152, 0, 0, 309, 154, 152, 152, 155, 156, 0, 157, 158]), (0, [0, 0, 290, 56, 291, 291, 292, 0, 293, 57, 58, 296, 297, 298]), (11, [299, 132, 132, 0, 0, 138, 134, 132, 132, 132, 132, 0, 135, 136]), (1, [310, 0, 0, 311, 310, 310, 312, 302, 302, 0, 311, 313, 314, 315]), (9, [266, 316, 0, 59, 266, 266, 317, 316, 316, 0, 0, 318, 319, 320]), (11, [321, 322, 322, 0, 0, 323, 324, 322, 322, 322, 173, 0, 325, 326]), (2, [327, 180, 0, 0, 180, 181, 182, 183, 183, 184, 185, 0, 186, 187]), (1, [328, 0, 0, 189, 190, 191, 190, 329, 329, 0, 330, 194, 190, 190]), (9, [331, 332, 0, 197, 198, 199, 198, 332, 332, 0, 0, 200, 198, 198]), (0, [0, 0, 333, 334, 335, 335, 336, 0, 337, 64, 67, 338, 339, 340])]
private def br_2 : List (Nat × List Nat) := [(11, [166, 341, 342, 0, 0, 138, 343, 342, 342, 65, 66, 0, 344, 345]), (1, [162, 0, 0, 155, 162, 162, 346, 347, 347, 0, 348, 349, 350, 351]), (1, [163, 0, 0, 156, 163, 163, 352, 347, 347, 0, 353, 354, 355, 356]), (11, [166, 357, 342, 0, 0, 138, 358, 342, 342, 357, 68, 0, 359, 360]), (9, [172, 172, 0, 173, 172, 172, 174, 361, 361, 0, 0, 362, 177, 178]), (0, [0, 0, 333, 334, 335, 335, 336, 0, 70, 88, 91, 338, 339, 340]), (5, [0, 363, 364, 365, 366, 0, 0, 363, 71, 363, 363, 367, 368, 369]), (3, [370, 371, 72, 0, 0, 0, 229, 371, 73, 371, 371, 85, 372, 373]), (8, [293, 0, 0, 374, 375, 375, 376, 111, 0, 377, 378, 379, 380, 381]), (7, [382, 0, 383, 384, 74, 385, 386, 0, 0, 387, 388, 389, 390, 391]), (9, [265, 265, 0, 75, 265, 265, 392, 393, 80, 0, 0, 394, 395, 396]), (13, [0, 0, 397, 398, 209, 209, 209, 76, 399, 79, 400, 401, 402, 0]), (8, [107, 0, 0, 403, 77, 404, 110, 111, 0, 377, 378, 78, 114, 115]), (11, [405, 406, 406, 0, 0, 407, 408, 406, 253, 406, 406, 0, 409, 410]), (2, [411, 411, 0, 0, 411, 411, 412, 413, 413, 414, 415, 0, 416, 417]), (1, [418, 0, 0, 419, 418, 418, 420, 421, 422, 0, 423, 424, 425, 426]), (13, [0, 0, 397, 398, 209, 209, 209, 81, 399, 84, 196, 401, 402, 0]), (8, [107, 0, 0, 403, 82, 404, 110, 111, 0, 377, 378, 83, 114, 115]), (11, [405, 406, 406, 0, 0, 427, 408, 406, 342, 406, 406, 0, 409, 410]), (2, [411, 411, 0, 0, 411, 411, 412, 428, 428, 414, 415, 0, 416, 417]), (1, [418, 0, 0, 419, 418, 418, 420, 421, 192, 0, 429, 424, 425, 426]), (7, [382, 0, 430, 431, 86, 385, 386, 0, 0, 387, 388, 431, 390, 391]), (8, [293, 0, 0, 374, 375, 375, 376, 111, 0, 377, 378, 87, 380, 381]), (2, [411, 411, 0, 0, 411, 411, 412, 428, 428, 414, 415, 0, 416, 417]), (11, [166, 341, 342, 0, 0, 138, 343, 342, 342, 89, 90, 0, 344, 345]), (1, [162, 0, 0, 155, 162, 162, 346, 347, 347, 0, 348, 349, 350, 351]), (1, [163, 0, 0, 156, 163, 163, 352, 347, 347, 0, 353, 354, 355, 356]), (11, [166, 357, 342, 0, 0, 138, 358, 342, 342, 357, 92, 0, 359, 360]), (9, [172, 172, 0, 173, 172, 172, 174, 361, 361, 0, 0, 362, 177, 178])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(13906, 2477), (15954, 429), (8316, 1923), (8312, 1923), (8304, 1923), (8572, 1667), (10352, 1923), (12400, 1923), (5651, 10732), (4124, 1923), (4120, 1923), (4112, 12271), (4380, 1667), (6160, 10223), (8318, 385), (14422, 425), (12382, 417), (63, 8640), (63, 384), (8318, 1921), (8318, 1409), (63, 12736), (63, 8576), (60, 1923), (56, 1923), (48, 1923), (5715, 2476), (304, 1667), (2096, 1923), (4144, 1923), (5715, 10668), (6229, 1962)]
private def lf_1 : List (Nat × Nat) := [(4177, 4014), (4433, 3758), (5713, 2478), (5201, 2990), (6225, 1966), (12369, 4014), (1594, 2437), (57, 3974), (4185, 4006), (57, 12230), (57, 16326), (57, 12166), (49, 3974), (13914, 2469), (49, 12230), (49, 16326), (49, 12166), (572, 387), (4179, 4012), (572, 8643), (572, 386), (572, 1411), (6227, 1964), (572, 12739), (572, 8579), (8314, 2437), (1592, 2438), (59, 2436), (4187, 4004), (59, 10692), (59, 3972), (59, 3460)]
private def lf_2 : List (Nat × Nat) := [(59, 14788), (59, 10628), (8306, 2437), (51, 2436), (51, 10692), (51, 3972), (51, 3460), (51, 14788), (51, 10628), (9850, 2437), (1080, 2950), (1587, 2436), (1587, 10692), (1587, 14788), (1587, 10628), (563, 3460), (571, 3460), (627, 3460), (1080, 898), (6739, 1452), (4659, 3460), (8755, 3460), (9850, 389), (12374, 2473), (13914, 421), (1587, 8644), (1587, 388), (12886, 2473), (13398, 2473), (1587, 12740), (1587, 8580), (8828, 387)]
private def lf_3 : List (Nat × Nat) := [(14932, 427), (12370, 2477), (12892, 419), (8828, 386), (8828, 1411), (14418, 429), (9336, 899), (9336, 898), (15444, 939), (12882, 2477), (13400, 931), (14930, 429), (12380, 1955), (12376, 1955), (12368, 4015), (12636, 1699), (14416, 1967), (8304, 899), (8304, 898), (8304, 3983), (8304, 3982), (1587, 2444), (1586, 10701), (2100, 10187), (48, 12239), (2356, 9931), (1584, 10703), (1072, 11215), (2096, 10191), (4144, 12239), (8240, 4047), (56, 3975)]
private def lf_4 : List (Nat × Nat) := [(56, 3974), (12890, 2469), (56, 12231), (56, 16327), (56, 12167), (2101, 10186), (4185, 1954), (49, 12238), (2357, 9930), (1585, 10702), (1073, 11214), (2097, 10190), (4145, 12238), (8304, 8079), (8304, 8078), (1587, 6540), (1650, 14733), (1587, 6604), (112, 16271), (1648, 14735), (1136, 15247), (1650, 10637), (2164, 10123), (4184, 1955), (112, 12175), (2420, 9867), (1648, 10639), (1136, 11151), (2160, 10127), (4208, 12175), (8304, 3975), (8304, 3974)]
private def lf_5 : List (Nat × Nat) := [(571, 2436), (571, 2500), (571, 6596), (570, 10629), (2100, 10123), (48, 12175), (4699, 10660), (2356, 9867), (568, 10631), (1072, 11151), (2096, 10127), (4144, 12175), (563, 2444), (563, 3468), (562, 10701), (560, 10703), (561, 10702), (563, 6540), (563, 7564), (626, 14733), (563, 6604), (624, 14735), (563, 7628), (626, 10637), (624, 10639), (563, 2436), (563, 2500), (563, 6596), (562, 10637), (5723, 10660), (560, 10639), (12382, 1953)]
private def lf_6 : List (Nat × Nat) := [(12382, 1441), (9842, 2445), (1587, 10700), (1587, 14796), (1587, 10636), (2101, 1930), (49, 3982), (113, 3982), (305, 3726), (1585, 2446), (1073, 2958), (2097, 1934), (4145, 3982), (8241, 3982), (9842, 2437), (51, 3980), (115, 3980), (1585, 386), (1075, 2956), (2099, 1932), (4147, 3980), (8243, 3980), (8314, 3973), (1585, 2438), (12378, 4005), (51, 3468), (2613, 1418), (115, 3468), (2099, 1420), (4147, 3468), (8243, 3468), (1073, 898)]
private def lf_7 : List (Nat × Nat) := [(1073, 9154), (2611, 1420), (1073, 13250), (1073, 9090), (8826, 3461), (1073, 2950), (12890, 3493), (1073, 11206), (1073, 15302), (1073, 11142), (9842, 389), (9840, 387), (9840, 386), (12892, 1443), (9328, 899), (9328, 898), (61, 1922), (57, 1922), (49, 1922), (113, 1922), (317, 1666), (2097, 1922), (4145, 1922), (8241, 1922), (1593, 2438), (1595, 2436), (1593, 10694), (1593, 14790), (1593, 10630), (115, 3972), (573, 386), (1083, 2948)]
private def lf_8 : List (Nat × Nat) := [(14418, 1965), (4147, 3972), (8243, 3972), (115, 3460), (573, 1410), (573, 3458), (4147, 3460), (8243, 3460), (1081, 2950), (1081, 11206), (1081, 15302), (1081, 11142), (1081, 898), (14930, 1453), (6485, 1706), (60, 1922), (56, 1922), (48, 1922), (2096, 1922), (4144, 1922), (6485, 9898), (2356, 1675), (2357, 1674), (2357, 14026), (2357, 9866), (6231, 424), (304, 3726), (369, 3726), (63, 1920), (63, 1408), (2353, 1678), (4401, 3726)]
private def lf_9 : List (Nat × Nat) := [(8497, 3726), (8318, 129), (14162, 2221), (14422, 169), (12382, 161), (318, 8385), (14422, 1705), (14422, 1193), (14162, 2217), (318, 12481), (318, 8321), (627, 2444), (317, 642), (2611, 396), (4659, 2444), (8755, 2444), (8316, 1922), (8312, 1922), (14676, 1707), (11380, 906), (10352, 1934), (12400, 3982), (2103, 392), (4191, 416), (304, 3719), (304, 3718), (4699, 2468), (304, 11975), (304, 16071), (304, 11911), (55, 2440), (119, 2440)]
private def lf_10 : List (Nat × Nat) := [(571, 388), (567, 2440), (1079, 2440), (4151, 2440), (8247, 2440), (51, 2444), (10868, 394), (115, 2444), (317, 130), (8824, 386), (8824, 1410), (2099, 396), (4147, 2444), (8243, 2444), (5723, 2468), (1595, 388), (8828, 1410), (1843, 2188), (1843, 2184)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 93 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 93
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

private def g_s1 : Graph := extend g_0 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 25 (extend g_s1 13 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 26 (extend g_s1 13 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8316) (b := 1923) sub' (by decide)
  · exact good_sound (a := 8312) (b := 1923) sub' (by decide)
  · exact good_sound (a := 8304) (b := 1923) sub' (by decide)
  · exact good_sound (a := 8304) (b := 1923) sub' (by decide)
  · exact good_sound (a := 8304) (b := 1923) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 8572) (b := 1667) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_1
  · exact sound deg 2 26 _ sub' cert_2
  · exact good_sound (a := 10352) (b := 1923) sub' (by decide)
  · exact good_sound (a := 12400) (b := 1923) sub' (by decide)
  · exact absurd rfl hne

private def g_s2 : Graph := extend g_0 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 28 (extend g_s2 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 47 (extend g_s2 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 61 (extend g_s2 13 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 62 (extend g_s2 13 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12380) (b := 1955) sub' (by decide)
  · exact good_sound (a := 12376) (b := 1955) sub' (by decide)
  · exact good_sound (a := 12368) (b := 4015) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_3
  · exact good_sound (a := 12368) (b := 4015) sub' (by decide)
  · exact sound deg 6 47 _ sub' cert_4
  · exact good_sound (a := 12636) (b := 1699) sub' (by decide)
  · exact sound deg 2 61 _ sub' cert_5
  · exact sound deg 2 62 _ sub' cert_6
  · exact good_sound (a := 14416) (b := 1967) sub' (by decide)
  · exact good_sound (a := 12368) (b := 4015) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 63 (extend g_0 10 7) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 10 8

private def g_s4 : Graph := extend g_s3 0 8

private def g_s5 : Graph := extend g_s4 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 72 (extend g_s5 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 73 (extend g_s5 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 85 (extend g_s5 3 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2356) (b := 1675) sub' (by decide)
  · exact good_sound (a := 2357) (b := 1674) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2357) (b := 9930) sub' (by decide)
  · exact good_sound (a := 2357) (b := 1674) sub' (by decide)
  · exact sound deg 6 73 _ sub' cert_9
  · exact good_sound (a := 2357) (b := 1674) sub' (by decide)
  · exact good_sound (a := 2357) (b := 1674) sub' (by decide)
  · exact sound deg 4 85 _ sub' cert_10
  · exact good_sound (a := 2357) (b := 14026) sub' (by decide)
  · exact good_sound (a := 2357) (b := 9866) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 6485) (b := 1706) sub' (by decide)
  · exact good_sound (a := 60) (b := 1922) sub' (by decide)
  · exact good_sound (a := 56) (b := 1922) sub' (by decide)
  · exact good_sound (a := 48) (b := 1922) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6485) (b := 1706) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 6485) (b := 1706) sub' (by decide)
  · exact good_sound (a := 6485) (b := 1706) sub' (by decide)
  · exact good_sound (a := 2096) (b := 1922) sub' (by decide)
  · exact good_sound (a := 4144) (b := 1922) sub' (by decide)
  · exact good_sound (a := 6485) (b := 9898) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 88 (extend g_s3 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 91 (extend g_s3 0 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 61) (b := 1922) sub' (by decide)
  · exact good_sound (a := 57) (b := 1922) sub' (by decide)
  · exact good_sound (a := 49) (b := 1922) sub' (by decide)
  · exact good_sound (a := 49) (b := 1922) sub' (by decide)
  · exact good_sound (a := 113) (b := 1922) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact sound deg 3 88 _ sub' cert_11
  · exact sound deg 3 91 _ sub' cert_12
  · exact good_sound (a := 2097) (b := 1922) sub' (by decide)
  · exact good_sound (a := 4145) (b := 1922) sub' (by decide)
  · exact good_sound (a := 8241) (b := 1922) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 13906) (b := 2477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13906) (b := 2477) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 13906) (b := 2477) sub' (by decide)
  · exact sound deg 4 63 _ sub' cert_7
  · exact node_3 deg sub'
  · exact good_sound (a := 13906) (b := 2477) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15954) (b := 429) sub' (by decide)
  · exact good_sound (a := 13906) (b := 2477) sub' (by decide)
  · exact good_sound (a := 13906) (b := 2477) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30119

theorem PEqualNP.Outside.L_lib_30119 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30119.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
