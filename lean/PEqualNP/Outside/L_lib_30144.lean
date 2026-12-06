import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30144

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 12], [2, 3], [3, 4], [4, 9], [5, 6], [0, 6], [0, 11], [2, 8], [1, 2], [4, 10], [4, 5], [0, 1], [1, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [118, 0, 0, 119, 1, 120, 48, 121, 0, 122, 123, 79, 121]), (5, [0, 124, 125, 125, 2, 0, 0, 3, 13, 125, 125, 126, 23]), (10, [127, 128, 129, 129, 0, 0, 130, 131, 131, 129, 0, 132, 131]), (2, [133, 134, 0, 0, 0, 135, 136, 137, 138, 139, 140, 141, 4]), (10, [127, 128, 129, 129, 0, 0, 130, 5, 142, 129, 0, 132, 143]), (12, [144, 0, 6, 145, 146, 147, 148, 0, 149, 150, 151, 152, 0]), (9, [153, 154, 155, 155, 0, 7, 156, 10, 157, 0, 0, 158, 159]), (1, [160, 0, 0, 0, 161, 162, 163, 8, 164, 9, 165, 166, 167]), (11, [0, 0, 168, 168, 168, 168, 168, 169, 169, 170, 171, 0, 169]), (3, [172, 173, 174, 0, 0, 175, 176, 177, 178, 0, 179, 180, 181]), (1, [160, 0, 0, 0, 182, 183, 163, 11, 164, 12, 184, 166, 167]), (11, [0, 0, 168, 168, 168, 168, 168, 185, 185, 170, 171, 0, 185]), (3, [172, 173, 174, 0, 0, 175, 176, 177, 178, 0, 179, 180, 181]), (2, [133, 134, 0, 0, 0, 186, 136, 187, 138, 188, 189, 141, 14]), (7, [190, 15, 0, 191, 192, 193, 194, 0, 0, 195, 196, 197, 198]), (10, [127, 128, 129, 129, 0, 0, 130, 199, 16, 129, 0, 132, 199]), (9, [153, 154, 155, 155, 0, 17, 156, 200, 20, 0, 0, 158, 200]), (1, [201, 0, 0, 0, 202, 203, 204, 205, 18, 19, 206, 207, 205]), (11, [0, 0, 168, 168, 168, 168, 168, 208, 169, 170, 171, 0, 169]), (3, [172, 173, 174, 0, 0, 209, 176, 210, 211, 0, 212, 180, 213]), (1, [201, 0, 0, 0, 214, 215, 204, 205, 21, 22, 216, 207, 205]), (11, [0, 0, 168, 168, 168, 168, 168, 208, 185, 170, 171, 0, 185]), (3, [172, 173, 174, 0, 0, 209, 176, 210, 211, 0, 212, 180, 213]), (10, [127, 128, 129, 129, 0, 0, 130, 24, 31, 129, 0, 132, 43]), (12, [217, 0, 25, 218, 146, 219, 220, 0, 149, 221, 222, 223, 0]), (2, [133, 134, 0, 0, 0, 26, 136, 137, 138, 224, 225, 141, 27]), (11, [0, 0, 226, 227, 185, 226, 185, 185, 185, 228, 229, 0, 185]), (0, [0, 0, 230, 28, 230, 230, 231, 232, 233, 29, 30, 234, 0]), (1, [235, 0, 0, 0, 236, 237, 238, 239, 239, 240, 241, 242, 239]), (3, [172, 243, 244, 0, 0, 245, 176, 246, 246, 0, 247, 248, 246]), (9, [153, 249, 250, 250, 0, 251, 156, 252, 252, 0, 0, 253, 252]), (7, [254, 32, 0, 255, 256, 257, 258, 0, 0, 259, 260, 261, 262])]
private def br_1 : List (Nat × List Nat) := [(2, [133, 134, 0, 0, 0, 33, 136, 187, 263, 264, 265, 141, 34]), (11, [0, 0, 226, 227, 185, 226, 185, 185, 185, 228, 229, 0, 185]), (12, [217, 0, 35, 218, 266, 219, 267, 0, 39, 221, 222, 268, 0]), (0, [0, 0, 230, 36, 230, 230, 231, 269, 270, 37, 38, 234, 0]), (1, [271, 0, 0, 0, 272, 237, 238, 239, 239, 240, 241, 242, 239]), (3, [172, 243, 244, 0, 0, 245, 176, 246, 246, 0, 247, 248, 246]), (9, [153, 249, 250, 250, 0, 251, 156, 252, 252, 0, 0, 253, 252]), (0, [0, 0, 230, 40, 230, 230, 231, 269, 270, 41, 42, 234, 0]), (1, [271, 0, 0, 0, 272, 237, 238, 239, 239, 240, 241, 242, 239]), (3, [172, 243, 244, 0, 0, 245, 176, 273, 246, 0, 247, 248, 246]), (9, [153, 249, 250, 250, 0, 251, 156, 274, 252, 0, 0, 253, 252]), (0, [0, 0, 230, 44, 230, 230, 231, 275, 276, 46, 47, 234, 0]), (1, [45, 0, 0, 0, 277, 237, 238, 239, 239, 240, 241, 242, 239]), (11, [0, 0, 278, 278, 278, 278, 278, 279, 280, 281, 282, 0, 283]), (3, [172, 243, 244, 0, 0, 245, 176, 246, 246, 0, 247, 248, 246]), (9, [153, 249, 250, 250, 0, 251, 156, 252, 252, 0, 0, 253, 252]), (4, [49, 284, 285, 286, 0, 0, 0, 287, 288, 289, 290, 291, 50]), (11, [0, 0, 292, 293, 185, 294, 295, 295, 295, 296, 297, 0, 295]), (5, [0, 298, 299, 299, 299, 0, 0, 51, 53, 300, 301, 302, 56]), (10, [303, 304, 305, 305, 0, 0, 306, 52, 307, 305, 0, 308, 143]), (11, [0, 0, 226, 309, 185, 226, 310, 310, 310, 311, 312, 0, 310]), (7, [190, 54, 0, 191, 192, 193, 194, 0, 0, 195, 196, 197, 198]), (10, [313, 304, 305, 305, 0, 0, 314, 199, 55, 305, 0, 308, 199]), (11, [0, 0, 226, 309, 185, 226, 310, 310, 310, 311, 312, 0, 310]), (0, [0, 0, 315, 57, 315, 59, 315, 232, 233, 68, 72, 316, 0]), (1, [58, 0, 0, 0, 277, 237, 238, 238, 238, 317, 318, 238, 238]), (11, [0, 0, 278, 278, 278, 278, 319, 319, 319, 281, 282, 0, 319]), (2, [320, 321, 0, 0, 0, 320, 322, 137, 138, 323, 324, 325, 60]), (10, [61, 326, 327, 327, 0, 0, 328, 328, 328, 327, 0, 329, 328]), (9, [62, 330, 331, 331, 0, 65, 332, 332, 332, 0, 0, 333, 332]), (11, [0, 0, 334, 63, 335, 336, 319, 319, 319, 64, 337, 0, 319]), (1, [278, 0, 0, 0, 338, 339, 238, 238, 238, 340, 341, 238, 238])]
private def br_2 : List (Nat × List Nat) := [(3, [342, 243, 244, 0, 0, 343, 344, 344, 344, 0, 345, 346, 344]), (11, [0, 0, 334, 66, 347, 348, 319, 319, 319, 67, 349, 0, 319]), (1, [278, 0, 0, 0, 338, 339, 238, 238, 238, 340, 341, 238, 238]), (3, [342, 243, 244, 0, 0, 343, 344, 344, 344, 0, 345, 346, 344]), (2, [323, 350, 0, 0, 0, 323, 351, 137, 138, 323, 323, 352, 69]), (3, [70, 243, 244, 0, 0, 245, 353, 353, 353, 0, 354, 248, 353]), (11, [0, 0, 355, 71, 356, 357, 358, 358, 358, 342, 359, 0, 358]), (1, [278, 0, 0, 0, 277, 360, 361, 361, 361, 362, 363, 361, 361]), (2, [324, 364, 0, 0, 0, 324, 365, 137, 138, 323, 324, 366, 73]), (9, [74, 249, 250, 250, 0, 251, 367, 367, 367, 0, 0, 253, 367]), (3, [75, 368, 369, 0, 0, 370, 371, 371, 371, 0, 77, 372, 371]), (11, [0, 0, 373, 76, 356, 357, 358, 358, 358, 342, 359, 0, 358]), (1, [278, 0, 0, 0, 374, 375, 376, 376, 376, 377, 378, 376, 376]), (11, [0, 0, 373, 78, 335, 336, 310, 310, 310, 379, 337, 0, 310]), (1, [278, 0, 0, 0, 277, 378, 380, 380, 380, 381, 378, 380, 380]), (6, [0, 382, 383, 383, 383, 384, 0, 385, 386, 387, 388, 0, 80]), (4, [81, 389, 285, 390, 0, 0, 0, 287, 288, 391, 392, 82, 100]), (11, [0, 0, 292, 293, 185, 294, 295, 393, 393, 296, 297, 0, 393]), (7, [254, 83, 0, 191, 394, 193, 395, 0, 0, 195, 196, 96, 262]), (12, [217, 0, 84, 145, 396, 147, 397, 0, 89, 150, 151, 93, 0]), (5, [0, 398, 399, 399, 399, 0, 0, 85, 86, 400, 401, 87, 88]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (5, [0, 398, 399, 399, 399, 0, 0, 408, 90, 400, 401, 91, 92]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (5, [0, 398, 399, 399, 399, 0, 0, 152, 409, 400, 401, 94, 95]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405])]
private def br_3 : List (Nat × List Nat) := [(5, [0, 398, 399, 399, 399, 0, 0, 97, 197, 400, 401, 98, 99]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 402, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (7, [254, 101, 0, 191, 394, 193, 395, 0, 0, 195, 196, 114, 262]), (12, [217, 0, 102, 145, 396, 147, 397, 0, 107, 150, 151, 111, 0]), (5, [0, 398, 399, 399, 399, 0, 0, 103, 104, 400, 401, 105, 106]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (5, [0, 398, 399, 399, 399, 0, 0, 408, 108, 400, 401, 109, 110]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (5, [0, 398, 399, 399, 399, 0, 0, 152, 409, 400, 401, 112, 113]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (5, [0, 398, 399, 399, 399, 0, 0, 115, 197, 400, 401, 116, 117]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405]), (11, [0, 0, 292, 403, 185, 404, 310, 405, 405, 406, 407, 0, 405])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2174, 4481), (2134, 6057), (2142, 4513), (63, 4480), (2142, 6049), (2142, 5537), (1582, 6609), (1580, 6609), (3630, 4561), (1551, 4528), (1550, 6641), (1548, 6641), (1615, 4528), (52, 6026), (3598, 4593), (7, 4528), (6, 6641), (164, 7771), (71, 4528), (132, 7803), (260, 7803), (1700, 6235), (1188, 6747), (2054, 4593), (180, 5898), (180, 5642), (188, 4097), (2134, 5673), (1676, 6257), (2142, 4129), (188, 6209), (1676, 6513)]
private def lf_1 : List (Nat × Nat) := [(2142, 5665), (2142, 5153), (188, 6145), (527, 4528), (526, 6641), (524, 6641), (591, 4528), (180, 4874), (2574, 4593), (180, 4618), (188, 4099), (684, 6227), (1676, 6243), (188, 6211), (188, 4354), (684, 7251), (188, 6147), (188, 4098), (2172, 4482), (559, 6608), (2684, 4482), (3196, 4482), (15, 4528), (14, 6641), (12, 8179), (172, 7763), (79, 4528), (140, 7795), (268, 7795), (1164, 6771), (2062, 4593), (180, 4106)]
private def lf_2 : List (Nat × Nat) := [(652, 6259), (652, 6243), (652, 7283), (1583, 6608), (292, 7771), (132, 8059), (1828, 6235), (1316, 6747), (316, 4225), (2134, 5801), (1836, 6353), (2142, 4257), (316, 6337), (2142, 5793), (2142, 5281), (316, 6273), (316, 4224), (308, 5770), (308, 4746), (316, 4227), (812, 6355), (1804, 6371), (316, 6339), (316, 4226), (812, 7379), (316, 6275), (2300, 4354), (300, 7891), (140, 8051), (268, 7923), (1292, 6899), (308, 4234)]
private def lf_3 : List (Nat × Nat) := [(780, 6387), (780, 6371), (780, 7411), (2174, 4097), (87, 5672), (95, 4128), (1676, 6209), (95, 5664), (95, 5152), (1676, 6145), (1668, 6267), (1156, 6779), (2164, 6026), (39, 8152), (39, 8144), (39, 7632), (53, 6026), (117, 6026), (213, 5674), (341, 5674), (2101, 6026), (1676, 4099), (1676, 6259), (93, 4514), (61, 6594), (61, 4482), (61, 6018), (61, 5506), (61, 6530), (14, 8177), (12, 8177), (597, 4522)]
private def lf_4 : List (Nat × Nat) := [(565, 4490), (565, 5514), (2062, 6129), (526, 7665), (524, 7665), (1109, 5034), (1077, 5002), (2574, 5617), (2174, 4225), (87, 5800), (1804, 6385), (95, 4256), (1804, 6337), (95, 5792), (95, 5280), (1804, 6273), (63, 4224), (260, 7931), (1796, 6395), (1284, 6907), (1804, 6257), (1804, 6209), (1804, 6145), (181, 5898), (341, 5802), (1804, 4227), (1804, 6387), (140, 8049), (652, 7537), (181, 5642), (309, 5642), (1581, 6610)]
private def lf_5 : List (Nat × Nat) := [(2172, 4483), (2300, 4099), (2428, 4099), (2684, 4483), (3196, 4483), (1581, 6608), (30, 6593), (20, 8171), (28, 6593), (148, 7787), (276, 7787), (540, 6593), (1052, 6593), (2078, 4545), (2132, 6059), (23, 8168), (31, 6624), (31, 6592), (31, 8160), (31, 7648), (62, 6593), (60, 6593), (572, 6593), (1084, 6593), (2110, 4545), (180, 5643), (1550, 6593), (1548, 6593), (180, 7755), (180, 8011), (3598, 4545), (55, 8136)]
private def lf_6 : List (Nat × Nat) := [(63, 6592), (63, 8128), (63, 7616), (308, 5771), (308, 7883), (85, 6058), (2133, 6058), (93, 6050), (93, 5538), (61, 6592), (37, 8154), (6, 6625), (101, 6042), (1573, 6618), (1061, 7130), (2054, 4577), (1550, 6625), (1548, 6625), (53, 8138), (3598, 4577), (526, 6625), (524, 6625), (53, 7114), (2574, 4577), (2164, 6027), (527, 6640), (527, 6624), (527, 7664), (557, 6610), (2140, 4515), (2172, 6019), (2172, 5507)]
private def lf_7 : List (Nat × Nat) := [(15, 8176), (45, 8144), (53, 6602), (1039, 7152), (2062, 4577), (557, 6608), (1551, 6624), (557, 7632), (6, 8177), (1637, 4506), (2054, 6129), (565, 6602), (597, 5546), (2164, 4491), (15, 6640), (15, 6624), (15, 6592), (15, 7664), (605, 4514), (573, 6594), (2140, 6051), (605, 5538), (6, 7665), (1125, 5018), (2054, 5617), (1077, 7114), (14, 7665), (12, 7665), (1109, 4522), (1077, 6602), (2062, 5617), (2164, 5003)]
private def lf_8 : List (Nat × Nat) := [(1069, 6610), (1117, 4514), (1069, 6594), (1069, 7122), (2140, 5539), (1069, 7120), (1085, 6594), (2172, 4995), (126, 6529), (92, 6529), (124, 6529), (212, 5675), (340, 5675), (636, 6529), (1148, 6529), (30, 6529), (28, 6529), (540, 6529), (1052, 6529), (31, 6528), (1583, 4304), (63, 4288), (1583, 4176), (63, 4160), (62, 6529), (60, 6529), (572, 6529), (1084, 6529), (2068, 6123), (87, 8104), (95, 6560), (63, 6528)]
private def lf_9 : List (Nat × Nat) := [(95, 8096), (95, 7584), (188, 6401), (316, 6145)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 118 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 118
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 5 4) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s2 2 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 4528) sub' (by decide)
  · exact good_sound (a := 6) (b := 6641) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 164) (b := 7771) sub' (by decide)
  · exact good_sound (a := 71) (b := 4528) sub' (by decide)
  · exact good_sound (a := 132) (b := 7803) sub' (by decide)
  · exact good_sound (a := 260) (b := 7803) sub' (by decide)
  · exact good_sound (a := 1700) (b := 6235) sub' (by decide)
  · exact good_sound (a := 1188) (b := 6747) sub' (by decide)
  · exact good_sound (a := 2054) (b := 4593) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_1

private def g_s3 : Graph := extend g_s1 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 14 (extend g_s3 2 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 4528) sub' (by decide)
  · exact good_sound (a := 6) (b := 6641) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 292) (b := 7771) sub' (by decide)
  · exact good_sound (a := 71) (b := 4528) sub' (by decide)
  · exact good_sound (a := 132) (b := 8059) sub' (by decide)
  · exact good_sound (a := 260) (b := 7803) sub' (by decide)
  · exact good_sound (a := 1828) (b := 6235) sub' (by decide)
  · exact good_sound (a := 1316) (b := 6747) sub' (by decide)
  · exact good_sound (a := 2054) (b := 4593) sub' (by decide)
  · exact sound deg 6 14 _ sub' cert_2

private def g_s4 : Graph := extend g_s1 5 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 24 (extend g_s4 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 31 (extend g_s4 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 43 (extend g_s4 10 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1551) (b := 4528) sub' (by decide)
  · exact good_sound (a := 1550) (b := 6641) sub' (by decide)
  · exact good_sound (a := 1548) (b := 6641) sub' (by decide)
  · exact good_sound (a := 1548) (b := 6641) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1615) (b := 4528) sub' (by decide)
  · exact sound deg 5 24 _ sub' cert_3
  · exact sound deg 6 31 _ sub' cert_4
  · exact good_sound (a := 1548) (b := 6641) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3598) (b := 4593) sub' (by decide)
  · exact sound deg 4 43 _ sub' cert_5

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1582) (b := 6609) sub' (by decide)
  · exact good_sound (a := 1580) (b := 6609) sub' (by decide)
  · exact good_sound (a := 1580) (b := 6609) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 1580) (b := 6609) sub' (by decide)
  · exact good_sound (a := 1580) (b := 6609) sub' (by decide)
  · exact good_sound (a := 3630) (b := 4561) sub' (by decide)
  · exact node_4 deg sub'

private def g_s5 : Graph := extend g_0 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 49 (extend g_s5 4 0) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 51 (extend g_s6 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 53 (extend g_s6 5 8) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 5 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 57 (extend g_s7 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 59 (extend g_s7 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 68 (extend g_s7 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 72 (extend g_s7 0 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 85) (b := 6058) sub' (by decide)
  · exact sound deg 3 57 _ sub' cert_9
  · exact good_sound (a := 85) (b := 6058) sub' (by decide)
  · exact sound deg 6 59 _ sub' cert_10
  · exact good_sound (a := 85) (b := 6058) sub' (by decide)
  · exact good_sound (a := 213) (b := 5674) sub' (by decide)
  · exact good_sound (a := 341) (b := 5674) sub' (by decide)
  · exact sound deg 5 68 _ sub' cert_11
  · exact sound deg 6 72 _ sub' cert_12
  · exact good_sound (a := 2133) (b := 6058) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 6593) sub' (by decide)
  · exact good_sound (a := 60) (b := 6593) sub' (by decide)
  · exact good_sound (a := 60) (b := 6593) sub' (by decide)
  · exact good_sound (a := 60) (b := 6593) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 51 _ sub' cert_7
  · exact sound deg 4 53 _ sub' cert_8
  · exact good_sound (a := 572) (b := 6593) sub' (by decide)
  · exact good_sound (a := 1084) (b := 6593) sub' (by decide)
  · exact good_sound (a := 2110) (b := 4545) sub' (by decide)
  · exact node_7 deg sub'

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 49 _ sub' cert_6
  · exact good_sound (a := 30) (b := 6593) sub' (by decide)
  · exact good_sound (a := 20) (b := 8171) sub' (by decide)
  · exact good_sound (a := 28) (b := 6593) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 148) (b := 7787) sub' (by decide)
  · exact good_sound (a := 276) (b := 7787) sub' (by decide)
  · exact good_sound (a := 540) (b := 6593) sub' (by decide)
  · exact good_sound (a := 1052) (b := 6593) sub' (by decide)
  · exact good_sound (a := 2078) (b := 4545) sub' (by decide)
  · exact node_6 deg sub'

private def g_s8 : Graph := extend g_0 8 11

private def g_s9 : Graph := extend g_s8 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 81 (extend g_s9 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 82 (extend g_s9 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 100 (extend g_s9 4 12) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 81 _ sub' cert_13
  · exact good_sound (a := 30) (b := 6529) sub' (by decide)
  · exact good_sound (a := 20) (b := 8171) sub' (by decide)
  · exact good_sound (a := 28) (b := 6529) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 148) (b := 7787) sub' (by decide)
  · exact good_sound (a := 276) (b := 7787) sub' (by decide)
  · exact good_sound (a := 540) (b := 6529) sub' (by decide)
  · exact good_sound (a := 1052) (b := 6529) sub' (by decide)
  · exact sound deg 5 82 _ sub' cert_14
  · exact sound deg 5 100 _ sub' cert_15

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126) (b := 6529) sub' (by decide)
  · exact good_sound (a := 92) (b := 6529) sub' (by decide)
  · exact good_sound (a := 92) (b := 6529) sub' (by decide)
  · exact good_sound (a := 92) (b := 6529) sub' (by decide)
  · exact good_sound (a := 124) (b := 6529) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 212) (b := 5675) sub' (by decide)
  · exact good_sound (a := 340) (b := 5675) sub' (by decide)
  · exact good_sound (a := 636) (b := 6529) sub' (by decide)
  · exact good_sound (a := 1148) (b := 6529) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_9 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2174) (b := 4481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 6057) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2142) (b := 4513) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 63) (b := 4480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2142) (b := 6049) sub' (by decide)
  · exact good_sound (a := 2142) (b := 5537) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 63) (b := 4480) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30144

theorem PEqualNP.Outside.L_lib_30144 : let N : List (List ℕ) := [[1, 12], [2, 3], [3, 4], [4, 9], [5, 6], [0, 6], [0, 11], [2, 8], [1, 2], [4, 10], [4, 5], [0, 1], [1, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30144.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
