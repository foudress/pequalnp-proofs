import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29869

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [3, 8], [0, 1], [4, 8], [5, 6], [6, 7], [7, 9], [9, 10], [4, 5], [10, 11], [11, 12], [2, 12], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 8 ∧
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
  a.testBit 2 && b.testBit 8 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 1, 0, 2, 126, 69, 126, 126, 108, 126, 122, 126]), (12, [0, 127, 0, 128, 129, 129, 129, 129, 129, 129, 129, 129, 0]), (12, [0, 130, 0, 131, 3, 132, 37, 132, 132, 50, 132, 60, 0]), (1, [133, 0, 134, 0, 135, 4, 136, 18, 0, 137, 28, 138, 34]), (5, [139, 139, 139, 140, 5, 0, 0, 0, 141, 142, 16, 143, 17]), (3, [144, 145, 144, 0, 0, 6, 146, 147, 0, 148, 149, 150, 151]), (8, [152, 153, 7, 154, 0, 0, 155, 156, 0, 157, 158, 159, 160]), (2, [0, 0, 0, 161, 162, 8, 163, 164, 12, 165, 166, 167, 168]), (4, [169, 170, 9, 171, 0, 0, 0, 172, 173, 10, 174, 11, 175]), (11, [176, 177, 0, 178, 179, 180, 180, 180, 180, 180, 180, 0, 0]), (6, [181, 181, 181, 181, 182, 183, 0, 0, 183, 0, 184, 185, 186]), (9, [187, 187, 187, 187, 188, 189, 189, 189, 189, 0, 0, 0, 190]), (4, [169, 170, 13, 171, 0, 0, 0, 172, 173, 14, 174, 15, 175]), (11, [176, 177, 0, 178, 179, 180, 180, 180, 180, 180, 180, 0, 0]), (6, [181, 181, 181, 181, 182, 183, 0, 0, 183, 0, 184, 185, 186]), (9, [187, 187, 187, 187, 188, 189, 189, 189, 189, 0, 0, 0, 190]), (7, [191, 191, 191, 192, 193, 194, 193, 0, 194, 0, 0, 195, 196]), (10, [197, 197, 197, 198, 199, 200, 199, 200, 200, 199, 0, 0, 0]), (5, [201, 202, 19, 203, 204, 0, 0, 0, 141, 25, 205, 27, 206]), (3, [144, 145, 144, 0, 0, 207, 208, 20, 0, 148, 23, 150, 24]), (6, [209, 210, 21, 211, 212, 212, 0, 0, 212, 0, 213, 22, 214]), (11, [215, 216, 0, 217, 218, 219, 218, 219, 219, 219, 219, 0, 0]), (9, [220, 220, 220, 220, 221, 222, 221, 222, 222, 0, 0, 0, 223]), (7, [224, 224, 224, 225, 226, 194, 226, 0, 194, 0, 0, 227, 228]), (10, [229, 229, 229, 230, 231, 231, 231, 231, 231, 231, 0, 0, 0]), (7, [224, 224, 224, 225, 232, 194, 233, 0, 194, 0, 0, 227, 26]), (10, [229, 229, 229, 234, 235, 236, 235, 200, 236, 236, 0, 0, 0]), (9, [237, 237, 237, 238, 239, 239, 240, 237, 239, 0, 0, 0, 241]), (7, [242, 243, 29, 244, 245, 194, 245, 0, 194, 0, 0, 33, 246]), (3, [144, 145, 144, 0, 0, 247, 208, 248, 0, 148, 30, 150, 32]), (9, [249, 250, 31, 251, 252, 252, 252, 252, 252, 0, 0, 0, 253]), (11, [254, 255, 0, 256, 257, 258, 257, 258, 258, 257, 258, 0, 0])]
private def br_1 : List (Nat × List Nat) := [(10, [259, 259, 259, 230, 231, 231, 231, 231, 231, 231, 0, 0, 0]), (10, [259, 259, 259, 230, 260, 200, 261, 200, 200, 262, 0, 0, 0]), (10, [263, 264, 35, 265, 266, 266, 266, 266, 266, 266, 0, 0, 0]), (3, [144, 145, 144, 0, 0, 267, 208, 268, 0, 148, 269, 150, 36]), (11, [270, 271, 0, 272, 273, 273, 273, 273, 273, 273, 273, 0, 0]), (1, [133, 0, 134, 0, 135, 38, 274, 39, 0, 137, 43, 138, 47]), (4, [275, 276, 275, 276, 0, 0, 0, 277, 278, 279, 280, 281, 282]), (4, [275, 276, 275, 276, 0, 0, 0, 40, 283, 279, 284, 281, 285]), (6, [286, 287, 41, 211, 288, 289, 0, 0, 289, 0, 290, 42, 291]), (11, [292, 216, 0, 217, 293, 219, 294, 219, 219, 219, 219, 0, 0]), (9, [295, 295, 295, 295, 295, 222, 296, 222, 222, 0, 0, 0, 297]), (4, [275, 276, 275, 276, 0, 0, 0, 44, 298, 279, 45, 281, 299]), (7, [300, 300, 300, 300, 300, 194, 245, 0, 194, 0, 0, 301, 246]), (9, [302, 303, 46, 251, 304, 305, 305, 305, 305, 0, 0, 0, 306]), (11, [307, 255, 0, 256, 308, 258, 309, 258, 258, 309, 258, 0, 0]), (10, [263, 264, 48, 265, 266, 266, 266, 266, 266, 266, 0, 0, 0]), (3, [144, 145, 144, 0, 0, 267, 310, 268, 0, 148, 269, 150, 49]), (11, [270, 271, 0, 272, 273, 273, 273, 273, 273, 273, 273, 0, 0]), (1, [133, 0, 134, 0, 135, 51, 274, 53, 0, 311, 54, 138, 57]), (4, [275, 276, 275, 276, 0, 0, 0, 277, 278, 52, 280, 281, 282]), (6, [312, 312, 312, 312, 312, 183, 0, 0, 183, 0, 313, 314, 315]), (6, [312, 312, 312, 312, 312, 288, 0, 0, 288, 0, 316, 314, 317]), (6, [312, 312, 312, 312, 312, 318, 0, 0, 318, 0, 55, 314, 319]), (9, [302, 320, 56, 251, 304, 321, 304, 321, 321, 0, 0, 0, 322]), (11, [307, 255, 0, 256, 308, 258, 308, 258, 258, 323, 258, 0, 0]), (10, [263, 264, 58, 265, 266, 266, 266, 266, 266, 266, 0, 0, 0]), (3, [144, 145, 144, 0, 0, 267, 310, 268, 0, 324, 269, 150, 59]), (11, [270, 271, 0, 272, 273, 273, 273, 273, 273, 273, 273, 0, 0]), (1, [133, 0, 134, 0, 135, 61, 274, 64, 0, 311, 66, 325, 67]), (4, [275, 276, 275, 276, 0, 0, 0, 277, 278, 62, 280, 63, 282]), (6, [312, 312, 312, 312, 312, 183, 0, 0, 183, 0, 313, 326, 315]), (9, [327, 327, 327, 327, 327, 189, 189, 189, 189, 0, 0, 0, 328])]
private def br_2 : List (Nat × List Nat) := [(6, [312, 312, 312, 312, 312, 288, 0, 0, 288, 0, 316, 65, 317]), (9, [327, 327, 327, 327, 327, 222, 327, 222, 222, 0, 0, 0, 329]), (9, [327, 327, 327, 327, 327, 304, 327, 304, 304, 0, 0, 0, 330]), (9, [327, 327, 327, 331, 332, 332, 332, 332, 332, 0, 0, 0, 68]), (11, [270, 333, 0, 272, 273, 273, 273, 273, 273, 273, 273, 0, 0]), (12, [0, 130, 0, 334, 335, 132, 70, 132, 132, 99, 132, 103, 0]), (4, [276, 276, 276, 276, 0, 0, 0, 71, 336, 279, 93, 281, 97]), (10, [337, 337, 337, 337, 337, 200, 72, 200, 200, 92, 0, 0, 0]), (1, [133, 0, 134, 0, 135, 277, 274, 73, 0, 137, 91, 138, 266]), (5, [201, 338, 74, 203, 204, 0, 0, 0, 339, 340, 341, 342, 343]), (7, [224, 224, 224, 300, 300, 344, 75, 0, 344, 0, 0, 301, 345]), (8, [346, 347, 76, 348, 0, 0, 349, 349, 0, 349, 349, 349, 349]), (2, [0, 0, 0, 161, 162, 350, 351, 77, 84, 165, 352, 167, 353]), (3, [144, 145, 144, 0, 0, 207, 78, 81, 0, 148, 226, 150, 231]), (6, [354, 287, 79, 211, 288, 289, 0, 0, 289, 0, 290, 80, 291]), (11, [355, 356, 0, 357, 358, 358, 294, 358, 358, 358, 358, 0, 0]), (9, [295, 295, 295, 295, 295, 222, 296, 222, 222, 0, 0, 0, 297]), (6, [354, 287, 82, 211, 212, 289, 0, 0, 289, 0, 290, 83, 291]), (11, [355, 356, 0, 357, 358, 358, 294, 358, 358, 358, 358, 0, 0]), (9, [295, 295, 295, 295, 295, 222, 296, 222, 222, 0, 0, 0, 297]), (3, [144, 145, 144, 0, 0, 207, 85, 88, 0, 148, 226, 150, 231]), (6, [354, 287, 86, 211, 288, 289, 0, 0, 289, 0, 290, 87, 291]), (11, [355, 356, 0, 357, 358, 358, 294, 358, 358, 358, 358, 0, 0]), (9, [295, 295, 295, 295, 295, 222, 296, 222, 222, 0, 0, 0, 297]), (6, [354, 287, 89, 211, 212, 289, 0, 0, 289, 0, 290, 90, 291]), (11, [355, 356, 0, 357, 358, 358, 294, 358, 358, 358, 358, 0, 0]), (9, [295, 295, 295, 295, 295, 222, 296, 222, 222, 0, 0, 0, 297]), (7, [300, 300, 300, 300, 300, 344, 245, 0, 344, 0, 0, 301, 345]), (6, [359, 360, 359, 360, 360, 361, 0, 0, 361, 0, 290, 362, 363]), (1, [133, 0, 134, 0, 135, 280, 364, 284, 0, 137, 94, 138, 96]), (9, [365, 303, 95, 251, 304, 305, 305, 305, 305, 0, 0, 0, 306]), (11, [366, 255, 0, 256, 308, 258, 309, 258, 258, 309, 258, 0, 0])]
private def br_3 : List (Nat × List Nat) := [(10, [367, 367, 367, 265, 266, 266, 266, 266, 266, 266, 0, 0, 0]), (1, [133, 0, 134, 0, 135, 282, 368, 285, 0, 137, 299, 138, 98]), (11, [270, 369, 0, 272, 273, 273, 273, 273, 273, 273, 273, 0, 0]), (4, [276, 276, 276, 276, 0, 0, 0, 100, 336, 370, 101, 281, 102]), (6, [371, 312, 371, 312, 312, 289, 0, 0, 289, 0, 372, 314, 373]), (7, [374, 243, 374, 375, 376, 194, 377, 0, 194, 0, 0, 378, 379]), (10, [380, 381, 380, 382, 383, 384, 384, 384, 384, 384, 0, 0, 0]), (4, [276, 276, 276, 276, 0, 0, 0, 104, 336, 370, 106, 385, 107]), (6, [371, 312, 371, 312, 312, 289, 0, 0, 289, 0, 372, 105, 373]), (9, [327, 327, 327, 327, 327, 222, 327, 222, 222, 0, 0, 0, 386]), (9, [327, 327, 327, 327, 327, 305, 327, 305, 305, 0, 0, 0, 387]), (10, [388, 381, 388, 382, 383, 384, 384, 384, 384, 384, 0, 0, 0]), (12, [0, 130, 0, 389, 390, 132, 390, 132, 132, 109, 132, 119, 0]), (6, [312, 312, 312, 312, 312, 391, 0, 0, 391, 0, 110, 314, 117]), (10, [392, 392, 392, 392, 392, 200, 392, 200, 200, 111, 0, 0, 0]), (1, [133, 0, 134, 0, 135, 313, 274, 316, 0, 311, 112, 138, 266]), (7, [393, 394, 113, 395, 396, 344, 396, 0, 344, 0, 0, 397, 398]), (5, [399, 400, 114, 401, 402, 0, 0, 0, 403, 404, 404, 404, 404]), (8, [405, 406, 115, 407, 0, 0, 349, 408, 0, 409, 409, 409, 409]), (9, [410, 320, 116, 251, 304, 321, 304, 321, 321, 0, 0, 0, 322]), (11, [411, 412, 0, 413, 414, 414, 414, 414, 414, 323, 414, 0, 0]), (1, [133, 0, 134, 0, 135, 315, 274, 317, 0, 311, 319, 138, 118]), (11, [270, 415, 0, 272, 273, 273, 273, 273, 273, 273, 273, 0, 0]), (6, [312, 312, 312, 312, 312, 391, 0, 0, 391, 0, 120, 416, 121]), (9, [417, 327, 417, 327, 327, 321, 327, 321, 321, 0, 0, 0, 418]), (10, [419, 420, 419, 421, 422, 363, 422, 363, 363, 363, 0, 0, 0]), (12, [0, 423, 0, 424, 425, 425, 425, 425, 425, 425, 425, 123, 0]), (9, [327, 426, 327, 427, 428, 428, 428, 428, 428, 0, 0, 0, 124]), (1, [133, 0, 134, 0, 135, 328, 274, 329, 0, 311, 330, 325, 125]), (11, [270, 333, 0, 272, 273, 273, 273, 273, 273, 273, 273, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2654, 5537), (5, 8186), (5, 8184), (5, 8176), (2653, 5538), (2645, 5544), (2655, 5536), (7, 8176), (6, 8185), (2646, 5545), (2631, 5552), (2567, 5616), (2055, 6128), (39, 8144), (2773, 296), (2783, 288), (2599, 5584), (2087, 6096), (13, 8176), (15, 8176), (2767, 304), (2703, 304), (2575, 5616), (3087, 304), (2063, 6128), (4111, 304), (54, 265), (61, 258), (55, 264), (54, 8137), (54, 8073), (54, 7945)]
private def lf_1 : List (Nat × Nat) := [(54, 7433), (54, 6409), (54, 4361), (2652, 5539), (2644, 5547), (2756, 304), (2692, 304), (2564, 5627), (3076, 304), (2052, 6139), (4100, 304), (2798, 273), (2797, 274), (2791, 280), (2671, 5520), (2799, 272), (2799, 5392), (2799, 4368), (5294, 2897), (21, 4074), (21, 4072), (5295, 2896), (21, 4064), (111, 7952), (2735, 336), (2591, 352), (2735, 5456), (2159, 5904), (2735, 4432), (623, 6416), (3247, 848), (2079, 992)]
private def lf_2 : List (Nat × Nat) := [(3247, 4944), (167, 8016), (3111, 472), (3111, 464), (2655, 416), (2215, 5968), (3111, 4560), (1191, 6992), (4135, 2008), (4135, 2000), (2655, 1440), (2694, 313), (2781, 290), (2695, 312), (2695, 304), (2695, 5424), (2695, 4400), (47, 8144), (2639, 5552), (2702, 369), (2701, 370), (2695, 376), (2703, 368), (2703, 5488), (2703, 4464), (5262, 2929), (93, 4002), (5255, 2936), (5263, 2928), (95, 4000), (655, 6512), (3215, 880)]
private def lf_3 : List (Nat × Nat) := [(2143, 928), (3215, 4976), (135, 8048), (2645, 424), (3087, 496), (2183, 6000), (3087, 4592), (1159, 7024), (2645, 1448), (4111, 2032), (214, 7977), (199, 7984), (4231, 1912), (4231, 1904), (4319, 1824), (647, 6448), (3207, 888), (3207, 880), (711, 6448), (3207, 4976), (3078, 505), (2653, 418), (3079, 504), (3079, 496), (3079, 4592), (175, 8016), (143, 8048), (3086, 1009), (3085, 1010), (3079, 1016), (3087, 1008), (3087, 5104)]
private def lf_4 : List (Nat × Nat) := [(5134, 3057), (605, 3490), (5127, 3064), (5135, 3056), (607, 3488), (1031, 7152), (1622, 6569), (1607, 6576), (1543, 6640), (4102, 2041), (2653, 1442), (4103, 2040), (4103, 2032), (1199, 6992), (1167, 7024), (1039, 7152), (4102, 4089), (4109, 4082), (4103, 4088), (4103, 4080), (2630, 5561), (21, 8160), (31, 8160), (2662, 5529), (2791, 272), (2591, 5600), (2790, 5401), (2079, 6112), (2790, 4377), (2695, 272), (2694, 5401), (2694, 4377)]
private def lf_5 : List (Nat × Nat) := [(2694, 377), (2717, 354), (2695, 368), (2719, 352), (2719, 5472), (2719, 4448), (5254, 2937), (5255, 2928), (5279, 2912), (671, 6496), (3231, 864), (3231, 4960), (3079, 272), (3078, 4377), (159, 8032), (2207, 5984), (3078, 1017), (3101, 994), (3079, 1008), (3103, 992), (3103, 5088), (5126, 3065), (5127, 3056), (5151, 3040), (2638, 5553), (2566, 5625), (95, 8096), (2726, 5465), (2143, 6048), (2726, 4441), (2694, 5497), (2694, 4473)]
private def lf_6 : List (Nat × Nat) := [(3079, 368), (3078, 4473), (3165, 930), (3167, 928), (3167, 5024), (5215, 2976), (2574, 5617), (2054, 6137), (2150, 5913), (607, 7584), (3238, 4953), (3206, 4985), (3078, 5113), (4103, 1016), (4103, 1008), (4701, 3490), (2629, 5560), (2629, 5552), (2757, 272), (1183, 7008), (1245, 290), (1247, 288), (1222, 6969), (2694, 5433), (1734, 6457), (2694, 4409), (1631, 416), (4255, 1888), (62, 8129), (61, 8130), (199, 264), (63, 8128)]
private def lf_7 : List (Nat × Nat) := [(36, 8155), (2628, 5563), (3076, 496), (4100, 2032), (2718, 353), (5278, 2913), (69, 4026), (69, 4024), (69, 4016), (69, 1968), (95, 1952), (1695, 352), (2143, 1952), (4191, 1952), (2758, 5401), (3102, 993), (5150, 3041), (1055, 7136), (2758, 4377), (4125, 4066), (2590, 5601), (69, 8112), (2718, 5473), (2718, 4449), (197, 7952), (2629, 440), (2629, 432), (3103, 480), (2245, 5904), (3102, 4577), (1221, 6928), (4125, 2018)]
private def lf_8 : List (Nat × Nat) := [(2629, 1464), (2629, 1456), (4127, 2016), (2078, 6113), (3230, 4961), (3102, 5089), (1221, 6416), (2565, 5624), (2565, 5616), (2565, 368), (1119, 7072), (1542, 505), (1629, 418), (1543, 504), (1543, 496), (1542, 6649), (1542, 4601), (222, 7969), (221, 7970), (1543, 312), (1543, 304), (223, 288), (223, 7968), (62, 7937), (61, 7938), (1543, 264), (63, 8064), (63, 7936), (3166, 929), (5214, 2977), (517, 3578), (517, 3576)]
private def lf_9 : List (Nat × Nat) := [(517, 3568), (4189, 4002), (2142, 6049), (517, 7664), (3166, 5025), (1541, 6512), (4189, 1954), (2565, 1528), (2565, 1520), (2053, 6138), (2053, 6136), (2053, 6128), (2053, 1018), (2053, 1016), (2053, 1008)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 126 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 126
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 0 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 0 4

private def g_s2 : Graph := extend g_s1 12 4

private def g_s3 : Graph := extend g_s2 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 16 (extend g_s3 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 17 (extend g_s3 5 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 39) (b := 8144) sub' (by decide)
  · exact good_sound (a := 39) (b := 8144) sub' (by decide)
  · exact good_sound (a := 39) (b := 8144) sub' (by decide)
  · exact good_sound (a := 2773) (b := 296) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2783) (b := 288) sub' (by decide)
  · exact good_sound (a := 2599) (b := 5584) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_2
  · exact good_sound (a := 2087) (b := 6096) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 18 (extend g_s2 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 28 (extend g_s2 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 34 (extend g_s2 1 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 8176) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 8185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2646) (b := 5545) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2631) (b := 5552) sub' (by decide)
  · exact sound deg 5 18 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 2567) (b := 5616) sub' (by decide)
  · exact sound deg 5 28 _ sub' cert_5
  · exact good_sound (a := 2055) (b := 6128) sub' (by decide)
  · exact sound deg 4 34 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 37 (extend g_s1 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 50 (extend g_s1 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 60 (extend g_s1 12 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2653) (b := 5538) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2645) (b := 5544) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact sound deg 5 37 _ sub' cert_7
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact sound deg 5 50 _ sub' cert_8
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact sound deg 4 60 _ sub' cert_9
  · exact absurd rfl hne

private def g_s4 : Graph := extend g_0 0 6

private def g_s5 : Graph := extend g_s4 12 6

private def g_s6 : Graph := extend g_s5 4 7

private def g_s7 : Graph := extend g_s6 10 6

private def g_s8 : Graph := extend g_s7 1 7

private def g_s9 : Graph := extend g_s8 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 75 (extend g_s9 7 6) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 8048) sub' (by decide)
  · exact good_sound (a := 135) (b := 8048) sub' (by decide)
  · exact good_sound (a := 135) (b := 8048) sub' (by decide)
  · exact good_sound (a := 159) (b := 8032) sub' (by decide)
  · exact good_sound (a := 159) (b := 8032) sub' (by decide)
  · exact good_sound (a := 1631) (b := 416) sub' (by decide)
  · exact sound deg 6 75 _ sub' cert_10
  · exact absurd rfl hne
  · exact good_sound (a := 1631) (b := 416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2207) (b := 5984) sub' (by decide)
  · exact good_sound (a := 4255) (b := 1888) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2694) (b := 313) sub' (by decide)
  · exact good_sound (a := 1245) (b := 290) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2695) (b := 312) sub' (by decide)
  · exact good_sound (a := 2695) (b := 304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1247) (b := 288) sub' (by decide)
  · exact good_sound (a := 1222) (b := 6969) sub' (by decide)
  · exact good_sound (a := 2694) (b := 5433) sub' (by decide)
  · exact good_sound (a := 1734) (b := 6457) sub' (by decide)
  · exact good_sound (a := 2694) (b := 4409) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 91 (extend g_s7 1 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 8176) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 8185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2646) (b := 5545) sub' (by decide)
  · exact good_sound (a := 2662) (b := 5529) sub' (by decide)
  · exact good_sound (a := 2630) (b := 5561) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 2567) (b := 5616) sub' (by decide)
  · exact sound deg 2 91 _ sub' cert_11
  · exact good_sound (a := 2055) (b := 6128) sub' (by decide)
  · exact good_sound (a := 4103) (b := 2032) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 92 (extend g_s6 10 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1183) (b := 7008) sub' (by decide)
  · exact good_sound (a := 1183) (b := 7008) sub' (by decide)
  · exact good_sound (a := 1183) (b := 7008) sub' (by decide)
  · exact good_sound (a := 1183) (b := 7008) sub' (by decide)
  · exact good_sound (a := 1183) (b := 7008) sub' (by decide)
  · exact good_sound (a := 2655) (b := 1440) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 2655) (b := 1440) sub' (by decide)
  · exact good_sound (a := 2655) (b := 1440) sub' (by decide)
  · exact sound deg 2 92 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 93 (extend g_s5 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 97 (extend g_s5 4 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 8160) sub' (by decide)
  · exact good_sound (a := 31) (b := 8160) sub' (by decide)
  · exact good_sound (a := 31) (b := 8160) sub' (by decide)
  · exact good_sound (a := 31) (b := 8160) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 2757) (b := 272) sub' (by decide)
  · exact good_sound (a := 2591) (b := 5600) sub' (by decide)
  · exact sound deg 4 93 _ sub' cert_13
  · exact good_sound (a := 2079) (b := 6112) sub' (by decide)
  · exact sound deg 3 97 _ sub' cert_14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 99 (extend g_s4 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 103 (extend g_s4 12 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2653) (b := 5538) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2629) (b := 5560) sub' (by decide)
  · exact good_sound (a := 2629) (b := 5552) sub' (by decide)
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact sound deg 3 99 _ sub' cert_15
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact sound deg 4 103 _ sub' cert_16
  · exact absurd rfl hne

private def g_s10 : Graph := extend g_0 0 9

private def g_s11 : Graph := extend g_s10 12 9

private def g_s12 : Graph := extend g_s11 6 10

private def g_s13 : Graph := extend g_s12 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 112 (extend g_s13 1 10) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 8176) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 8185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2646) (b := 5545) sub' (by decide)
  · exact good_sound (a := 2726) (b := 5465) sub' (by decide)
  · exact good_sound (a := 2630) (b := 5561) sub' (by decide)
  · exact good_sound (a := 2694) (b := 5497) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2566) (b := 5625) sub' (by decide)
  · exact sound deg 6 112 _ sub' cert_17
  · exact good_sound (a := 2055) (b := 6128) sub' (by decide)
  · exact good_sound (a := 4103) (b := 2032) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1119) (b := 7072) sub' (by decide)
  · exact good_sound (a := 1119) (b := 7072) sub' (by decide)
  · exact good_sound (a := 1119) (b := 7072) sub' (by decide)
  · exact good_sound (a := 1119) (b := 7072) sub' (by decide)
  · exact good_sound (a := 1119) (b := 7072) sub' (by decide)
  · exact good_sound (a := 2655) (b := 1440) sub' (by decide)
  · exact good_sound (a := 1119) (b := 7072) sub' (by decide)
  · exact good_sound (a := 2655) (b := 1440) sub' (by decide)
  · exact good_sound (a := 2655) (b := 1440) sub' (by decide)
  · exact node_13 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 117 (extend g_s11 6 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 95) (b := 8096) sub' (by decide)
  · exact good_sound (a := 95) (b := 8096) sub' (by decide)
  · exact good_sound (a := 95) (b := 8096) sub' (by decide)
  · exact good_sound (a := 95) (b := 8096) sub' (by decide)
  · exact good_sound (a := 95) (b := 8096) sub' (by decide)
  · exact good_sound (a := 2565) (b := 368) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2565) (b := 368) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 2143) (b := 6048) sub' (by decide)
  · exact sound deg 3 117 _ sub' cert_18

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 119 (extend g_s10 12 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2653) (b := 5538) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2565) (b := 5624) sub' (by decide)
  · exact good_sound (a := 2565) (b := 5616) sub' (by decide)
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact good_sound (a := 2565) (b := 5616) sub' (by decide)
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 2655) (b := 5536) sub' (by decide)
  · exact sound deg 3 119 _ sub' cert_19
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 5 122 (extend g_0 0 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 2654) (b := 5537) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2654) (b := 5537) sub' (by decide)
  · exact good_sound (a := 2654) (b := 5537) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 2654) (b := 5537) sub' (by decide)
  · exact sound deg 5 122 _ sub' cert_20
  · exact good_sound (a := 2654) (b := 5537) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29869

theorem PEqualNP.Outside.L_lib_29869 : let N : List (List ℕ) := [[1, 3], [3, 8], [0, 1], [4, 8], [5, 6], [6, 7], [7, 9], [9, 10], [4, 5], [10, 11], [11, 12], [2, 12], [0, 2]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29869.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
