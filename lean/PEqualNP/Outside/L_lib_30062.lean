import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30062

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 12], [2, 3], [4, 9], [2, 4], [5, 10], [6, 11], [0, 14], [3, 8], [1, 3], [4, 5], [5, 6], [6, 13], [1, 7], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 1, 107, 107, 46, 107, 108, 109, 60, 107, 76, 89, 90, 0]), (1, [110, 0, 0, 0, 2, 111, 24, 112, 112, 113, 27, 114, 112, 115, 43]), (10, [116, 117, 3, 118, 117, 0, 0, 117, 117, 20, 0, 119, 117, 120, 21]), (8, [121, 0, 122, 0, 4, 123, 124, 125, 0, 126, 19, 127, 125, 128, 129]), (3, [130, 131, 0, 0, 0, 132, 133, 134, 135, 136, 137, 138, 5, 139, 140]), (7, [141, 6, 142, 0, 12, 143, 144, 0, 0, 145, 18, 146, 147, 148, 149]), (13, [0, 150, 151, 151, 7, 151, 0, 152, 153, 151, 10, 151, 11, 0, 154]), (9, [155, 156, 157, 157, 0, 0, 158, 159, 160, 0, 161, 8, 162, 9, 163]), (5, [164, 165, 166, 166, 167, 0, 0, 168, 169, 166, 167, 0, 167, 170, 171]), (11, [172, 173, 174, 174, 175, 174, 0, 176, 177, 174, 175, 0, 175, 0, 178]), (9, [155, 156, 157, 157, 0, 0, 158, 159, 160, 0, 161, 179, 180, 181, 163]), (0, [0, 0, 182, 182, 183, 182, 183, 184, 185, 182, 183, 182, 0, 182, 186]), (13, [0, 150, 151, 151, 13, 151, 0, 152, 153, 151, 16, 151, 17, 0, 154]), (9, [155, 156, 157, 157, 0, 0, 158, 159, 160, 0, 161, 14, 162, 15, 163]), (5, [164, 165, 166, 166, 167, 0, 0, 168, 169, 166, 167, 0, 167, 170, 171]), (11, [172, 173, 174, 174, 175, 174, 0, 176, 177, 174, 175, 0, 175, 0, 178]), (9, [155, 156, 157, 157, 0, 0, 158, 159, 160, 0, 161, 179, 180, 181, 163]), (0, [0, 0, 182, 182, 183, 182, 183, 184, 185, 182, 183, 182, 0, 182, 186]), (4, [187, 188, 189, 190, 0, 0, 191, 192, 193, 194, 0, 195, 192, 196, 197]), (4, [187, 198, 199, 190, 0, 0, 200, 192, 192, 201, 0, 195, 192, 196, 202]), (2, [203, 204, 0, 205, 0, 206, 207, 208, 209, 0, 210, 211, 204, 212, 213]), (6, [0, 22, 214, 214, 215, 214, 0, 216, 217, 214, 215, 218, 23, 219, 0]), (0, [0, 0, 220, 220, 221, 220, 220, 222, 223, 220, 221, 224, 0, 225, 226]), (0, [0, 0, 220, 220, 221, 220, 220, 222, 223, 220, 221, 224, 0, 225, 226]), (0, [0, 0, 227, 227, 227, 227, 25, 228, 229, 230, 231, 227, 0, 227, 26]), (13, [0, 183, 232, 232, 232, 232, 0, 233, 234, 235, 236, 232, 183, 0, 237]), (13, [0, 186, 232, 232, 232, 232, 0, 233, 234, 235, 236, 232, 186, 0, 237]), (10, [238, 239, 28, 118, 117, 0, 0, 239, 239, 39, 0, 240, 239, 241, 40]), (8, [121, 0, 122, 0, 29, 123, 124, 125, 0, 126, 38, 127, 125, 128, 129]), (3, [130, 131, 0, 0, 0, 132, 133, 134, 135, 136, 137, 138, 30, 139, 140]), (4, [242, 31, 243, 190, 0, 0, 244, 245, 246, 247, 0, 248, 249, 250, 251]), (7, [252, 32, 253, 0, 35, 254, 255, 0, 0, 256, 188, 257, 258, 259, 260])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 150, 261, 261, 261, 261, 0, 262, 263, 264, 33, 261, 34, 0, 265]), (9, [155, 156, 157, 157, 0, 0, 158, 266, 267, 0, 268, 269, 180, 270, 163]), (0, [0, 0, 271, 271, 271, 271, 183, 272, 273, 274, 183, 271, 0, 271, 186]), (13, [0, 150, 261, 261, 261, 261, 0, 262, 275, 264, 36, 261, 37, 0, 265]), (9, [155, 156, 157, 157, 0, 0, 158, 266, 160, 0, 268, 269, 180, 270, 163]), (0, [0, 0, 271, 271, 271, 271, 183, 272, 276, 274, 183, 271, 0, 271, 186]), (9, [277, 278, 279, 279, 0, 0, 280, 266, 281, 0, 282, 283, 282, 284, 285]), (9, [286, 287, 279, 279, 0, 0, 280, 287, 287, 0, 287, 288, 287, 289, 285]), (0, [0, 0, 290, 290, 290, 290, 290, 291, 292, 293, 41, 294, 0, 295, 42]), (6, [0, 221, 296, 296, 296, 296, 0, 297, 298, 299, 215, 300, 221, 301, 0]), (6, [0, 302, 296, 296, 296, 296, 0, 297, 298, 299, 302, 300, 302, 301, 0]), (0, [0, 0, 303, 303, 303, 303, 303, 304, 305, 306, 307, 308, 0, 309, 44]), (13, [0, 186, 310, 310, 310, 310, 0, 311, 312, 313, 314, 310, 186, 0, 45]), (8, [315, 0, 316, 0, 317, 318, 319, 320, 0, 321, 322, 323, 320, 324, 316]), (8, [315, 0, 122, 0, 47, 325, 48, 320, 0, 326, 54, 323, 320, 324, 59]), (9, [327, 156, 328, 328, 0, 0, 329, 330, 330, 0, 331, 332, 330, 333, 334]), (10, [335, 336, 123, 123, 123, 0, 0, 337, 338, 339, 0, 340, 49, 341, 342]), (9, [343, 344, 345, 345, 0, 0, 50, 330, 330, 0, 346, 347, 330, 348, 349]), (13, [0, 350, 351, 351, 351, 351, 0, 352, 353, 354, 355, 351, 51, 0, 319]), (0, [0, 0, 52, 356, 356, 356, 183, 357, 358, 53, 359, 356, 0, 356, 186]), (1, [110, 0, 0, 0, 360, 361, 227, 362, 362, 363, 364, 365, 362, 366, 303]), (2, [367, 368, 0, 369, 0, 370, 371, 372, 372, 0, 373, 374, 372, 375, 376]), (4, [377, 198, 199, 190, 0, 0, 378, 379, 380, 201, 0, 381, 55, 382, 383]), (3, [384, 385, 0, 0, 0, 386, 387, 134, 135, 388, 389, 390, 56, 391, 392]), (9, [393, 278, 394, 394, 0, 0, 395, 330, 330, 0, 57, 396, 330, 397, 398]), (10, [399, 346, 346, 118, 400, 0, 0, 401, 401, 402, 0, 403, 401, 404, 58]), (6, [0, 405, 406, 406, 406, 406, 0, 407, 407, 408, 407, 409, 407, 410, 0]), (13, [0, 411, 412, 412, 412, 412, 0, 413, 413, 414, 415, 412, 413, 0, 413]), (2, [416, 417, 0, 61, 0, 418, 62, 417, 417, 0, 68, 419, 417, 420, 74]), (1, [421, 0, 0, 0, 205, 205, 205, 422, 422, 205, 205, 205, 422, 205, 205]), (8, [423, 0, 122, 0, 424, 325, 63, 425, 0, 326, 426, 427, 425, 428, 67]), (10, [429, 430, 126, 126, 126, 0, 0, 337, 338, 431, 0, 432, 64, 433, 342])]
private def br_2 : List (Nat × List Nat) := [(13, [0, 350, 351, 351, 351, 351, 0, 434, 435, 354, 355, 351, 65, 0, 436]), (0, [0, 0, 66, 437, 437, 437, 183, 438, 439, 371, 440, 437, 0, 437, 186]), (1, [441, 0, 0, 0, 442, 361, 227, 362, 362, 443, 364, 365, 362, 366, 303]), (10, [429, 430, 126, 126, 126, 0, 0, 444, 444, 445, 0, 432, 444, 433, 444]), (10, [446, 447, 447, 118, 118, 0, 0, 447, 447, 69, 0, 448, 447, 449, 71]), (8, [423, 0, 122, 0, 450, 339, 431, 425, 0, 326, 70, 427, 425, 428, 445]), (9, [451, 278, 394, 394, 0, 0, 452, 453, 453, 0, 453, 454, 453, 455, 456]), (8, [423, 0, 122, 0, 450, 325, 342, 425, 0, 326, 72, 427, 425, 428, 73]), (6, [0, 405, 406, 406, 406, 406, 0, 407, 407, 408, 407, 409, 407, 410, 0]), (4, [457, 458, 459, 190, 0, 0, 460, 461, 461, 462, 0, 463, 461, 464, 461]), (8, [423, 0, 122, 0, 465, 325, 466, 425, 0, 326, 467, 427, 425, 428, 75]), (13, [0, 411, 412, 412, 412, 412, 0, 468, 468, 414, 415, 412, 468, 0, 468]), (5, [469, 470, 470, 77, 78, 0, 0, 470, 470, 470, 80, 0, 470, 471, 87]), (8, [472, 0, 122, 0, 473, 325, 474, 475, 0, 326, 476, 474, 475, 474, 474]), (8, [472, 0, 122, 0, 79, 325, 474, 475, 0, 326, 476, 474, 475, 474, 474]), (9, [327, 156, 328, 328, 0, 0, 477, 478, 478, 0, 479, 480, 478, 333, 334]), (8, [481, 0, 122, 0, 81, 325, 482, 483, 0, 326, 82, 482, 483, 482, 482]), (9, [327, 156, 328, 328, 0, 0, 477, 484, 484, 0, 331, 480, 484, 333, 334]), (4, [377, 198, 199, 190, 0, 0, 485, 486, 487, 201, 0, 488, 83, 382, 383]), (3, [384, 385, 0, 0, 0, 489, 490, 134, 135, 491, 489, 492, 84, 391, 392]), (9, [393, 278, 394, 394, 0, 0, 493, 484, 484, 0, 85, 494, 484, 397, 398]), (10, [495, 496, 282, 118, 497, 0, 0, 498, 498, 453, 0, 499, 498, 500, 86]), (6, [0, 501, 502, 502, 502, 502, 0, 407, 407, 503, 407, 409, 407, 410, 0]), (8, [423, 0, 122, 0, 504, 325, 505, 425, 0, 326, 506, 427, 425, 428, 88]), (13, [0, 411, 412, 412, 412, 412, 0, 507, 507, 414, 415, 507, 507, 0, 507]), (8, [423, 0, 122, 0, 508, 325, 509, 425, 0, 326, 510, 427, 425, 428, 511]), (8, [423, 0, 122, 0, 91, 325, 94, 425, 0, 326, 95, 427, 425, 428, 106]), (9, [327, 156, 328, 328, 0, 0, 329, 512, 512, 0, 331, 92, 512, 93, 334]), (5, [513, 514, 515, 515, 516, 0, 0, 516, 516, 515, 516, 0, 516, 517, 504]), (11, [518, 519, 520, 520, 175, 520, 0, 175, 175, 520, 175, 0, 175, 0, 521]), (11, [522, 523, 524, 524, 524, 524, 0, 525, 525, 526, 527, 0, 525, 0, 528]), (11, [529, 530, 531, 531, 531, 531, 0, 525, 525, 532, 96, 0, 525, 0, 533])]
private def br_3 : List (Nat × List Nat) := [(4, [377, 198, 199, 190, 0, 0, 534, 486, 487, 201, 0, 97, 98, 535, 383]), (5, [536, 537, 538, 538, 538, 0, 0, 539, 539, 540, 539, 0, 539, 541, 506]), (3, [384, 385, 0, 0, 0, 542, 543, 134, 135, 544, 545, 546, 99, 547, 392]), (5, [536, 537, 538, 538, 538, 0, 0, 548, 548, 540, 100, 0, 548, 103, 506]), (9, [393, 278, 394, 394, 0, 0, 549, 484, 484, 0, 101, 550, 484, 551, 398]), (10, [495, 552, 282, 118, 497, 0, 0, 498, 498, 453, 0, 553, 498, 500, 102]), (6, [0, 554, 555, 555, 555, 555, 0, 407, 407, 556, 407, 557, 407, 410, 0]), (9, [393, 278, 394, 394, 0, 0, 549, 512, 512, 0, 104, 558, 512, 551, 398]), (10, [495, 552, 282, 118, 497, 0, 0, 498, 498, 453, 0, 553, 498, 500, 105]), (6, [0, 554, 555, 555, 555, 555, 0, 407, 407, 556, 407, 557, 407, 410, 0]), (13, [0, 411, 412, 412, 412, 412, 0, 559, 559, 414, 415, 507, 559, 0, 559])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(17496, 15271), (17624, 14887), (17752, 14887), (16508, 4483), (17500, 14755), (16508, 4482), (17500, 15267), (16508, 14723), (16508, 12675), (17004, 5523), (17004, 5522), (1048, 31719), (17004, 15763), (17004, 13715), (1052, 4481), (17498, 15269), (1052, 31201), (1052, 20929), (1052, 4480), (1052, 31713), (1052, 31169), (1052, 29121), (1052, 20865), (11, 32756), (10, 32757), (107, 6036), (75, 6036), (136, 32375), (264, 32375), (619, 5524), (17482, 14769), (2123, 6036)]
private def lf_1 : List (Nat × Nat) := [(8203, 24564), (16394, 16373), (1052, 4225), (17498, 15013), (1052, 30945), (1052, 20673), (1052, 31457), (1052, 30913), (1052, 4224), (1052, 28865), (1052, 20609), (10798, 21969), (10796, 21971), (10924, 21587), (11052, 21715), (27180, 5587), (527, 15792), (526, 32241), (524, 32243), (16972, 15795), (652, 31859), (780, 31987), (1548, 31219), (10296, 4998), (16908, 15859), (19020, 5555), (558, 21969), (556, 21971), (19020, 5554), (684, 21587), (812, 21715), (19020, 13747)]
private def lf_2 : List (Nat × Nat) := [(16940, 5587), (25164, 7603), (2606, 21969), (2604, 21971), (8719, 7600), (2732, 21587), (2860, 21715), (18988, 5587), (11788, 20979), (11320, 4998), (9740, 23027), (10797, 21970), (1113, 15270), (10925, 21586), (11053, 21714), (17497, 15270), (17004, 4499), (30, 31969), (28, 31969), (24, 32743), (16476, 15521), (17004, 4498), (284, 31969), (540, 31969), (17004, 14739), (17004, 12691), (16412, 15585), (30, 32225), (28, 32225), (16476, 15777), (540, 32225), (16412, 15841)]
private def lf_3 : List (Nat × Nat) := [(1560, 4487), (1560, 4486), (12, 32755), (16492, 6034), (16460, 16307), (140, 32371), (268, 32371), (17484, 14771), (18508, 6034), (24652, 6034), (16396, 16371), (620, 21907), (1112, 15271), (748, 21523), (876, 21523), (2668, 21907), (8812, 21907), (621, 21906), (17433, 15334), (749, 21522), (877, 21522), (2669, 21906), (8813, 21906), (27181, 5586), (10301, 20930), (10429, 20546), (10557, 20546), (10813, 20930), (11325, 20930), (10300, 20931), (10428, 20547), (10556, 20547)]
private def lf_4 : List (Nat × Nat) := [(10812, 20931), (11324, 20931), (26684, 4547), (16508, 5507), (16508, 5506), (16508, 15747), (16508, 13699), (17004, 4497), (28, 32227), (16476, 15779), (156, 31843), (284, 31843), (540, 32227), (17004, 14737), (17004, 4496), (17004, 12689), (16412, 15843), (30, 4225), (26, 31461), (30, 30945), (30, 20673), (30, 31457), (30, 30913), (30, 4224), (30, 28865), (30, 20609), (10300, 21955), (10428, 21571), (10556, 21699), (10812, 21955), (26684, 5571), (652, 31843)]
private def lf_5 : List (Nat × Nat) := [(780, 31971), (1548, 31217), (11788, 20977), (9740, 23025), (10301, 21954), (10429, 21570), (10557, 21698), (10813, 21954), (10556, 21571), (10557, 21570), (16506, 6021), (526, 32225), (524, 32227), (16972, 15779), (780, 31843), (123, 6020), (16506, 16261), (16506, 14213), (16908, 15843), (16508, 6019), (16508, 6018), (16508, 16259), (16508, 14211), (125, 21890), (253, 21506), (381, 21506), (637, 21890), (2173, 21890), (8317, 21890), (124, 21891), (252, 21507), (380, 21507)]
private def lf_6 : List (Nat × Nat) := [(636, 21891), (2172, 21891), (8316, 21891), (26685, 5570), (125, 20866), (253, 20482), (381, 20482), (637, 20866), (1149, 20866), (2173, 20866), (8317, 20866), (10300, 20867), (10428, 20483), (10556, 20483), (10812, 20867), (11324, 20867), (16508, 4481), (1115, 31652), (27180, 5585), (17500, 14753), (26684, 4545), (16508, 4480), (17500, 15265), (26684, 5569), (16508, 14721), (16508, 12673), (17502, 14753), (17502, 15265), (527, 32240), (524, 32241), (16974, 15793), (16504, 4998)]
private def lf_7 : List (Nat × Nat) := [(17998, 14769), (10767, 22000), (8719, 24048), (16910, 15857), (1055, 31200), (1054, 31201), (1176, 31335), (1304, 31335), (1564, 31201), (11295, 20960), (9247, 23008), (17438, 4545), (527, 31200), (526, 31201), (524, 31201), (16504, 6022), (10767, 20960), (8719, 23008), (16910, 4545), (10302, 20929), (10300, 20929), (10424, 21063), (10552, 21063), (10812, 20929), (11324, 20929), (10297, 21446), (10425, 21062), (10553, 21062), (11321, 21446), (621, 5522), (1117, 14754), (125, 4482)]
private def lf_8 : List (Nat × Nat) := [(10301, 21442), (125, 5506), (125, 14722), (125, 12674), (15, 31200), (14, 32753), (12, 32753), (1625, 14758), (10809, 20934), (16504, 4486), (16504, 5510), (10255, 20960), (8207, 23008), (16398, 16369), (31, 32224), (16478, 15777), (152, 31335), (280, 31335), (10271, 21984), (8223, 24032), (16414, 15841), (11, 32224), (10, 32225), (16488, 5014), (16458, 15777), (17000, 4502), (17512, 5014), (18536, 5014), (8203, 24032), (16394, 15841), (527, 32224), (524, 32225)]
private def lf_9 : List (Nat × Nat) := [(16974, 15777), (10767, 21984), (8719, 24032), (16910, 15841), (16508, 5505), (17004, 5520), (16508, 5504), (16508, 6016), (16508, 15745), (16508, 13697), (126, 21889), (124, 21889), (10303, 5568), (636, 21889), (2172, 21889), (8316, 21889), (10302, 20865), (10300, 20865), (1119, 31136), (10812, 20865), (11324, 20865), (17016, 4487), (17016, 4486), (18008, 14759), (17016, 14727), (17016, 12679), (12, 4483), (12, 4482), (16510, 4481), (16462, 15793), (127, 4480), (16462, 15777)]
private def lf_10 : List (Nat × Nat) := [(16510, 14721), (16510, 12673), (1055, 31712), (1054, 31713), (1564, 20929), (11295, 21472), (9247, 23520), (10424, 20551), (10552, 20551), (26686, 4545), (10297, 20934), (10425, 20550), (10553, 20550), (11321, 20934), (17020, 4483), (77, 15794), (1117, 15266), (79, 22416), (1564, 20865), (17016, 5511), (17016, 5510), (17016, 15751), (17016, 13703), (17486, 14769), (16510, 6017), (10303, 22464), (127, 6016), (16510, 16257), (16510, 14209), (127, 22400), (31, 31712), (30, 31713)]
private def lf_11 : List (Nat × Nat) := [(28, 31713), (11311, 21456), (1135, 21392), (540, 20865), (10271, 21472), (8223, 23520), (16398, 15857), (16398, 4545), (16398, 15841), (1119, 31648), (19544, 5031), (19544, 5030), (19544, 13223), (60, 4481), (556, 32209), (60, 31169), (60, 4480), (60, 32193), (591, 5552), (56, 4998), (1615, 4528), (19020, 5552), (1084, 4481), (1084, 31169), (1084, 4480), (1080, 4998), (95, 5536), (152, 32359), (280, 32359), (18524, 5536), (1064, 5014), (75, 5536)]
private def lf_12 : List (Nat × Nat) := [(1576, 4502), (18504, 6070), (591, 5536), (19020, 5536), (16510, 5505), (18552, 6022), (623, 5520), (127, 5504), (16510, 15745), (16510, 13697), (126, 32129), (124, 32129), (636, 32129), (16942, 5585), (16446, 4545), (16446, 5569), (127, 31104), (10799, 21968), (10303, 20928), (10303, 21952), (127, 20864), (24696, 4998), (559, 30160), (558, 30161), (556, 30161), (2639, 5552), (19022, 13745), (2607, 30160), (2606, 30161), (2604, 30161), (18990, 5585), (2111, 29120)]
private def lf_13 : List (Nat × Nat) := [(2110, 29121), (2108, 29121), (25688, 7078), (2620, 29121), (3132, 29121), (18494, 4545), (2111, 30144), (2110, 30145), (2108, 30145), (2620, 30145), (18494, 5569), (95, 7584), (8223, 7584), (63, 30144), (62, 30145), (60, 30145), (2143, 5536), (572, 30145), (18526, 13729), (24680, 5014), (75, 7584), (25192, 4502), (3112, 5014), (26696, 5014), (8203, 7584), (25688, 5030), (591, 7584), (2639, 5536), (8719, 7584), (24696, 6022), (127, 7552), (126, 30081)]
private def lf_14 : List (Nat × Nat) := [(124, 30081), (636, 30081), (2172, 30081), (19022, 13729), (127, 29056)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 107 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 107
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 14 2

private def g_s2 : Graph := extend g_s1 1 4

private def g_s3 : Graph := extend g_s2 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 19 (extend g_s3 8 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1052) (b := 4481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 15269) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 1052) (b := 31201) sub' (by decide)
  · exact good_sound (a := 1052) (b := 20929) sub' (by decide)
  · exact good_sound (a := 1052) (b := 4480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1052) (b := 31713) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_1
  · exact good_sound (a := 1052) (b := 31169) sub' (by decide)
  · exact good_sound (a := 1052) (b := 4480) sub' (by decide)
  · exact good_sound (a := 1052) (b := 29121) sub' (by decide)
  · exact good_sound (a := 1052) (b := 20865) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s2 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 21 (extend g_s2 10 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17004) (b := 5523) sub' (by decide)
  · exact good_sound (a := 17004) (b := 5522) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1048) (b := 31719) sub' (by decide)
  · exact good_sound (a := 17004) (b := 5522) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17004) (b := 5522) sub' (by decide)
  · exact good_sound (a := 17004) (b := 5522) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 17004) (b := 15763) sub' (by decide)
  · exact good_sound (a := 17004) (b := 5522) sub' (by decide)
  · exact good_sound (a := 17004) (b := 13715) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 24 (extend g_s1 1 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 1 10

private def g_s5 : Graph := extend g_s4 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 29 (extend g_s5 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 38 (extend g_s5 8 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1052) (b := 4481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 15269) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 29 _ sub' cert_5
  · exact good_sound (a := 1052) (b := 31201) sub' (by decide)
  · exact good_sound (a := 1052) (b := 20929) sub' (by decide)
  · exact good_sound (a := 1052) (b := 4480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1052) (b := 31713) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_6
  · exact good_sound (a := 1052) (b := 31169) sub' (by decide)
  · exact good_sound (a := 1052) (b := 4480) sub' (by decide)
  · exact good_sound (a := 1052) (b := 29121) sub' (by decide)
  · exact good_sound (a := 1052) (b := 20865) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 39 (extend g_s4 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 40 (extend g_s4 10 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16508) (b := 5507) sub' (by decide)
  · exact good_sound (a := 16508) (b := 5506) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1048) (b := 31719) sub' (by decide)
  · exact good_sound (a := 17004) (b := 5522) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16508) (b := 5506) sub' (by decide)
  · exact good_sound (a := 16508) (b := 5506) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 16508) (b := 15747) sub' (by decide)
  · exact good_sound (a := 16508) (b := 5506) sub' (by decide)
  · exact good_sound (a := 16508) (b := 13699) sub' (by decide)
  · exact sound deg 3 40 _ sub' cert_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 43 (extend g_s1 1 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16508) (b := 4483) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 17500) (b := 14755) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_4
  · exact good_sound (a := 16508) (b := 4482) sub' (by decide)
  · exact good_sound (a := 16508) (b := 4482) sub' (by decide)
  · exact good_sound (a := 17500) (b := 15267) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 16508) (b := 14723) sub' (by decide)
  · exact good_sound (a := 16508) (b := 4482) sub' (by decide)
  · exact good_sound (a := 16508) (b := 12675) sub' (by decide)
  · exact sound deg 4 43 _ sub' cert_9

private def g_s6 : Graph := extend g_0 14 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 47 (extend g_s6 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 48 (extend g_s6 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 54 (extend g_s6 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 59 (extend g_s6 8 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16508) (b := 4481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 15269) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 47 _ sub' cert_10
  · exact good_sound (a := 17502) (b := 14753) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_11
  · exact good_sound (a := 16508) (b := 4480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17502) (b := 15265) sub' (by decide)
  · exact sound deg 6 54 _ sub' cert_12
  · exact good_sound (a := 16508) (b := 14721) sub' (by decide)
  · exact good_sound (a := 16508) (b := 4480) sub' (by decide)
  · exact good_sound (a := 16508) (b := 12673) sub' (by decide)
  · exact sound deg 2 59 _ sub' cert_13

private def g_s7 : Graph := extend g_0 14 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 61 (extend g_s7 2 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 62 (extend g_s7 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 68 (extend g_s7 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 74 (extend g_s7 2 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17016) (b := 4487) sub' (by decide)
  · exact good_sound (a := 17016) (b := 4486) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 61 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 18008) (b := 14759) sub' (by decide)
  · exact sound deg 6 62 _ sub' cert_15
  · exact good_sound (a := 17016) (b := 4486) sub' (by decide)
  · exact good_sound (a := 17016) (b := 4486) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 68 _ sub' cert_16
  · exact good_sound (a := 17016) (b := 14727) sub' (by decide)
  · exact good_sound (a := 17016) (b := 4486) sub' (by decide)
  · exact good_sound (a := 17016) (b := 12679) sub' (by decide)
  · exact sound deg 3 74 _ sub' cert_17

private def g_s8 : Graph := extend g_0 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 77 (extend g_s8 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 78 (extend g_s8 5 4) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 81 (extend g_s9 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 82 (extend g_s9 8 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1084) (b := 4481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 15269) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 81 _ sub' cert_20
  · exact good_sound (a := 17502) (b := 14753) sub' (by decide)
  · exact good_sound (a := 1084) (b := 31169) sub' (by decide)
  · exact good_sound (a := 1084) (b := 4480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17502) (b := 15265) sub' (by decide)
  · exact sound deg 6 82 _ sub' cert_21
  · exact good_sound (a := 1084) (b := 31169) sub' (by decide)
  · exact good_sound (a := 1084) (b := 4480) sub' (by decide)
  · exact good_sound (a := 1084) (b := 31169) sub' (by decide)
  · exact good_sound (a := 1084) (b := 31169) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 87 (extend g_s8 5 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19544) (b := 5031) sub' (by decide)
  · exact good_sound (a := 19544) (b := 5030) sub' (by decide)
  · exact good_sound (a := 19544) (b := 5030) sub' (by decide)
  · exact sound deg 2 77 _ sub' cert_18
  · exact sound deg 3 78 _ sub' cert_19
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19544) (b := 5030) sub' (by decide)
  · exact good_sound (a := 19544) (b := 5030) sub' (by decide)
  · exact good_sound (a := 19544) (b := 5030) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 19544) (b := 5030) sub' (by decide)
  · exact good_sound (a := 19544) (b := 13223) sub' (by decide)
  · exact sound deg 3 87 _ sub' cert_22

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 89 (extend g_0 14 12) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_0 14 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 91 (extend g_s10 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 94 (extend g_s10 8 6) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 8 10

private def g_s12 : Graph := extend g_s11 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 97 (extend g_s12 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 6 98 (extend g_s12 4 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 32224) sub' (by decide)
  · exact good_sound (a := 30) (b := 32225) sub' (by decide)
  · exact good_sound (a := 28) (b := 32225) sub' (by decide)
  · exact good_sound (a := 24) (b := 32743) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 95) (b := 7584) sub' (by decide)
  · exact good_sound (a := 152) (b := 32359) sub' (by decide)
  · exact good_sound (a := 280) (b := 32359) sub' (by decide)
  · exact good_sound (a := 540) (b := 32225) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 97 _ sub' cert_26
  · exact sound deg 6 98 _ sub' cert_27
  · exact good_sound (a := 8223) (b := 7584) sub' (by decide)
  · exact good_sound (a := 16414) (b := 15841) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2111) (b := 30144) sub' (by decide)
  · exact good_sound (a := 2110) (b := 30145) sub' (by decide)
  · exact good_sound (a := 2108) (b := 30145) sub' (by decide)
  · exact good_sound (a := 2108) (b := 30145) sub' (by decide)
  · exact good_sound (a := 2108) (b := 30145) sub' (by decide)
  · exact good_sound (a := 2108) (b := 30145) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 25688) (b := 7078) sub' (by decide)
  · exact good_sound (a := 25688) (b := 7078) sub' (by decide)
  · exact good_sound (a := 2620) (b := 30145) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 25688) (b := 7078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18494) (b := 5569) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 106 (extend g_s10 8 14) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16510) (b := 4481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 15269) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 91 _ sub' cert_24
  · exact good_sound (a := 17502) (b := 14753) sub' (by decide)
  · exact sound deg 2 94 _ sub' cert_25
  · exact good_sound (a := 127) (b := 4480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17502) (b := 15265) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 16510) (b := 14721) sub' (by decide)
  · exact good_sound (a := 127) (b := 4480) sub' (by decide)
  · exact good_sound (a := 16510) (b := 12673) sub' (by decide)
  · exact sound deg 2 106 _ sub' cert_28

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 17496) (b := 15271) sub' (by decide)
  · exact good_sound (a := 17496) (b := 15271) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 17496) (b := 15271) sub' (by decide)
  · exact good_sound (a := 17624) (b := 14887) sub' (by decide)
  · exact good_sound (a := 17752) (b := 14887) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 17496) (b := 15271) sub' (by decide)
  · exact node_8 deg sub'
  · exact sound deg 2 89 _ sub' cert_23
  · exact node_10 deg sub'
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30062

theorem PEqualNP.Outside.L_lib_30062 : let N : List (List ℕ) := [[1, 12], [2, 3], [4, 9], [2, 4], [5, 10], [6, 11], [0, 14], [3, 8], [1, 3], [4, 5], [5, 6], [6, 13], [1, 7], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30062.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
