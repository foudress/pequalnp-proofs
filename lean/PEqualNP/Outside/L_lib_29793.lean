import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29793

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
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
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 136, 63, 0, 0, 0, 136, 68, 77, 136, 84, 92, 137, 108]), (12, [138, 2, 139, 23, 140, 0, 0, 141, 142, 25, 143, 144, 0, 145]), (11, [146, 3, 146, 0, 0, 147, 146, 146, 146, 19, 146, 0, 22, 148]), (13, [0, 4, 149, 150, 151, 151, 0, 152, 153, 154, 155, 156, 157, 0]), (4, [158, 5, 159, 160, 0, 0, 12, 161, 162, 163, 164, 165, 0, 166]), (5, [6, 9, 167, 168, 169, 0, 0, 170, 171, 172, 173, 174, 175, 0]), (8, [176, 0, 0, 177, 178, 179, 176, 176, 0, 180, 7, 8, 181, 182]), (2, [183, 184, 0, 0, 184, 185, 183, 183, 183, 186, 0, 187, 188, 189]), (10, [190, 191, 191, 0, 191, 192, 190, 190, 190, 193, 0, 0, 194, 195]), (8, [176, 0, 0, 177, 196, 179, 176, 176, 0, 180, 10, 11, 181, 182]), (2, [183, 184, 0, 0, 184, 197, 183, 183, 183, 186, 0, 187, 188, 189]), (10, [190, 191, 191, 0, 191, 198, 190, 190, 190, 193, 0, 0, 194, 195]), (5, [13, 16, 167, 168, 169, 0, 0, 170, 171, 172, 173, 174, 175, 0]), (8, [178, 0, 0, 199, 178, 178, 200, 178, 0, 201, 14, 15, 202, 196]), (2, [203, 204, 0, 0, 185, 185, 204, 203, 203, 204, 0, 205, 206, 207]), (10, [208, 209, 209, 0, 192, 192, 209, 208, 208, 209, 0, 0, 210, 211]), (8, [212, 0, 0, 213, 196, 196, 212, 212, 0, 214, 17, 18, 215, 216]), (2, [217, 197, 0, 0, 197, 197, 217, 217, 217, 218, 0, 219, 220, 185]), (10, [221, 198, 198, 0, 198, 198, 221, 221, 221, 222, 0, 0, 223, 192]), (8, [196, 0, 0, 224, 196, 196, 225, 196, 0, 226, 20, 21, 227, 196]), (2, [228, 229, 0, 0, 230, 231, 229, 228, 228, 229, 0, 232, 233, 234]), (9, [235, 236, 0, 0, 237, 238, 236, 235, 235, 0, 239, 240, 241, 242]), (13, [0, 243, 149, 244, 245, 245, 0, 152, 153, 246, 155, 156, 157, 0]), (11, [247, 247, 247, 0, 0, 248, 247, 247, 247, 247, 247, 0, 24, 249]), (13, [0, 243, 149, 244, 245, 245, 0, 152, 153, 246, 155, 156, 157, 0]), (1, [250, 0, 0, 251, 26, 252, 253, 250, 250, 0, 61, 62, 254, 255]), (11, [256, 256, 256, 0, 0, 257, 256, 256, 256, 27, 256, 0, 60, 258]), (13, [0, 259, 149, 150, 151, 151, 0, 152, 153, 28, 155, 156, 157, 0]), (6, [0, 0, 260, 261, 29, 262, 0, 263, 264, 260, 260, 260, 265, 266]), (4, [158, 267, 159, 160, 0, 0, 30, 161, 162, 45, 164, 165, 0, 166]), (5, [31, 268, 167, 168, 169, 0, 0, 170, 171, 38, 173, 174, 175, 0]), (10, [269, 269, 269, 0, 32, 270, 269, 269, 269, 35, 0, 0, 271, 272])]
private def br_1 : List (Nat × List Nat) := [(8, [178, 0, 0, 199, 178, 178, 273, 178, 0, 33, 34, 274, 202, 196]), (9, [275, 276, 0, 0, 277, 277, 276, 278, 279, 0, 280, 281, 282, 283]), (2, [284, 285, 0, 0, 286, 286, 285, 284, 284, 285, 0, 287, 288, 289]), (8, [178, 0, 0, 199, 178, 178, 273, 178, 0, 36, 37, 209, 202, 196]), (9, [275, 276, 0, 0, 277, 277, 276, 278, 279, 0, 280, 281, 282, 283]), (2, [284, 204, 0, 0, 286, 286, 204, 284, 284, 204, 0, 205, 206, 207]), (10, [290, 290, 290, 0, 39, 270, 290, 290, 290, 42, 0, 0, 291, 292]), (8, [293, 0, 0, 294, 196, 196, 293, 293, 0, 40, 41, 295, 296, 297]), (9, [275, 298, 0, 0, 299, 299, 300, 301, 302, 0, 303, 304, 305, 277]), (2, [306, 306, 0, 0, 307, 307, 306, 306, 306, 307, 0, 308, 309, 310]), (8, [293, 0, 0, 294, 196, 196, 293, 293, 0, 43, 44, 295, 296, 297]), (9, [275, 298, 0, 0, 299, 299, 300, 301, 302, 0, 303, 304, 305, 277]), (2, [306, 306, 0, 0, 307, 307, 306, 306, 306, 307, 0, 308, 309, 310]), (5, [46, 268, 167, 168, 169, 0, 0, 170, 171, 53, 173, 174, 175, 0]), (10, [269, 269, 269, 0, 47, 311, 269, 269, 269, 50, 0, 0, 271, 312]), (8, [178, 0, 0, 199, 178, 178, 273, 178, 0, 48, 49, 274, 202, 196]), (9, [313, 276, 0, 0, 314, 277, 276, 278, 279, 0, 280, 281, 282, 283]), (2, [284, 285, 0, 0, 286, 286, 285, 284, 284, 285, 0, 287, 288, 289]), (8, [178, 0, 0, 199, 178, 178, 273, 178, 0, 51, 52, 209, 202, 196]), (9, [313, 276, 0, 0, 314, 277, 276, 278, 279, 0, 280, 281, 282, 283]), (2, [284, 204, 0, 0, 286, 286, 204, 284, 284, 204, 0, 205, 206, 207]), (10, [290, 290, 290, 0, 54, 311, 290, 290, 290, 57, 0, 0, 291, 292]), (8, [293, 0, 0, 294, 196, 196, 293, 293, 0, 55, 56, 295, 296, 297]), (9, [313, 298, 0, 0, 314, 299, 300, 301, 302, 0, 303, 304, 305, 277]), (2, [306, 306, 0, 0, 307, 307, 306, 306, 306, 307, 0, 308, 309, 310]), (8, [293, 0, 0, 294, 196, 196, 293, 293, 0, 58, 59, 295, 296, 297]), (9, [313, 298, 0, 0, 314, 299, 300, 301, 302, 0, 303, 304, 305, 277]), (2, [306, 306, 0, 0, 307, 307, 306, 306, 306, 307, 0, 308, 309, 310]), (13, [0, 315, 149, 244, 245, 245, 0, 152, 153, 246, 155, 156, 157, 0]), (2, [316, 316, 0, 0, 317, 318, 316, 316, 316, 317, 0, 319, 317, 320]), (10, [321, 321, 321, 0, 322, 270, 321, 321, 321, 322, 0, 0, 322, 272]), (8, [323, 0, 0, 64, 323, 323, 66, 323, 0, 67, 324, 325, 326, 323])]
private def br_2 : List (Nat × List Nat) := [(12, [138, 327, 139, 65, 140, 0, 0, 141, 142, 328, 143, 144, 0, 145]), (11, [247, 224, 224, 0, 0, 248, 224, 247, 247, 224, 224, 0, 329, 249]), (12, [138, 225, 330, 331, 140, 0, 0, 141, 142, 332, 333, 144, 0, 145]), (9, [334, 300, 0, 0, 334, 334, 300, 334, 334, 0, 335, 336, 337, 334]), (0, [0, 0, 338, 69, 339, 339, 71, 0, 340, 72, 341, 342, 343, 339]), (12, [138, 344, 139, 70, 140, 0, 0, 345, 346, 347, 143, 144, 0, 145]), (11, [247, 348, 348, 0, 0, 248, 348, 349, 350, 348, 348, 0, 351, 249]), (12, [138, 352, 353, 354, 140, 0, 0, 355, 356, 357, 358, 144, 0, 145]), (9, [359, 300, 0, 0, 359, 359, 300, 73, 75, 0, 360, 361, 337, 359]), (12, [138, 362, 363, 364, 140, 0, 0, 365, 366, 74, 367, 144, 0, 145]), (8, [332, 0, 0, 328, 368, 369, 332, 332, 0, 368, 370, 371, 368, 372]), (12, [138, 362, 363, 364, 140, 0, 0, 365, 366, 76, 367, 144, 0, 145]), (8, [373, 0, 0, 328, 373, 373, 332, 332, 0, 373, 374, 375, 376, 373]), (7, [377, 0, 378, 78, 377, 377, 80, 0, 0, 81, 379, 380, 381, 377]), (12, [138, 382, 139, 79, 140, 0, 0, 141, 383, 384, 143, 144, 0, 145]), (11, [247, 385, 385, 0, 0, 248, 385, 247, 386, 385, 385, 0, 387, 249]), (12, [138, 388, 389, 390, 140, 0, 0, 141, 391, 392, 393, 144, 0, 145]), (9, [394, 300, 0, 0, 394, 394, 300, 394, 82, 0, 395, 396, 337, 394]), (12, [138, 397, 363, 364, 140, 0, 0, 141, 398, 83, 367, 144, 0, 145]), (8, [332, 0, 0, 328, 399, 369, 332, 332, 0, 399, 400, 401, 399, 372]), (2, [402, 85, 0, 0, 402, 402, 87, 402, 402, 88, 0, 403, 404, 402]), (8, [323, 0, 0, 405, 323, 323, 86, 323, 0, 406, 229, 325, 326, 323]), (12, [138, 407, 407, 408, 140, 0, 0, 141, 142, 316, 409, 144, 0, 145]), (12, [138, 228, 139, 408, 140, 0, 0, 141, 142, 316, 409, 144, 0, 145]), (8, [323, 0, 0, 405, 323, 323, 89, 323, 0, 90, 229, 325, 326, 323]), (12, [138, 225, 330, 408, 140, 0, 0, 141, 142, 410, 409, 144, 0, 145]), (9, [334, 300, 0, 0, 334, 334, 300, 334, 334, 0, 91, 336, 337, 334]), (12, [138, 226, 139, 408, 140, 0, 0, 141, 142, 411, 409, 144, 0, 145]), (10, [412, 93, 412, 0, 412, 412, 96, 412, 412, 97, 0, 0, 413, 412]), (12, [138, 94, 139, 414, 140, 0, 0, 141, 142, 321, 143, 144, 0, 145]), (8, [323, 0, 0, 415, 323, 323, 225, 323, 0, 416, 95, 417, 326, 323]), (2, [418, 229, 0, 0, 418, 418, 229, 418, 418, 229, 0, 419, 420, 418])]
private def br_3 : List (Nat × List Nat) := [(12, [138, 421, 139, 414, 140, 0, 0, 141, 142, 321, 143, 144, 0, 145]), (12, [138, 98, 139, 414, 140, 0, 0, 141, 142, 100, 143, 144, 0, 145]), (8, [323, 0, 0, 415, 323, 323, 225, 323, 0, 226, 99, 417, 326, 323]), (2, [418, 229, 0, 0, 418, 418, 229, 418, 418, 229, 0, 422, 420, 418]), (1, [250, 0, 0, 423, 101, 252, 253, 250, 250, 0, 107, 423, 254, 255]), (6, [0, 0, 424, 425, 102, 262, 0, 426, 427, 424, 424, 425, 428, 266]), (2, [418, 316, 0, 0, 418, 418, 316, 418, 418, 103, 0, 105, 420, 418]), (8, [323, 0, 0, 415, 323, 323, 410, 323, 0, 104, 229, 417, 326, 323]), (9, [334, 300, 0, 0, 334, 334, 300, 334, 334, 0, 429, 430, 337, 334]), (8, [323, 0, 0, 415, 323, 323, 332, 323, 0, 106, 431, 417, 326, 323]), (9, [334, 300, 0, 0, 334, 334, 300, 334, 334, 0, 429, 430, 337, 334]), (2, [402, 316, 0, 0, 402, 402, 316, 402, 402, 432, 0, 319, 404, 402]), (5, [433, 109, 434, 122, 435, 0, 0, 436, 437, 124, 438, 439, 440, 0]), (11, [441, 110, 441, 0, 0, 118, 441, 441, 441, 119, 441, 0, 442, 443]), (12, [138, 111, 139, 247, 140, 0, 0, 141, 142, 256, 143, 144, 0, 145]), (4, [158, 112, 159, 160, 0, 0, 115, 161, 162, 163, 164, 165, 0, 166]), (8, [176, 0, 0, 177, 196, 179, 176, 176, 0, 180, 113, 114, 181, 182]), (2, [183, 184, 0, 0, 184, 444, 183, 183, 183, 186, 0, 187, 188, 445]), (10, [190, 191, 191, 0, 191, 446, 190, 190, 190, 193, 0, 0, 194, 447]), (8, [212, 0, 0, 448, 196, 196, 212, 212, 0, 449, 116, 117, 215, 216]), (2, [217, 444, 0, 0, 444, 444, 217, 217, 217, 450, 0, 451, 452, 453]), (10, [221, 446, 446, 0, 446, 446, 221, 221, 221, 454, 0, 0, 455, 456]), (12, [138, 147, 139, 248, 140, 0, 0, 141, 142, 257, 143, 144, 0, 145]), (8, [212, 0, 0, 448, 196, 196, 212, 212, 0, 449, 120, 121, 215, 216]), (2, [217, 457, 0, 0, 457, 457, 217, 217, 217, 450, 0, 451, 458, 453]), (9, [459, 460, 0, 0, 460, 460, 459, 459, 459, 0, 461, 459, 462, 463]), (11, [168, 168, 168, 0, 0, 123, 168, 168, 168, 168, 168, 0, 464, 465]), (12, [138, 147, 139, 248, 140, 0, 0, 141, 142, 257, 143, 144, 0, 145]), (10, [290, 290, 290, 0, 125, 131, 290, 290, 290, 132, 0, 0, 291, 292]), (11, [172, 172, 172, 0, 0, 126, 172, 172, 172, 127, 172, 0, 466, 467]), (12, [468, 147, 469, 248, 140, 0, 0, 470, 471, 257, 472, 144, 0, 473]), (8, [293, 0, 0, 474, 196, 196, 293, 293, 0, 128, 130, 475, 296, 297])]
private def br_4 : List (Nat × List Nat) := [(9, [476, 460, 0, 0, 477, 477, 300, 478, 479, 0, 480, 481, 482, 129]), (12, [483, 484, 485, 249, 140, 0, 0, 486, 487, 488, 472, 144, 0, 488]), (2, [306, 306, 0, 0, 489, 489, 306, 306, 306, 489, 0, 490, 309, 310]), (12, [138, 491, 139, 492, 140, 0, 0, 141, 142, 270, 143, 144, 0, 145]), (8, [293, 0, 0, 474, 493, 493, 293, 293, 0, 133, 135, 475, 296, 297]), (9, [476, 460, 0, 0, 477, 477, 300, 478, 479, 0, 480, 481, 482, 134]), (12, [483, 484, 485, 494, 140, 0, 0, 486, 487, 488, 495, 144, 0, 488]), (2, [306, 306, 0, 0, 489, 489, 306, 306, 306, 489, 0, 490, 309, 310])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(11701, 586), (11701, 4682), (7573, 8810), (7188, 9195), (4112, 12271), (7572, 8811), (7444, 8939), (7184, 9199), (6160, 10223), (15765, 618), (4634, 3525), (4634, 11749), (4634, 11717), (11316, 971), (8248, 4039), (8240, 4047), (11700, 587), (11572, 715), (8760, 3527), (11312, 975), (10288, 1999), (12336, 4047), (3477, 8810), (3092, 9195), (24, 4039), (3476, 8811), (3348, 8939), (536, 3527), (3088, 9199), (2064, 10223), (11669, 618), (3124, 971)]
private def lf_1 : List (Nat × Nat) := [(56, 4039), (48, 4047), (3508, 587), (3380, 715), (568, 3527), (3120, 975), (2096, 1999), (4144, 4047), (30, 449), (3094, 8681), (433, 3654), (30, 8673), (3094, 9193), (30, 12769), (30, 8641), (538, 453), (22, 11753), (8246, 3529), (534, 11753), (2070, 9705), (4118, 11753), (8214, 3561), (538, 1477), (1046, 10729), (9270, 2505), (1558, 10729), (5142, 10729), (9238, 2537), (8625, 3654), (54, 3529), (1078, 2505), (441, 3654)]
private def lf_2 : List (Nat × Nat) := [(8254, 449), (953, 3142), (4529, 3654), (8762, 453), (1465, 582), (1465, 2630), (1465, 4678), (1465, 8774), (8762, 1477), (2481, 1606), (2481, 5702), (2481, 9798), (62, 449), (3126, 457), (3126, 969), (62, 4545), (62, 8641), (570, 453), (566, 3529), (2102, 1481), (4150, 3529), (570, 1477), (1590, 2505), (5174, 2505), (8633, 3654), (4126, 449), (7190, 9193), (12721, 3654), (4634, 453), (9657, 582), (4118, 12265), (4634, 8677)]
private def lf_3 : List (Nat × Nat) := [(9657, 2630), (9657, 4678), (4634, 8645), (4126, 3009), (10673, 578), (4626, 11757), (4126, 11233), (8637, 3650), (8637, 2626), (10673, 4674), (4126, 11201), (8762, 7621), (8248, 8135), (8240, 8143), (8760, 7623), (4120, 4039), (4120, 12263), (4120, 12231), (4632, 451), (7700, 8683), (4632, 8675), (8637, 66), (8637, 4162), (4632, 8643), (4632, 3527), (4632, 11751), (4632, 11719), (8242, 4045), (8243, 3652), (7700, 8296), (4632, 8288), (8243, 4036)]
private def lf_4 : List (Nat × Nat) := [(8243, 3908), (8243, 7748), (4632, 8256), (18, 12269), (50, 4045), (8760, 1479), (4632, 9703), (8760, 5575), (4632, 9671), (8760, 449), (9780, 2505), (5009, 11374), (445, 578), (8752, 3535), (9136, 3151), (9008, 3279), (445, 3650), (445, 2626), (445, 4674), (445, 8770), (8760, 455), (1457, 582), (8756, 3529), (1457, 2630), (1457, 4678), (1457, 8774), (568, 1479), (568, 5575), (568, 9671), (568, 449), (1588, 457), (1588, 2505)]
private def lf_5 : List (Nat × Nat) := [(568, 4545), (568, 8641), (562, 3533), (560, 3535), (8637, 578), (944, 3151), (816, 3279), (1584, 463), (2608, 1487), (4656, 3535), (568, 455), (564, 3529), (2612, 1481), (568, 4551), (568, 8647), (536, 9703), (536, 9671), (913, 11374), (528, 11759), (8242, 8141), (4632, 455), (4628, 11755), (4632, 8679), (6676, 9707), (4632, 8647), (4632, 1479), (5652, 10731), (8625, 3662), (11697, 590), (10673, 1614), (12721, 3662), (7190, 8681)]
private def lf_6 : List (Nat × Nat) := [(7700, 8681), (8633, 7750), (4124, 449), (4120, 449), (4632, 449), (5144, 449), (9137, 3150), (12209, 78), (11185, 1102), (8637, 4674), (11317, 970), (8241, 4046), (11573, 714), (11313, 974), (10289, 1998), (12337, 4046), (7190, 8297), (7318, 8297), (7446, 8297), (7700, 8297), (8249, 3654), (8249, 4038), (8249, 3910), (8249, 7750), (4126, 65), (4124, 65), (4120, 65), (4254, 65), (4382, 65), (4632, 65), (5144, 65), (8753, 3534)]
private def lf_7 : List (Nat × Nat) := [(11825, 462), (10801, 1486), (7190, 8809), (4124, 963), (4120, 963), (7318, 8809), (7446, 8809), (5144, 963), (5008, 11375), (4632, 8673), (8080, 8303), (7056, 9327), (4632, 8641), (9009, 3278), (12081, 206), (11057, 1230), (13105, 3278), (8369, 3918), (11445, 842), (11441, 846), (10417, 1870), (12465, 3918), (7190, 8425), (7446, 8425), (7700, 8425), (8377, 3654), (8377, 3910), (8377, 7750), (4126, 193), (4124, 193), (4120, 193), (4382, 193)]
private def lf_8 : List (Nat × Nat) := [(4632, 193), (5144, 193), (8881, 3406), (11953, 334), (10929, 1358), (7190, 8937), (7446, 8937), (4880, 11503), (7952, 8431), (6928, 9455), (8629, 3658), (10677, 1610), (12725, 3658), (8633, 582), (9145, 70), (4118, 449), (4120, 967), (5144, 967), (4628, 449), (7696, 8687), (9653, 2634), (13749, 2634), (4120, 1991), (8633, 1606), (9145, 1094), (10673, 1606), (8629, 2634), (6166, 9705), (12725, 2634), (4634, 1477), (6166, 10217), (10165, 2122)]
private def lf_9 : List (Nat × Nat) := [(8243, 3660), (8243, 2120), (8243, 4044), (8243, 3916), (8243, 7756), (8637, 1602), (6672, 9711), (6676, 9705), (9141, 3146), (3509, 8778), (3124, 9163), (48, 12239), (3508, 8779), (3380, 8907), (3120, 9167), (2096, 10191), (4144, 12239), (570, 3525), (570, 7621), (570, 11717), (54, 11721), (538, 8645), (1078, 10697), (538, 9669), (3126, 8649), (3126, 9161), (566, 11721), (2102, 9673), (4150, 11721), (570, 8645), (1590, 10697), (5174, 10697)]
private def lf_10 : List (Nat × Nat) := [(570, 9669), (54, 12233), (4150, 12233), (62, 3009), (562, 11725), (62, 4033), (62, 7105), (62, 11201), (56, 8135), (56, 12231), (568, 7623), (568, 11719), (5525, 8810), (5140, 9195), (5524, 8811), (5396, 8939), (5136, 9199), (13717, 618), (1588, 8649), (1588, 10697), (945, 11342), (560, 11727), (944, 11343), (816, 11471), (1584, 8655), (2608, 9679), (4656, 11727), (4509, 8770), (4126, 9153), (4124, 9155), (4508, 8771), (4380, 8899)]
private def lf_11 : List (Nat × Nat) := [(13201, 3182), (564, 11721), (2612, 9673), (4634, 9701), (4120, 10215), (8625, 1606), (4120, 10183), (5144, 9155)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 136 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 136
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

private def g_s1 : Graph := extend g_0 3 0

private def g_s2 : Graph := extend g_s1 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 19 (extend g_s2 11 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 22 (extend g_s2 11 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4634) (b := 3525) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 4634) (b := 3525) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4634) (b := 11749) sub' (by decide)
  · exact good_sound (a := 4634) (b := 3525) sub' (by decide)
  · exact good_sound (a := 4634) (b := 3525) sub' (by decide)
  · exact good_sound (a := 4634) (b := 3525) sub' (by decide)
  · exact sound deg 3 19 _ sub' cert_1
  · exact good_sound (a := 4634) (b := 3525) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 22 _ sub' cert_2
  · exact good_sound (a := 4634) (b := 11717) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 23 (extend g_s1 12 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 12 9

private def g_s4 : Graph := extend g_s3 1 4

private def g_s5 : Graph := extend g_s4 11 9

private def g_s6 : Graph := extend g_s5 13 9

private def g_s7 : Graph := extend g_s6 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 30 (extend g_s7 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 45 (extend g_s7 4 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3477) (b := 8810) sub' (by decide)
  · exact good_sound (a := 18) (b := 12269) sub' (by decide)
  · exact good_sound (a := 3092) (b := 9195) sub' (by decide)
  · exact good_sound (a := 24) (b := 4039) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 30 _ sub' cert_4
  · exact good_sound (a := 3476) (b := 8811) sub' (by decide)
  · exact good_sound (a := 3348) (b := 8939) sub' (by decide)
  · exact sound deg 5 45 _ sub' cert_5
  · exact good_sound (a := 3088) (b := 9199) sub' (by decide)
  · exact good_sound (a := 2064) (b := 10223) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11669) (b := 618) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8243) (b := 3652) sub' (by decide)
  · exact good_sound (a := 7700) (b := 8296) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 4632) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8243) (b := 4036) sub' (by decide)
  · exact good_sound (a := 8243) (b := 3908) sub' (by decide)
  · exact good_sound (a := 8243) (b := 3652) sub' (by decide)
  · exact good_sound (a := 8243) (b := 3652) sub' (by decide)
  · exact good_sound (a := 8243) (b := 3652) sub' (by decide)
  · exact good_sound (a := 8243) (b := 7748) sub' (by decide)
  · exact good_sound (a := 4632) (b := 8256) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8242) (b := 4045) sub' (by decide)
  · exact good_sound (a := 11316) (b := 971) sub' (by decide)
  · exact good_sound (a := 8248) (b := 4039) sub' (by decide)
  · exact good_sound (a := 8240) (b := 4047) sub' (by decide)
  · exact good_sound (a := 8240) (b := 4047) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11700) (b := 587) sub' (by decide)
  · exact good_sound (a := 11572) (b := 715) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 11312) (b := 975) sub' (by decide)
  · exact good_sound (a := 10288) (b := 1999) sub' (by decide)
  · exact good_sound (a := 12336) (b := 4047) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 60 (extend g_s4 11 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4632) (b := 3527) sub' (by decide)
  · exact good_sound (a := 4632) (b := 3527) sub' (by decide)
  · exact good_sound (a := 4632) (b := 3527) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4632) (b := 11751) sub' (by decide)
  · exact good_sound (a := 4632) (b := 3527) sub' (by decide)
  · exact good_sound (a := 4632) (b := 3527) sub' (by decide)
  · exact good_sound (a := 4632) (b := 3527) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 4632) (b := 3527) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 60 _ sub' cert_6
  · exact good_sound (a := 4632) (b := 11719) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 61 (extend g_s3 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 62 (extend g_s3 1 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4632) (b := 451) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7700) (b := 8683) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4632) (b := 8675) sub' (by decide)
  · exact good_sound (a := 8637) (b := 66) sub' (by decide)
  · exact good_sound (a := 4632) (b := 451) sub' (by decide)
  · exact good_sound (a := 4632) (b := 451) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 61 _ sub' cert_7
  · exact sound deg 2 62 _ sub' cert_8
  · exact good_sound (a := 8637) (b := 4162) sub' (by decide)
  · exact good_sound (a := 4632) (b := 8643) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7573) (b := 8810) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 7188) (b := 9195) sub' (by decide)
  · exact sound deg 3 23 _ sub' cert_3
  · exact good_sound (a := 4112) (b := 12271) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7572) (b := 8811) sub' (by decide)
  · exact good_sound (a := 7444) (b := 8939) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 7184) (b := 9199) sub' (by decide)
  · exact good_sound (a := 6160) (b := 10223) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15765) (b := 618) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 63 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 68 (extend g_0 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 77 (extend g_0 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 84 (extend g_0 3 10) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 93 (extend g_s8 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 96 (extend g_s8 10 6) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 98 (extend g_s9 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 100 (extend g_s9 12 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7573) (b := 8810) sub' (by decide)
  · exact sound deg 3 98 _ sub' cert_15
  · exact good_sound (a := 7188) (b := 9195) sub' (by decide)
  · exact good_sound (a := 4120) (b := 1991) sub' (by decide)
  · exact good_sound (a := 4112) (b := 12271) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7572) (b := 8811) sub' (by decide)
  · exact good_sound (a := 7444) (b := 8939) sub' (by decide)
  · exact sound deg 6 100 _ sub' cert_16
  · exact good_sound (a := 7184) (b := 9199) sub' (by decide)
  · exact good_sound (a := 6160) (b := 10223) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15765) (b := 618) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9653) (b := 2634) sub' (by decide)
  · exact sound deg 4 93 _ sub' cert_13
  · exact good_sound (a := 9653) (b := 2634) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9653) (b := 2634) sub' (by decide)
  · exact good_sound (a := 9653) (b := 2634) sub' (by decide)
  · exact sound deg 2 96 _ sub' cert_14
  · exact good_sound (a := 9653) (b := 2634) sub' (by decide)
  · exact good_sound (a := 9653) (b := 2634) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13749) (b := 2634) sub' (by decide)
  · exact good_sound (a := 9653) (b := 2634) sub' (by decide)

private def g_s10 : Graph := extend g_0 3 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 109 (extend g_s10 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 122 (extend g_s10 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 124 (extend g_s10 5 9) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3509) (b := 8778) sub' (by decide)
  · exact sound deg 6 109 _ sub' cert_17
  · exact good_sound (a := 3124) (b := 9163) sub' (by decide)
  · exact sound deg 3 122 _ sub' cert_18
  · exact good_sound (a := 48) (b := 12239) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3508) (b := 8779) sub' (by decide)
  · exact good_sound (a := 3380) (b := 8907) sub' (by decide)
  · exact sound deg 6 124 _ sub' cert_19
  · exact good_sound (a := 3120) (b := 9167) sub' (by decide)
  · exact good_sound (a := 2096) (b := 10191) sub' (by decide)
  · exact good_sound (a := 4144) (b := 12239) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 11701) (b := 586) sub' (by decide)
  · exact sound deg 4 63 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11701) (b := 586) sub' (by decide)
  · exact sound deg 5 68 _ sub' cert_10
  · exact sound deg 5 77 _ sub' cert_11
  · exact good_sound (a := 11701) (b := 586) sub' (by decide)
  · exact sound deg 5 84 _ sub' cert_12
  · exact node_8 deg sub'
  · exact good_sound (a := 11701) (b := 4682) sub' (by decide)
  · exact node_10 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29793

theorem PEqualNP.Outside.L_lib_29793 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29793.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
