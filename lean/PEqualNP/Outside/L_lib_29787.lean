import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29787

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[6, 7], [2, 8], [3, 10], [0, 5], [2, 3], [0, 12], [7, 13], [1, 2], [2, 9], [3, 4], [3, 11], [3, 5], [0, 6], [7, 14], [1, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [1, 142, 0, 0, 0, 143, 144, 99, 145, 146, 147, 148, 149, 150, 151]), (14, [2, 0, 152, 3, 152, 152, 152, 0, 8, 75, 152, 152, 152, 152, 0]), (3, [0, 153, 154, 0, 155, 0, 156, 157, 158, 159, 154, 154, 160, 161, 162]), (12, [0, 163, 164, 4, 164, 164, 0, 165, 166, 167, 164, 164, 0, 6, 7]), (11, [168, 168, 168, 0, 169, 0, 168, 168, 170, 171, 168, 0, 5, 172, 173]), (5, [0, 174, 175, 176, 176, 0, 177, 178, 179, 180, 175, 175, 0, 181, 182]), (6, [183, 184, 185, 186, 185, 185, 0, 0, 187, 188, 185, 185, 185, 0, 189]), (13, [190, 191, 192, 193, 192, 192, 190, 0, 194, 195, 192, 192, 192, 0, 0]), (12, [0, 196, 164, 9, 164, 164, 0, 197, 14, 64, 164, 164, 0, 73, 74]), (11, [168, 168, 168, 0, 169, 0, 168, 168, 170, 10, 168, 0, 13, 172, 173]), (9, [198, 198, 198, 0, 0, 11, 198, 198, 199, 0, 198, 198, 12, 200, 201]), (3, [0, 153, 202, 0, 155, 0, 203, 204, 158, 159, 202, 202, 205, 206, 207]), (3, [0, 208, 209, 0, 155, 0, 210, 211, 212, 213, 209, 209, 205, 214, 215]), (5, [0, 174, 175, 176, 176, 0, 216, 217, 179, 180, 175, 175, 0, 218, 219]), (13, [220, 15, 192, 221, 192, 192, 220, 0, 52, 222, 192, 192, 192, 0, 0]), (6, [223, 16, 185, 224, 185, 185, 0, 0, 28, 225, 185, 185, 185, 0, 40]), (11, [226, 226, 226, 0, 227, 0, 226, 228, 17, 20, 226, 0, 27, 229, 230]), (1, [231, 0, 0, 232, 233, 234, 231, 235, 0, 236, 18, 19, 237, 238, 239]), (2, [240, 240, 0, 0, 241, 242, 240, 243, 244, 245, 0, 246, 247, 248, 249]), (10, [250, 250, 250, 0, 251, 252, 250, 253, 254, 255, 0, 0, 256, 257, 258]), (1, [231, 0, 0, 232, 21, 259, 231, 235, 0, 236, 25, 26, 260, 238, 239]), (3, [0, 153, 22, 0, 261, 0, 203, 262, 263, 264, 23, 24, 265, 266, 267]), (9, [268, 268, 269, 0, 0, 270, 268, 271, 268, 0, 272, 273, 274, 275, 276]), (9, [268, 268, 269, 0, 0, 270, 268, 271, 268, 0, 269, 273, 274, 275, 276]), (9, [268, 268, 269, 0, 0, 270, 268, 271, 268, 0, 269, 269, 274, 275, 276]), (2, [240, 240, 0, 0, 241, 242, 240, 243, 244, 245, 0, 246, 247, 248, 249]), (10, [250, 250, 250, 0, 251, 252, 250, 253, 254, 255, 0, 0, 256, 257, 258]), (5, [0, 174, 277, 278, 278, 0, 216, 279, 280, 281, 277, 277, 0, 282, 283]), (11, [228, 228, 228, 0, 169, 0, 228, 228, 29, 32, 228, 0, 39, 284, 285]), (1, [235, 0, 0, 286, 233, 287, 235, 235, 0, 288, 30, 31, 289, 290, 291]), (2, [292, 243, 0, 0, 293, 294, 292, 292, 295, 296, 0, 297, 298, 299, 300]), (10, [253, 253, 253, 0, 301, 302, 253, 253, 303, 304, 0, 0, 305, 306, 307])]
private def br_1 : List (Nat × List Nat) := [(1, [235, 0, 0, 286, 33, 308, 235, 235, 0, 288, 37, 38, 309, 290, 291]), (3, [0, 153, 34, 0, 155, 0, 203, 310, 158, 159, 35, 36, 212, 206, 207]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 311, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 269, 209, 313, 314]), (2, [292, 243, 0, 0, 293, 294, 292, 292, 295, 296, 0, 297, 298, 299, 300]), (10, [253, 253, 253, 0, 301, 302, 253, 253, 303, 304, 0, 0, 305, 306, 307]), (5, [0, 174, 175, 176, 176, 0, 216, 315, 179, 180, 175, 175, 0, 218, 219]), (11, [228, 228, 228, 0, 169, 0, 228, 228, 41, 44, 228, 0, 51, 284, 285]), (1, [235, 0, 0, 286, 233, 287, 235, 235, 0, 288, 42, 43, 289, 290, 291]), (2, [292, 243, 0, 0, 293, 294, 292, 292, 295, 296, 0, 297, 298, 299, 300]), (10, [253, 253, 253, 0, 301, 302, 253, 253, 303, 304, 0, 0, 305, 306, 307]), (1, [235, 0, 0, 286, 45, 308, 235, 235, 0, 288, 49, 50, 309, 290, 291]), (3, [0, 153, 46, 0, 155, 0, 203, 262, 158, 159, 47, 48, 212, 206, 207]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 311, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 269, 209, 313, 314]), (2, [292, 243, 0, 0, 293, 294, 292, 292, 295, 296, 0, 297, 298, 299, 300]), (10, [253, 253, 253, 0, 301, 302, 253, 253, 303, 304, 0, 0, 305, 306, 307]), (5, [0, 174, 175, 176, 176, 0, 216, 316, 179, 180, 175, 175, 0, 218, 219]), (11, [228, 228, 228, 0, 169, 0, 228, 228, 53, 56, 228, 0, 63, 284, 285]), (1, [235, 0, 0, 286, 233, 287, 235, 235, 0, 288, 54, 55, 289, 290, 291]), (2, [292, 243, 0, 0, 293, 294, 292, 292, 295, 296, 0, 297, 298, 299, 300]), (10, [253, 253, 253, 0, 301, 302, 253, 253, 303, 304, 0, 0, 305, 306, 307]), (1, [235, 0, 0, 286, 57, 308, 235, 235, 0, 288, 61, 62, 309, 290, 291]), (3, [0, 153, 58, 0, 155, 0, 203, 317, 158, 159, 59, 60, 212, 206, 207]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 311, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 269, 209, 313, 314]), (2, [292, 243, 0, 0, 293, 294, 292, 292, 295, 296, 0, 297, 298, 299, 300]), (10, [253, 253, 253, 0, 301, 302, 253, 253, 303, 304, 0, 0, 305, 306, 307]), (5, [0, 174, 175, 176, 176, 0, 216, 318, 179, 180, 175, 175, 0, 218, 219])]
private def br_2 : List (Nat × List Nat) := [(11, [319, 319, 319, 0, 169, 0, 319, 319, 320, 65, 319, 0, 72, 321, 322]), (1, [323, 0, 0, 324, 66, 308, 323, 323, 0, 325, 70, 71, 309, 326, 327]), (3, [0, 153, 67, 0, 155, 0, 203, 262, 158, 159, 68, 69, 213, 206, 207]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 311, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 312, 209, 313, 314]), (9, [271, 271, 269, 0, 0, 202, 271, 271, 271, 0, 269, 269, 209, 313, 314]), (2, [328, 329, 0, 0, 293, 330, 328, 328, 331, 296, 0, 332, 333, 334, 335]), (10, [336, 336, 336, 0, 301, 337, 336, 336, 338, 304, 0, 0, 339, 340, 341]), (5, [0, 174, 175, 176, 176, 0, 216, 217, 179, 180, 175, 175, 0, 218, 219]), (6, [183, 184, 185, 186, 185, 185, 0, 0, 187, 188, 185, 185, 185, 0, 342]), (13, [190, 191, 192, 193, 192, 192, 190, 0, 194, 195, 192, 192, 192, 0, 0]), (12, [0, 343, 164, 76, 164, 164, 0, 197, 344, 81, 164, 164, 0, 97, 98]), (11, [168, 168, 168, 0, 169, 0, 168, 168, 170, 77, 168, 0, 80, 172, 173]), (9, [198, 198, 198, 0, 0, 78, 198, 198, 199, 0, 198, 198, 79, 200, 201]), (3, [0, 153, 202, 0, 155, 0, 345, 204, 158, 159, 202, 202, 205, 346, 347]), (3, [0, 208, 209, 0, 155, 0, 348, 211, 212, 213, 209, 209, 205, 349, 350]), (5, [0, 174, 175, 176, 176, 0, 351, 217, 179, 180, 175, 175, 0, 352, 353]), (11, [319, 319, 319, 0, 169, 0, 319, 319, 320, 82, 319, 0, 96, 321, 322]), (7, [354, 0, 0, 355, 83, 356, 357, 0, 358, 359, 94, 95, 360, 361, 362]), (3, [0, 153, 84, 0, 155, 0, 345, 363, 158, 159, 86, 89, 213, 346, 347]), (8, [364, 364, 0, 365, 85, 366, 364, 364, 0, 0, 367, 368, 369, 370, 371]), (9, [271, 271, 372, 0, 0, 202, 271, 271, 271, 0, 311, 312, 209, 313, 314]), (2, [373, 374, 0, 0, 293, 375, 373, 373, 376, 87, 0, 377, 378, 379, 380]), (8, [364, 364, 0, 365, 88, 366, 364, 364, 0, 0, 381, 382, 369, 370, 371]), (9, [383, 383, 383, 0, 0, 384, 383, 383, 385, 0, 372, 386, 387, 388, 389]), (10, [390, 390, 390, 0, 301, 391, 390, 390, 392, 90, 0, 0, 393, 394, 395]), (9, [396, 396, 396, 0, 0, 397, 396, 396, 398, 0, 396, 91, 399, 400, 401]), (0, [0, 402, 403, 404, 92, 405, 0, 0, 406, 407, 408, 409, 410, 411, 412]), (8, [364, 364, 0, 365, 372, 366, 364, 364, 0, 0, 93, 413, 369, 370, 371]), (2, [414, 415, 0, 0, 293, 416, 414, 414, 417, 418, 0, 418, 419, 420, 421]), (2, [328, 329, 0, 0, 293, 422, 328, 328, 331, 423, 0, 424, 425, 334, 335]), (10, [336, 336, 336, 0, 301, 426, 336, 336, 338, 427, 0, 0, 428, 340, 341])]
private def br_3 : List (Nat × List Nat) := [(5, [0, 174, 175, 176, 176, 0, 351, 217, 179, 180, 175, 175, 0, 352, 353]), (6, [183, 184, 185, 186, 185, 185, 0, 0, 187, 188, 185, 185, 185, 0, 342]), (13, [190, 191, 192, 193, 192, 192, 190, 0, 194, 195, 192, 192, 192, 0, 0]), (0, [0, 429, 430, 404, 100, 431, 0, 0, 432, 407, 433, 434, 435, 436, 437]), (13, [438, 101, 439, 440, 192, 441, 438, 0, 115, 129, 442, 443, 444, 0, 0]), (14, [445, 0, 446, 447, 152, 448, 445, 0, 102, 109, 449, 450, 451, 445, 0]), (3, [0, 153, 103, 0, 155, 0, 203, 104, 158, 159, 105, 107, 210, 206, 207]), (1, [452, 0, 0, 453, 454, 455, 452, 452, 0, 456, 457, 458, 459, 460, 461]), (1, [462, 0, 0, 262, 454, 463, 462, 454, 0, 456, 464, 465, 466, 462, 467]), (1, [452, 0, 0, 453, 454, 455, 452, 452, 0, 456, 106, 458, 459, 460, 461]), (2, [468, 469, 0, 0, 293, 470, 468, 468, 471, 296, 0, 377, 472, 473, 474]), (10, [475, 475, 475, 0, 301, 476, 475, 475, 477, 108, 0, 0, 478, 479, 480]), (1, [481, 0, 0, 482, 454, 483, 481, 481, 0, 456, 484, 304, 485, 486, 487]), (12, [0, 488, 164, 110, 164, 164, 0, 489, 488, 113, 164, 164, 0, 114, 191]), (11, [168, 168, 168, 0, 169, 0, 168, 168, 170, 111, 168, 0, 112, 172, 173]), (7, [354, 0, 0, 490, 491, 356, 357, 0, 492, 493, 494, 495, 360, 361, 362]), (5, [0, 174, 175, 176, 176, 0, 351, 316, 179, 180, 175, 175, 0, 352, 353]), (7, [354, 0, 0, 355, 491, 496, 357, 0, 492, 493, 497, 498, 499, 361, 362]), (6, [183, 184, 500, 186, 185, 501, 0, 0, 187, 188, 502, 503, 504, 0, 342]), (14, [445, 0, 446, 447, 152, 448, 445, 0, 116, 123, 449, 450, 451, 445, 0]), (3, [0, 153, 117, 0, 155, 0, 203, 118, 158, 159, 119, 121, 210, 206, 207]), (1, [452, 0, 0, 453, 505, 455, 452, 452, 0, 506, 457, 458, 459, 460, 461]), (1, [467, 0, 0, 317, 505, 507, 467, 505, 0, 506, 508, 509, 510, 467, 511]), (1, [452, 0, 0, 453, 505, 455, 452, 452, 0, 506, 120, 458, 459, 460, 461]), (2, [468, 469, 0, 0, 293, 470, 468, 468, 471, 296, 0, 377, 472, 473, 474]), (10, [475, 475, 475, 0, 301, 476, 475, 475, 477, 122, 0, 0, 478, 479, 480]), (1, [481, 0, 0, 482, 505, 483, 481, 481, 0, 506, 512, 304, 485, 486, 487]), (12, [0, 513, 164, 124, 164, 164, 0, 513, 488, 127, 164, 164, 0, 128, 194]), (11, [168, 168, 168, 0, 169, 0, 168, 168, 170, 125, 168, 0, 126, 172, 173]), (1, [323, 0, 0, 514, 505, 308, 323, 323, 0, 506, 515, 516, 309, 326, 327]), (5, [0, 174, 175, 176, 176, 0, 216, 318, 179, 180, 175, 175, 0, 218, 353]), (1, [323, 0, 0, 324, 505, 517, 323, 323, 0, 506, 518, 519, 520, 326, 327])]
private def br_4 : List (Nat × List Nat) := [(6, [183, 184, 500, 186, 185, 501, 0, 0, 187, 188, 502, 503, 504, 0, 342]), (14, [445, 0, 446, 447, 152, 448, 445, 0, 130, 136, 449, 450, 451, 445, 0]), (12, [0, 521, 164, 131, 164, 164, 0, 521, 521, 134, 164, 164, 0, 135, 195]), (11, [168, 168, 168, 0, 169, 0, 168, 168, 170, 132, 168, 0, 133, 172, 173]), (1, [323, 0, 0, 514, 522, 308, 323, 323, 0, 456, 523, 524, 309, 326, 327]), (5, [0, 174, 175, 176, 176, 0, 216, 525, 179, 180, 175, 175, 0, 218, 219]), (1, [323, 0, 0, 324, 522, 526, 323, 323, 0, 456, 527, 528, 529, 326, 327]), (6, [183, 184, 500, 186, 185, 501, 0, 0, 187, 188, 502, 503, 504, 0, 342]), (12, [0, 521, 164, 137, 164, 164, 0, 521, 521, 140, 164, 164, 0, 141, 195]), (11, [168, 168, 168, 0, 169, 0, 168, 168, 170, 138, 168, 0, 139, 172, 173]), (7, [354, 0, 0, 490, 530, 356, 357, 0, 531, 532, 533, 534, 360, 361, 362]), (5, [0, 174, 175, 176, 176, 0, 351, 525, 179, 180, 175, 175, 0, 352, 353]), (7, [354, 0, 0, 355, 530, 535, 357, 0, 531, 532, 536, 537, 538, 361, 362]), (6, [183, 184, 500, 186, 185, 501, 0, 0, 187, 188, 502, 503, 504, 0, 342])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(205, 786), (141, 29554), (141, 25426), (207, 784), (207, 528), (141, 32626), (141, 31602), (141, 29522), (205, 25362), (205, 17170), (907, 31860), (3301, 794), (24641, 3100), (3303, 24), (3237, 25434), (24641, 3998), (3303, 792), (3303, 536), (3237, 29530), (3301, 25370), (3301, 17178), (24649, 7990), (971, 7220), (24649, 8118), (24649, 7988), (24649, 7732), (3271, 4152), (971, 3092), (3527, 4152), (24649, 3604), (11463, 4152), (19655, 4152)]
private def lf_1 : List (Nat × Nat) := [(7365, 826), (971, 3124), (7367, 56), (7303, 24696), (24649, 4022), (7367, 824), (7367, 568), (7367, 24632), (7367, 16440), (65, 32702), (843, 31924), (907, 7284), (73, 32694), (841, 31926), (585, 32182), (16457, 16310), (8257, 24510), (9035, 23732), (907, 15476), (8265, 24502), (9033, 23734), (8777, 23990), (25417, 7222), (25419, 7348), (3783, 4152), (4039, 4152), (11975, 4152), (20167, 4152), (995, 3100), (3239, 25432), (25443, 3228), (3303, 4120)]
private def lf_2 : List (Nat × Nat) := [(3303, 25368), (3303, 17176), (3301, 4890), (5059, 3100), (3239, 29528), (29507, 3228), (3303, 4888), (3303, 4632), (3303, 29464), (3303, 21272), (7303, 25464), (25419, 3252), (7367, 25400), (7367, 17208), (8257, 7996), (8265, 7988), (8777, 7476), (65, 7996), (73, 7988), (585, 7476), (3143, 4920), (843, 3092), (3271, 4920), (11335, 4920), (19527, 4920), (67, 7996), (75, 7988), (3461, 28794), (99, 3860), (195, 7996), (587, 7476), (4163, 3860)]
private def lf_3 : List (Nat × Nat) := [(8259, 7996), (16451, 7996), (71, 4920), (843, 20), (1099, 4916), (199, 4920), (1099, 788), (1099, 532), (1099, 6964), (1099, 4884), (8263, 4920), (16455, 4920), (1095, 4920), (843, 1044), (2123, 5940), (1223, 4920), (2123, 1812), (2123, 1556), (2123, 5908), (9287, 4920), (17479, 4920), (99, 3604), (4163, 3604), (3175, 24), (28005, 154), (3175, 792), (3175, 536), (3175, 4888), (3175, 25368), (3175, 17176), (835, 3100), (3717, 28794)]
private def lf_4 : List (Nat × Nat) := [(867, 3100), (963, 3100), (3907, 28), (2883, 1052), (4931, 3100), (9027, 3100), (17219, 3100), (843, 3124), (7239, 56), (843, 3252), (7239, 824), (7239, 568), (7239, 25400), (7239, 17208), (11463, 4920), (19655, 4920), (203, 7988), (227, 3860), (715, 7476), (4291, 3860), (8387, 7996), (16579, 7996), (197, 4920), (971, 20), (1227, 4916), (1227, 788), (1227, 532), (1227, 6964), (1227, 4884), (8391, 4920), (16583, 4920), (971, 1044)]
private def lf_5 : List (Nat × Nat) := [(2251, 5940), (2251, 1812), (2251, 1556), (2251, 5908), (9415, 4920), (17607, 4920), (227, 3604), (4291, 3604), (3429, 154), (4035, 28), (3011, 1052), (9155, 3100), (17347, 3100), (841, 3254), (9035, 3252), (11621, 154), (9033, 3254), (3271, 4664), (3527, 4664), (11463, 4664), (19655, 4664), (195, 7740), (203, 7732), (651, 32116), (8387, 7740), (16579, 7740), (197, 4664), (199, 4664), (1227, 4660), (455, 4664), (1227, 6708), (1227, 4628)]
private def lf_6 : List (Nat × Nat) := [(8391, 4664), (16583, 4664), (1223, 4664), (2251, 5684), (1479, 4664), (2251, 5652), (9415, 4664), (17607, 4664), (17227, 15540), (25161, 7478), (25161, 7476), (3239, 25176), (3303, 25112), (3303, 16920), (3239, 29272), (3303, 29208), (3303, 21016), (7303, 25208), (7367, 25144), (7367, 16952), (129, 32638), (201, 7732), (225, 3604), (193, 7740), (905, 31862), (649, 32118), (4289, 3604), (8385, 7740), (16577, 7740), (27751, 152), (451, 7740), (459, 7732)]
private def lf_7 : List (Nat × Nat) := [(483, 3612), (3555, 28), (2531, 1052), (4547, 3612), (8643, 7740), (16835, 7740), (3717, 29050), (197, 7736), (199, 7736), (231, 3608), (455, 7736), (2279, 1048), (4295, 3608), (8391, 7736), (16583, 7736), (1483, 532), (2507, 532), (711, 3096), (743, 3096), (967, 3096), (2759, 1048), (4807, 3096), (8903, 3096), (17095, 3096), (1223, 6712), (1255, 2584), (1479, 6712), (5319, 2584), (9415, 6712), (17607, 6712), (1735, 2072), (1767, 2072)]
private def lf_8 : List (Nat × Nat) := [(1991, 2072), (5831, 2072), (9927, 2072), (18119, 2072), (3591, 28920), (3589, 28920), (9, 32758), (33, 3612), (3845, 28920), (521, 32246), (3585, 29182), (2057, 1556), (4097, 3612), (28167, 4344), (19975, 12536), (2507, 1556), (197, 6712), (199, 6712), (231, 2584), (455, 6712), (1483, 6708), (4295, 2584), (8391, 6712), (16583, 6712), (1225, 4660), (1225, 532), (1225, 6708), (1225, 4628), (2249, 5684), (2249, 1556), (2249, 5652), (779, 31988)]
private def lf_9 : List (Nat × Nat) := [(13, 914), (33, 914), (777, 31990), (1033, 914), (2057, 914), (4097, 914), (25355, 7412), (17163, 15604), (8257, 914), (8269, 914), (8265, 914), (8289, 914), (9289, 914), (10313, 914), (12353, 914), (24641, 914), (24653, 914), (24649, 914), (24673, 914), (25673, 914), (26697, 914), (28737, 914), (195, 3100), (139, 32628), (24909, 146), (227, 3100), (24909, 658), (3299, 28), (2275, 1052), (4291, 3100), (8387, 3100), (16579, 3100)]
private def lf_10 : List (Nat × Nat) := [(8259, 3228), (8291, 3228), (11363, 156), (10339, 1180), (12355, 3228), (24643, 3228), (197, 3096), (199, 3096), (231, 3096), (455, 3096), (4295, 3096), (8391, 3096), (16583, 3096), (1223, 2072), (1255, 2072), (1479, 2072), (5319, 2072), (9415, 2072), (17607, 2072), (195, 3612), (203, 1556), (227, 3612), (24909, 1682), (4291, 3612), (8387, 3612), (16579, 3612), (25161, 7606), (9035, 7348), (201, 3604), (8271, 144), (8271, 912), (8271, 656)]
private def lf_11 : List (Nat × Nat) := [(8271, 3728), (8271, 2704), (8271, 4784), (8271, 7856), (8271, 6832), (8271, 4752), (77, 914), (97, 914), (1097, 914), (2121, 914), (4161, 914), (8525, 146), (8525, 658), (24675, 3228), (27747, 156), (26723, 1180), (28739, 3228), (8525, 16530), (8525, 1682), (9033, 7350), (203, 3604), (8525, 3730), (8525, 2706), (8525, 4786), (8525, 7858), (8525, 6834), (8525, 4754), (8777, 7606), (8777, 146), (24909, 3730), (24909, 2706), (8777, 3510)]
private def lf_12 : List (Nat × Nat) := [(24909, 4786), (24909, 7858), (24909, 6834), (24909, 4754), (8777, 144), (24655, 912), (24655, 656), (24655, 3728), (24655, 2704), (24655, 4784), (24655, 7856), (24655, 6832), (24655, 4752)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 142 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 142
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

private def g_s1 : Graph := extend g_0 4 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 3 (extend g_s1 14 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 14 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 9 (extend g_s2 12 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 12 8

private def g_s4 : Graph := extend g_s3 13 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 16 (extend g_s4 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 28 (extend g_s4 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 40 (extend g_s4 6 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 65) (b := 7996) sub' (by decide)
  · exact sound deg 5 16 _ sub' cert_3
  · exact good_sound (a := 907) (b := 7284) sub' (by decide)
  · exact good_sound (a := 73) (b := 7988) sub' (by decide)
  · exact good_sound (a := 907) (b := 7284) sub' (by decide)
  · exact good_sound (a := 907) (b := 7284) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 28 _ sub' cert_4
  · exact good_sound (a := 585) (b := 7476) sub' (by decide)
  · exact good_sound (a := 907) (b := 7284) sub' (by decide)
  · exact good_sound (a := 907) (b := 7284) sub' (by decide)
  · exact good_sound (a := 907) (b := 7284) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 40 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 52 (extend g_s3 13 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8257) (b := 7996) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 907) (b := 15476) sub' (by decide)
  · exact good_sound (a := 8265) (b := 7988) sub' (by decide)
  · exact good_sound (a := 907) (b := 15476) sub' (by decide)
  · exact good_sound (a := 907) (b := 15476) sub' (by decide)
  · exact good_sound (a := 8257) (b := 7996) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 52 _ sub' cert_6
  · exact good_sound (a := 8777) (b := 7476) sub' (by decide)
  · exact good_sound (a := 907) (b := 15476) sub' (by decide)
  · exact good_sound (a := 907) (b := 15476) sub' (by decide)
  · exact good_sound (a := 907) (b := 15476) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 64 (extend g_s2 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 73 (extend g_s2 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 74 (extend g_s2 12 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 25417) (b := 7222) sub' (by decide)
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact sound deg 4 9 _ sub' cert_2
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 25419) (b := 7348) sub' (by decide)
  · exact node_3 deg sub'
  · exact sound deg 5 64 _ sub' cert_7
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 73 _ sub' cert_8
  · exact sound deg 2 74 _ sub' cert_9

private def g_s5 : Graph := extend g_s1 14 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 76 (extend g_s5 12 3) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 12 9

private def g_s7 : Graph := extend g_s6 11 9

private def g_s8 : Graph := extend g_s7 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 84 (extend g_s8 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 86 (extend g_s8 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 89 (extend g_s8 3 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3301) (b := 794) sub' (by decide)
  · exact sound deg 3 84 _ sub' cert_11
  · exact absurd rfl hne
  · exact good_sound (a := 3303) (b := 24) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3239) (b := 25176) sub' (by decide)
  · exact good_sound (a := 27751) (b := 152) sub' (by decide)
  · exact good_sound (a := 3303) (b := 792) sub' (by decide)
  · exact good_sound (a := 3303) (b := 536) sub' (by decide)
  · exact sound deg 4 86 _ sub' cert_12
  · exact sound deg 6 89 _ sub' cert_13
  · exact good_sound (a := 3303) (b := 4632) sub' (by decide)
  · exact good_sound (a := 3303) (b := 25112) sub' (by decide)
  · exact good_sound (a := 3303) (b := 16920) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 94 (extend g_s7 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 95 (extend g_s7 7 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 32638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 201) (b := 7732) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 225) (b := 3604) sub' (by decide)
  · exact good_sound (a := 193) (b := 7740) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 905) (b := 31862) sub' (by decide)
  · exact good_sound (a := 649) (b := 32118) sub' (by decide)
  · exact sound deg 2 94 _ sub' cert_14
  · exact sound deg 2 95 _ sub' cert_15
  · exact good_sound (a := 4289) (b := 3604) sub' (by decide)
  · exact good_sound (a := 8385) (b := 7740) sub' (by decide)
  · exact good_sound (a := 16577) (b := 7740) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 96 (extend g_s6 11 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3271) (b := 4664) sub' (by decide)
  · exact good_sound (a := 3271) (b := 4664) sub' (by decide)
  · exact good_sound (a := 3271) (b := 4664) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 971) (b := 3092) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3271) (b := 4664) sub' (by decide)
  · exact good_sound (a := 3271) (b := 4664) sub' (by decide)
  · exact good_sound (a := 3527) (b := 4664) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 3271) (b := 4664) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 96 _ sub' cert_16
  · exact good_sound (a := 11463) (b := 4664) sub' (by decide)
  · exact good_sound (a := 19655) (b := 4664) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 97 (extend g_s5 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 98 (extend g_s5 12 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 25161) (b := 7478) sub' (by decide)
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact sound deg 4 76 _ sub' cert_10
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 25419) (b := 7348) sub' (by decide)
  · exact good_sound (a := 25161) (b := 7476) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact good_sound (a := 971) (b := 7220) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 97 _ sub' cert_17
  · exact sound deg 2 98 _ sub' cert_18

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact sound deg 4 3 _ sub' cert_1
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact node_5 deg sub'
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact good_sound (a := 907) (b := 31860) sub' (by decide)
  · exact absurd rfl hne

private def g_s9 : Graph := extend g_0 4 7

private def g_s10 : Graph := extend g_s9 0 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 5 101 (extend g_s10 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 5 115 (extend g_s10 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 5 129 (extend g_s10 13 9) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8257) (b := 914) sub' (by decide)
  · exact sound deg 5 101 _ sub' cert_19
  · exact good_sound (a := 8269) (b := 914) sub' (by decide)
  · exact good_sound (a := 8265) (b := 914) sub' (by decide)
  · exact good_sound (a := 907) (b := 15476) sub' (by decide)
  · exact good_sound (a := 8289) (b := 914) sub' (by decide)
  · exact good_sound (a := 8257) (b := 914) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 115 _ sub' cert_20
  · exact sound deg 5 129 _ sub' cert_21
  · exact good_sound (a := 9289) (b := 914) sub' (by decide)
  · exact good_sound (a := 10313) (b := 914) sub' (by decide)
  · exact good_sound (a := 12353) (b := 914) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 779) (b := 31988) sub' (by decide)
  · exact good_sound (a := 13) (b := 914) sub' (by decide)
  · exact good_sound (a := 9) (b := 32758) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 33) (b := 914) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 777) (b := 31990) sub' (by decide)
  · exact good_sound (a := 521) (b := 32246) sub' (by decide)
  · exact good_sound (a := 1033) (b := 914) sub' (by decide)
  · exact good_sound (a := 2057) (b := 914) sub' (by decide)
  · exact good_sound (a := 4097) (b := 914) sub' (by decide)
  · exact good_sound (a := 25355) (b := 7412) sub' (by decide)
  · exact good_sound (a := 17163) (b := 15604) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 205) (b := 786) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 141) (b := 29554) sub' (by decide)
  · exact good_sound (a := 141) (b := 25426) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 207) (b := 784) sub' (by decide)
  · exact good_sound (a := 207) (b := 528) sub' (by decide)
  · exact good_sound (a := 141) (b := 32626) sub' (by decide)
  · exact good_sound (a := 141) (b := 31602) sub' (by decide)
  · exact good_sound (a := 141) (b := 29522) sub' (by decide)
  · exact good_sound (a := 205) (b := 25362) sub' (by decide)
  · exact good_sound (a := 205) (b := 17170) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29787

theorem PEqualNP.Outside.L_lib_29787 : let N : List (List ℕ) := [[6, 7], [2, 8], [3, 10], [0, 5], [2, 3], [0, 12], [7, 13], [1, 2], [2, 9], [3, 4], [3, 11], [3, 5], [0, 6], [7, 14], [1, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29787.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
