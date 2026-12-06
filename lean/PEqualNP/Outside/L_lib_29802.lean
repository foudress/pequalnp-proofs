import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29802

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [6, 13], [0, 6]]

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

private def br_0 : List (Nat × List Nat) := [(11, [161, 1, 162, 0, 0, 163, 43, 162, 162, 97, 104, 0, 164, 165]), (6, [0, 0, 166, 167, 168, 169, 0, 2, 170, 171, 172, 173, 174, 175]), (0, [0, 0, 3, 176, 177, 177, 177, 0, 20, 178, 179, 22, 180, 181]), (4, [182, 4, 183, 184, 0, 0, 0, 6, 185, 186, 187, 188, 189, 190]), (10, [191, 192, 0, 0, 192, 5, 193, 194, 194, 192, 0, 195, 196, 197]), (3, [198, 199, 200, 0, 0, 0, 201, 200, 200, 199, 199, 200, 202, 203]), (8, [204, 0, 0, 205, 7, 206, 207, 208, 0, 209, 210, 19, 211, 212]), (13, [0, 213, 8, 214, 215, 215, 0, 213, 216, 217, 218, 18, 215, 0]), (7, [219, 0, 9, 220, 13, 221, 222, 0, 0, 223, 224, 17, 225, 226]), (10, [227, 194, 0, 0, 228, 10, 229, 194, 194, 194, 0, 230, 11, 12]), (3, [198, 199, 231, 0, 0, 0, 201, 231, 231, 199, 199, 231, 232, 233]), (5, [234, 235, 236, 237, 238, 0, 0, 239, 240, 241, 242, 243, 0, 244]), (12, [245, 246, 247, 248, 249, 249, 0, 250, 251, 252, 253, 254, 0, 0]), (10, [227, 194, 0, 0, 228, 14, 229, 194, 194, 194, 0, 230, 15, 16]), (3, [198, 199, 231, 0, 0, 0, 201, 231, 231, 199, 199, 231, 232, 233]), (5, [234, 235, 236, 237, 238, 0, 0, 239, 240, 241, 242, 243, 0, 244]), (12, [245, 246, 247, 248, 249, 249, 0, 250, 251, 252, 253, 254, 0, 0]), (2, [255, 256, 0, 0, 256, 257, 258, 259, 259, 260, 261, 0, 262, 263]), (2, [255, 264, 0, 0, 265, 266, 267, 259, 259, 264, 264, 0, 268, 269]), (2, [255, 270, 0, 0, 270, 266, 258, 259, 259, 271, 272, 0, 268, 269]), (8, [273, 0, 0, 274, 273, 273, 273, 208, 0, 275, 276, 21, 277, 278]), (2, [255, 279, 0, 0, 270, 266, 258, 259, 259, 279, 279, 0, 268, 269]), (2, [255, 280, 0, 0, 23, 266, 281, 280, 280, 280, 280, 0, 268, 269]), (13, [0, 282, 282, 214, 215, 215, 0, 282, 282, 217, 218, 24, 215, 0]), (8, [283, 0, 0, 284, 25, 284, 285, 286, 0, 287, 288, 284, 289, 290]), (4, [291, 26, 292, 184, 0, 0, 0, 28, 293, 186, 187, 188, 294, 295]), (10, [191, 192, 0, 0, 192, 27, 193, 296, 296, 192, 0, 195, 196, 197]), (3, [198, 297, 200, 0, 0, 0, 201, 200, 200, 297, 297, 200, 202, 203]), (7, [298, 0, 29, 299, 36, 299, 300, 0, 0, 301, 302, 299, 303, 304]), (12, [30, 305, 305, 306, 307, 307, 0, 305, 308, 252, 253, 33, 0, 0]), (3, [309, 297, 297, 0, 0, 0, 310, 297, 297, 297, 297, 31, 32, 311]), (10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314])]
private def br_1 : List (Nat × List Nat) := [(5, [315, 316, 317, 318, 319, 0, 0, 316, 320, 241, 242, 321, 0, 322]), (3, [323, 297, 297, 0, 0, 0, 324, 297, 297, 297, 297, 34, 35, 325]), (10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314]), (5, [315, 316, 317, 318, 319, 0, 0, 316, 320, 241, 242, 321, 0, 322]), (12, [37, 305, 305, 306, 307, 307, 0, 305, 308, 252, 253, 40, 0, 0]), (3, [309, 297, 297, 0, 0, 0, 310, 297, 297, 297, 297, 38, 39, 311]), (10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314]), (5, [315, 316, 317, 318, 319, 0, 0, 316, 320, 241, 242, 321, 0, 322]), (3, [323, 297, 297, 0, 0, 0, 324, 297, 297, 297, 297, 41, 42, 325]), (10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314]), (5, [315, 316, 317, 318, 319, 0, 0, 316, 320, 241, 242, 321, 0, 322]), (8, [204, 0, 0, 205, 44, 206, 76, 208, 0, 209, 210, 96, 211, 212]), (0, [0, 0, 45, 326, 327, 327, 57, 0, 328, 329, 330, 58, 327, 327]), (4, [182, 331, 183, 332, 0, 0, 0, 46, 293, 333, 334, 188, 189, 190]), (13, [0, 335, 47, 336, 337, 337, 0, 213, 338, 339, 340, 56, 337, 0]), (7, [219, 0, 48, 220, 52, 221, 341, 0, 0, 223, 224, 342, 225, 226]), (10, [227, 194, 0, 0, 228, 49, 229, 194, 194, 194, 0, 343, 50, 51]), (3, [198, 199, 231, 0, 0, 0, 344, 231, 231, 199, 199, 231, 232, 233]), (5, [234, 345, 236, 237, 238, 0, 0, 239, 240, 346, 347, 243, 0, 244]), (12, [245, 348, 247, 248, 249, 249, 0, 250, 251, 349, 350, 254, 0, 0]), (10, [227, 194, 0, 0, 228, 53, 229, 194, 194, 194, 0, 343, 54, 55]), (3, [198, 199, 231, 0, 0, 0, 344, 231, 231, 199, 199, 231, 232, 233]), (5, [234, 345, 236, 237, 238, 0, 0, 239, 240, 346, 347, 243, 0, 244]), (12, [245, 348, 247, 248, 249, 249, 0, 250, 251, 349, 350, 254, 0, 0]), (2, [255, 264, 0, 0, 265, 266, 267, 259, 259, 264, 264, 0, 268, 269]), (13, [0, 335, 351, 336, 337, 337, 0, 351, 338, 339, 340, 351, 337, 0]), (2, [255, 280, 0, 0, 59, 266, 281, 280, 280, 280, 280, 0, 268, 269]), (4, [291, 331, 292, 332, 0, 0, 0, 60, 293, 333, 334, 188, 352, 353]), (13, [0, 335, 282, 336, 337, 337, 0, 282, 338, 339, 340, 61, 337, 0]), (7, [298, 0, 62, 299, 69, 299, 300, 0, 0, 301, 302, 299, 303, 304]), (12, [63, 348, 305, 354, 355, 355, 0, 305, 356, 349, 350, 66, 0, 0]), (3, [309, 297, 297, 0, 0, 0, 310, 297, 297, 297, 297, 64, 65, 311])]
private def br_2 : List (Nat × List Nat) := [(10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314]), (5, [315, 345, 317, 357, 319, 0, 0, 316, 320, 346, 347, 321, 0, 322]), (3, [323, 297, 297, 0, 0, 0, 324, 297, 297, 297, 297, 67, 68, 325]), (10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314]), (5, [315, 345, 317, 357, 319, 0, 0, 316, 320, 346, 347, 321, 0, 322]), (12, [70, 348, 305, 354, 355, 355, 0, 305, 356, 349, 350, 73, 0, 0]), (3, [309, 297, 297, 0, 0, 0, 310, 297, 297, 297, 297, 71, 72, 311]), (10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314]), (5, [315, 345, 317, 357, 319, 0, 0, 316, 320, 346, 347, 321, 0, 322]), (3, [323, 297, 297, 0, 0, 0, 324, 297, 297, 297, 297, 74, 75, 325]), (10, [231, 296, 0, 0, 231, 231, 231, 296, 296, 296, 0, 312, 313, 314]), (5, [315, 345, 317, 357, 319, 0, 0, 316, 320, 346, 347, 321, 0, 322]), (13, [0, 358, 359, 336, 337, 337, 0, 77, 78, 360, 340, 285, 337, 0]), (0, [0, 0, 213, 326, 327, 327, 351, 0, 361, 329, 330, 282, 327, 327]), (0, [0, 0, 213, 326, 327, 327, 351, 0, 79, 329, 330, 282, 327, 327]), (4, [362, 363, 364, 332, 0, 0, 0, 80, 185, 365, 334, 188, 366, 367]), (7, [219, 0, 368, 220, 81, 221, 369, 0, 0, 223, 224, 370, 225, 226]), (2, [255, 371, 0, 0, 82, 257, 89, 371, 259, 371, 371, 0, 262, 263]), (12, [83, 372, 373, 354, 355, 355, 0, 374, 86, 375, 376, 377, 0, 0]), (3, [378, 379, 379, 0, 0, 0, 380, 379, 84, 379, 379, 379, 85, 381]), (6, [0, 0, 382, 383, 168, 384, 0, 385, 385, 386, 387, 388, 389, 390]), (5, [391, 392, 393, 357, 319, 0, 0, 394, 395, 396, 397, 321, 0, 398]), (3, [399, 379, 379, 0, 0, 0, 400, 379, 87, 379, 379, 379, 88, 401]), (6, [0, 0, 382, 402, 168, 384, 0, 403, 403, 404, 405, 388, 389, 390]), (5, [391, 392, 393, 357, 319, 0, 0, 394, 395, 396, 397, 321, 0, 398]), (12, [90, 406, 407, 354, 355, 355, 0, 374, 93, 408, 350, 409, 0, 0]), (3, [410, 379, 379, 0, 0, 0, 411, 379, 91, 379, 379, 379, 92, 412]), (6, [0, 0, 382, 413, 168, 384, 0, 414, 414, 415, 416, 388, 389, 390]), (5, [417, 418, 419, 357, 319, 0, 0, 394, 420, 421, 347, 321, 0, 422]), (3, [423, 379, 379, 0, 0, 0, 424, 379, 94, 379, 379, 379, 95, 425]), (6, [0, 0, 382, 426, 168, 384, 0, 207, 207, 427, 428, 388, 389, 390]), (5, [417, 418, 419, 357, 319, 0, 0, 394, 420, 421, 347, 321, 0, 422])]
private def br_3 : List (Nat × List Nat) := [(2, [255, 270, 0, 0, 270, 266, 270, 259, 259, 271, 272, 0, 268, 269]), (1, [429, 0, 0, 430, 431, 431, 431, 98, 99, 0, 432, 433, 434, 435]), (0, [0, 0, 436, 176, 177, 177, 177, 0, 437, 438, 179, 439, 180, 181]), (0, [0, 0, 436, 176, 177, 177, 177, 0, 100, 438, 179, 439, 180, 181]), (6, [0, 0, 440, 167, 168, 169, 0, 101, 170, 441, 172, 442, 174, 175]), (7, [443, 0, 444, 445, 102, 446, 447, 0, 0, 444, 444, 444, 448, 449]), (8, [273, 0, 0, 274, 273, 273, 273, 208, 0, 209, 276, 103, 277, 278]), (2, [255, 279, 0, 0, 450, 266, 258, 259, 259, 279, 279, 0, 268, 269]), (1, [451, 0, 0, 452, 453, 453, 453, 105, 106, 0, 111, 433, 454, 455]), (0, [0, 0, 436, 176, 177, 177, 177, 0, 437, 438, 456, 439, 180, 181]), (0, [0, 0, 436, 176, 177, 177, 177, 0, 107, 438, 456, 439, 180, 181]), (6, [0, 0, 440, 167, 168, 169, 0, 108, 170, 441, 457, 442, 174, 175]), (7, [443, 0, 458, 445, 109, 446, 447, 0, 0, 444, 458, 458, 448, 449]), (8, [273, 0, 0, 274, 273, 273, 273, 208, 0, 209, 210, 110, 277, 278]), (2, [255, 279, 0, 0, 459, 266, 258, 259, 259, 279, 279, 0, 268, 269]), (9, [460, 460, 0, 461, 460, 460, 460, 112, 154, 0, 0, 462, 463, 464]), (0, [0, 0, 465, 176, 177, 177, 177, 0, 466, 113, 467, 468, 180, 181]), (13, [0, 469, 470, 214, 215, 215, 0, 469, 471, 114, 472, 473, 215, 0]), (6, [0, 0, 474, 167, 168, 169, 0, 115, 475, 476, 477, 478, 174, 175]), (2, [255, 479, 0, 0, 116, 480, 258, 259, 259, 481, 135, 0, 482, 483]), (8, [484, 0, 0, 485, 117, 485, 403, 486, 0, 487, 485, 287, 488, 489]), (4, [490, 118, 491, 184, 0, 0, 0, 120, 293, 492, 493, 188, 494, 495]), (10, [191, 496, 0, 0, 496, 119, 193, 497, 497, 192, 0, 195, 498, 499]), (3, [198, 500, 200, 0, 0, 0, 501, 200, 200, 502, 500, 200, 202, 203]), (7, [503, 0, 121, 504, 128, 504, 505, 0, 0, 506, 504, 301, 507, 508]), (12, [122, 509, 510, 306, 307, 307, 0, 509, 308, 125, 511, 512, 0, 0]), (10, [513, 497, 0, 0, 514, 123, 515, 497, 497, 193, 0, 516, 124, 517]), (3, [518, 500, 519, 0, 0, 0, 520, 519, 519, 521, 500, 519, 522, 523]), (5, [524, 525, 526, 237, 238, 0, 0, 239, 240, 527, 528, 243, 0, 529]), (10, [530, 497, 0, 0, 514, 126, 531, 497, 497, 193, 0, 516, 127, 532]), (3, [518, 500, 519, 0, 0, 0, 533, 519, 519, 521, 500, 519, 522, 523]), (5, [524, 525, 526, 237, 238, 0, 0, 239, 240, 527, 528, 243, 0, 529])]
private def br_4 : List (Nat × List Nat) := [(12, [129, 509, 510, 306, 307, 307, 0, 509, 308, 132, 511, 512, 0, 0]), (10, [513, 497, 0, 0, 514, 130, 515, 497, 497, 193, 0, 516, 131, 517]), (3, [518, 500, 519, 0, 0, 0, 520, 519, 519, 521, 500, 519, 522, 523]), (5, [524, 525, 526, 237, 238, 0, 0, 239, 240, 527, 528, 243, 0, 529]), (10, [530, 497, 0, 0, 514, 133, 531, 497, 497, 193, 0, 516, 134, 532]), (3, [518, 500, 519, 0, 0, 0, 533, 519, 519, 521, 500, 519, 522, 523]), (5, [524, 525, 526, 237, 238, 0, 0, 239, 240, 527, 528, 243, 0, 529]), (8, [534, 0, 0, 535, 136, 536, 207, 208, 0, 537, 538, 539, 540, 541]), (4, [542, 137, 543, 184, 0, 0, 0, 139, 293, 544, 493, 188, 545, 546]), (10, [191, 496, 0, 0, 496, 138, 193, 547, 547, 192, 0, 195, 498, 499]), (3, [198, 548, 200, 0, 0, 0, 501, 200, 200, 502, 549, 200, 202, 203]), (7, [550, 0, 140, 551, 147, 552, 222, 0, 0, 553, 554, 555, 556, 557]), (12, [141, 558, 559, 306, 307, 307, 0, 558, 308, 144, 511, 560, 0, 0]), (10, [561, 547, 0, 0, 514, 142, 562, 547, 547, 193, 0, 563, 143, 564]), (3, [518, 548, 519, 0, 0, 0, 520, 519, 519, 521, 549, 519, 522, 523]), (5, [565, 566, 236, 237, 238, 0, 0, 239, 240, 567, 528, 568, 0, 569]), (10, [570, 547, 0, 0, 514, 145, 571, 547, 547, 193, 0, 563, 146, 572]), (3, [518, 548, 519, 0, 0, 0, 573, 519, 519, 521, 549, 519, 522, 523]), (5, [565, 566, 236, 237, 238, 0, 0, 239, 240, 567, 528, 568, 0, 569]), (12, [148, 558, 559, 306, 307, 307, 0, 558, 308, 151, 511, 560, 0, 0]), (10, [561, 547, 0, 0, 514, 149, 562, 547, 547, 193, 0, 563, 150, 564]), (3, [518, 548, 519, 0, 0, 0, 520, 519, 519, 521, 549, 519, 522, 523]), (5, [565, 566, 236, 237, 238, 0, 0, 239, 240, 567, 528, 568, 0, 569]), (10, [570, 547, 0, 0, 514, 152, 571, 547, 547, 193, 0, 563, 153, 572]), (3, [518, 548, 519, 0, 0, 0, 573, 519, 519, 521, 549, 519, 522, 523]), (5, [565, 566, 236, 237, 238, 0, 0, 239, 240, 567, 528, 568, 0, 569]), (6, [0, 0, 474, 167, 168, 169, 0, 155, 170, 476, 477, 478, 174, 175]), (7, [219, 0, 574, 220, 156, 221, 222, 0, 0, 223, 574, 574, 225, 226]), (0, [0, 0, 465, 176, 177, 177, 177, 0, 157, 159, 467, 468, 180, 181]), (8, [273, 0, 0, 274, 273, 273, 273, 208, 0, 537, 210, 158, 277, 278]), (2, [255, 279, 0, 0, 459, 266, 258, 259, 259, 481, 279, 0, 268, 269]), (8, [575, 0, 0, 576, 575, 575, 575, 208, 0, 537, 209, 160, 577, 578])]
private def br_5 : List (Nat × List Nat) := [(2, [255, 579, 0, 0, 450, 266, 258, 259, 259, 481, 579, 0, 268, 269])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(1658, 2437), (1659, 2436), (1626, 14757), (1658, 14725), (1658, 10629), (2132, 14251), (120, 3974), (80, 16303), (112, 3974), (2388, 13995), (1656, 2438), (1144, 2950), (2128, 14255), (4208, 3974), (8304, 3974), (121, 3974), (113, 3974), (1657, 2438), (1145, 2950), (4209, 3974), (8305, 3974), (2069, 14314), (2068, 14315), (24, 3974), (2324, 14059), (1560, 2438), (1048, 2950), (2064, 14319), (14357, 2026), (10261, 6122), (1555, 14828), (1554, 14829)]
private def lf_1 : List (Nat × Nat) := [(1618, 14765), (125, 1922), (3602, 12781), (13843, 2540), (9747, 6636), (1650, 2445), (2165, 1930), (1650, 2444), (13875, 2508), (1650, 14733), (1650, 10637), (126, 385), (2134, 12713), (94, 12705), (12351, 448), (127, 384), (2134, 14249), (2134, 13737), (126, 12673), (126, 8577), (2133, 14250), (12344, 3974), (12336, 3974), (12592, 3718), (13880, 2438), (13368, 2950), (126, 129), (2134, 12457), (94, 12449), (12351, 192), (2134, 13993), (2134, 13481)]
private def lf_2 : List (Nat × Nat) := [(126, 12417), (126, 8321), (12348, 1923), (1619, 14764), (12349, 1986), (125, 3970), (1651, 2444), (1651, 14732), (1651, 10636), (61, 14274), (2133, 1962), (60, 14275), (56, 16327), (48, 16327), (5715, 2476), (304, 16071), (1592, 2438), (1080, 2950), (2096, 14275), (8253, 6082), (4157, 10178), (2133, 6058), (4156, 10179), (4152, 12231), (4144, 12231), (9811, 6572), (4400, 11975), (5688, 2438), (5176, 2950), (6192, 10179), (1658, 389), (86, 14505)]
private def lf_3 : List (Nat × Nat) := [(1627, 12708), (13883, 452), (1659, 388), (598, 14505), (1110, 14505), (1659, 12676), (1659, 8580), (14384, 1926), (85, 16298), (1626, 12709), (14384, 1991), (1658, 12677), (1658, 8581), (86, 14761), (598, 14761), (1110, 14761), (369, 3718), (377, 3718), (1913, 2182), (1401, 2694), (4465, 3718), (8561, 3718), (2417, 1670), (2161, 1926), (14385, 1990), (2129, 14254), (118, 385), (87, 14760), (14384, 449), (2161, 384), (87, 16296), (87, 15784)]
private def lf_4 : List (Nat × Nat) := [(118, 12673), (118, 8577), (2065, 14318), (20, 16363), (272, 16111), (14352, 2031), (10256, 6127), (2161, 1922), (2161, 1934), (118, 129), (87, 14504), (14384, 193), (87, 16040), (87, 15528), (118, 12417), (118, 8321), (2129, 6062), (4152, 3974), (4144, 3974), (4400, 3718), (14384, 1935), (6193, 1998), (6193, 10190), (3666, 12717), (5747, 2444), (9843, 2444), (2097, 14286), (2129, 1966), (52, 16331), (56, 3974), (48, 16335), (304, 16079)]
private def lf_5 : List (Nat × Nat) := [(2096, 14287), (10288, 6095), (6192, 1935), (6192, 1999), (6192, 10191), (12345, 4038), (12337, 4038), (12593, 3782), (13881, 2502), (13369, 3014), (1562, 2501), (24, 4039), (1560, 2503), (1048, 3015), (13882, 2501), (12344, 4039), (12336, 4039), (12592, 3783), (13880, 2503), (13368, 3015), (12348, 193), (12348, 2241), (12349, 4034), (14389, 1994), (1594, 2501), (1592, 2503), (1080, 3015), (5690, 2501), (5688, 2503), (5176, 3015), (81, 16302), (14353, 2030)]
private def lf_6 : List (Nat × Nat) := [(10257, 6126), (4152, 4039), (4144, 4039), (4400, 3783), (56, 4039), (12350, 449), (12348, 449), (12860, 449), (337, 16046), (2325, 14058), (30, 449), (28, 449), (540, 449), (14613, 1770), (10517, 5866), (14138, 2245), (12606, 193), (12606, 2241), (369, 1670), (4150, 449), (4148, 449), (337, 7854), (4660, 449), (5172, 449), (6192, 449), (12596, 1675), (369, 3726), (4405, 1738), (4405, 9930), (116, 1930), (4151, 456), (112, 3982)]
private def lf_7 : List (Nat × Nat) := [(4151, 448), (4151, 1992), (4151, 1480), (2160, 1934), (4208, 3982), (8304, 3982), (309, 14026), (54, 449), (52, 14283), (337, 3758), (308, 14027), (564, 449), (1076, 449), (8501, 5834), (4404, 1675), (4404, 1739), (4404, 9931), (12343, 456), (12343, 448), (12343, 1992), (12343, 1480), (4158, 449), (4156, 449), (4668, 449), (6192, 1991), (14644, 1675), (6453, 1738), (6453, 9930), (6199, 456), (4159, 448), (6199, 1992), (6199, 1480)]
private def lf_8 : List (Nat × Nat) := [(2357, 14026), (62, 449), (60, 449), (2356, 14027), (572, 449), (10549, 5834), (6452, 1675), (6452, 1739), (6452, 9931), (14391, 456), (14391, 1992), (14391, 1480), (115, 3972), (123, 3972), (114, 3972), (1147, 2948), (2130, 12717), (4211, 3972), (8307, 3972), (125, 386), (381, 130), (637, 386), (2161, 386), (124, 386), (636, 386), (2160, 386), (370, 129), (371, 3716), (338, 12457), (338, 12449), (12595, 192), (370, 12417)]
private def lf_9 : List (Nat × Nat) := [(370, 8321), (86, 16297), (115, 3460), (123, 3460), (114, 3460), (4211, 3460), (8307, 3460), (1145, 386), (1144, 386), (371, 3204), (86, 15785), (627, 3460), (635, 3460), (2642, 12717), (4723, 3460), (8819, 3460), (125, 898), (381, 642), (1145, 898), (2161, 898), (2645, 13738), (12348, 898), (12604, 642), (13368, 898), (14384, 898), (124, 898), (380, 642), (2644, 13739), (1144, 898), (2160, 898), (1657, 390), (1115, 13220)]
private def lf_10 : List (Nat × Nat) := [(1147, 900), (1147, 13188), (1147, 9092), (118, 897), (87, 14248), (119, 384), (119, 896), (119, 13184), (119, 9088), (533, 13802), (20, 14315), (532, 13803), (1044, 898), (12821, 1514), (8725, 5610), (1042, 15341), (629, 1410), (13842, 2541), (9746, 6637), (629, 1418), (13874, 2509), (1138, 2956), (118, 641), (87, 13992), (12343, 192), (119, 640), (119, 12928), (119, 8832), (597, 5546), (4148, 898), (5172, 898), (6192, 898)]
private def lf_11 : List (Nat × Nat) := [(12852, 1411), (1107, 15276), (4661, 1474), (629, 3458), (4661, 9666), (1138, 2957), (1139, 2444), (5171, 2508), (1139, 2956), (1139, 15244), (1139, 11148), (565, 13762), (597, 1450), (52, 14275), (564, 13763), (1076, 898), (8757, 5570), (4660, 1411), (4660, 1475), (4660, 9667), (4660, 1483), (126, 897), (1111, 13224), (95, 13216), (127, 896), (2135, 14248), (1111, 15272), (127, 13184), (127, 9088), (2581, 13802), (28, 898), (2580, 13803)]
private def lf_12 : List (Nat × Nat) := [(14869, 1514), (10773, 5610), (637, 1410), (1649, 2446), (2677, 1418), (126, 641), (1111, 12968), (95, 12960), (127, 640), (2135, 13992), (1111, 15016), (127, 12928), (127, 8832), (2645, 5546), (4156, 898), (6192, 1926), (12860, 1411), (4669, 1474), (637, 3458), (4669, 9666), (573, 13762), (2645, 1450), (572, 13763), (2096, 14279), (8765, 5570), (4668, 1411), (4668, 1475), (4668, 9667), (5680, 2511), (883, 3204), (881, 3206), (889, 3206)]
private def lf_13 : List (Nat × Nat) := [(4977, 3206), (9073, 3206), (2929, 1158)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 161 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 161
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

private def g_s1 : Graph := extend g_0 11 1

private def g_s2 : Graph := extend g_s1 6 7

private def g_s3 : Graph := extend g_s2 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 4 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s3 4 7) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2069) (b := 14314) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_0
  · exact good_sound (a := 2068) (b := 14315) sub' (by decide)
  · exact good_sound (a := 24) (b := 3974) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 2324) (b := 14059) sub' (by decide)
  · exact good_sound (a := 1560) (b := 2438) sub' (by decide)
  · exact good_sound (a := 1048) (b := 2950) sub' (by decide)
  · exact good_sound (a := 2064) (b := 14319) sub' (by decide)
  · exact good_sound (a := 14357) (b := 2026) sub' (by decide)
  · exact good_sound (a := 10261) (b := 6122) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 20 (extend g_s2 0 8) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s2 0 11

private def g_s5 : Graph := extend g_s4 2 4

private def g_s6 : Graph := extend g_s5 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 25 (extend g_s6 8 4) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 118) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 87) (b := 14760) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_3
  · exact good_sound (a := 87) (b := 14760) sub' (by decide)
  · exact good_sound (a := 14384) (b := 449) sub' (by decide)
  · exact good_sound (a := 2161) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 87) (b := 16296) sub' (by decide)
  · exact good_sound (a := 87) (b := 15784) sub' (by decide)
  · exact good_sound (a := 87) (b := 14760) sub' (by decide)
  · exact good_sound (a := 118) (b := 12673) sub' (by decide)
  · exact good_sound (a := 118) (b := 8577) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2129) (b := 14254) sub' (by decide)
  · exact good_sound (a := 2129) (b := 14254) sub' (by decide)
  · exact good_sound (a := 12344) (b := 3974) sub' (by decide)
  · exact good_sound (a := 12336) (b := 3974) sub' (by decide)
  · exact good_sound (a := 12336) (b := 3974) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2129) (b := 14254) sub' (by decide)
  · exact good_sound (a := 2129) (b := 14254) sub' (by decide)
  · exact good_sound (a := 13880) (b := 2438) sub' (by decide)
  · exact good_sound (a := 13368) (b := 2950) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 12336) (b := 3974) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1658) (b := 389) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 1626) (b := 12709) sub' (by decide)
  · exact good_sound (a := 14385) (b := 1990) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1658) (b := 12677) sub' (by decide)
  · exact good_sound (a := 1658) (b := 8581) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 121) (b := 3974) sub' (by decide)
  · exact good_sound (a := 113) (b := 3974) sub' (by decide)
  · exact good_sound (a := 113) (b := 3974) sub' (by decide)
  · exact good_sound (a := 113) (b := 3974) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 20 _ sub' cert_2
  · exact good_sound (a := 1657) (b := 2438) sub' (by decide)
  · exact good_sound (a := 1145) (b := 2950) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4209) (b := 3974) sub' (by decide)
  · exact good_sound (a := 8305) (b := 3974) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2132) (b := 14251) sub' (by decide)
  · exact good_sound (a := 120) (b := 3974) sub' (by decide)
  · exact good_sound (a := 80) (b := 16303) sub' (by decide)
  · exact good_sound (a := 112) (b := 3974) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 2388) (b := 13995) sub' (by decide)
  · exact good_sound (a := 1656) (b := 2438) sub' (by decide)
  · exact good_sound (a := 1144) (b := 2950) sub' (by decide)
  · exact good_sound (a := 2128) (b := 14255) sub' (by decide)
  · exact good_sound (a := 4208) (b := 3974) sub' (by decide)
  · exact good_sound (a := 8304) (b := 3974) sub' (by decide)

private def g_s7 : Graph := extend g_0 11 6

private def g_s8 : Graph := extend g_s7 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 45 (extend g_s8 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 57 (extend g_s8 0 6) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 0 11

private def g_s10 : Graph := extend g_s9 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 60 (extend g_s10 4 7) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2065) (b := 14318) sub' (by decide)
  · exact good_sound (a := 1562) (b := 2501) sub' (by decide)
  · exact good_sound (a := 20) (b := 16363) sub' (by decide)
  · exact good_sound (a := 24) (b := 4039) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 60 _ sub' cert_6
  · exact good_sound (a := 272) (b := 16111) sub' (by decide)
  · exact good_sound (a := 1560) (b := 2503) sub' (by decide)
  · exact good_sound (a := 1048) (b := 3015) sub' (by decide)
  · exact good_sound (a := 2064) (b := 14319) sub' (by decide)
  · exact good_sound (a := 14353) (b := 2030) sub' (by decide)
  · exact good_sound (a := 10257) (b := 6126) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1658) (b := 389) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 1626) (b := 12709) sub' (by decide)
  · exact good_sound (a := 14385) (b := 1990) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1926) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1658) (b := 12677) sub' (by decide)
  · exact good_sound (a := 1658) (b := 8581) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 45 _ sub' cert_4
  · exact good_sound (a := 12345) (b := 4038) sub' (by decide)
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact good_sound (a := 12593) (b := 3782) sub' (by decide)
  · exact good_sound (a := 13881) (b := 2502) sub' (by decide)
  · exact good_sound (a := 13369) (b := 3014) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)

private def g_s11 : Graph := extend g_s7 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 77 (extend g_s11 13 7) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 13 8

private def g_s13 : Graph := extend g_s12 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 80 (extend g_s13 4 7) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2325) (b := 14058) sub' (by decide)
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact good_sound (a := 28) (b := 449) sub' (by decide)
  · exact good_sound (a := 24) (b := 4039) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 80 _ sub' cert_8
  · exact good_sound (a := 2324) (b := 14059) sub' (by decide)
  · exact good_sound (a := 540) (b := 449) sub' (by decide)
  · exact good_sound (a := 1048) (b := 3015) sub' (by decide)
  · exact good_sound (a := 2064) (b := 14319) sub' (by decide)
  · exact good_sound (a := 14613) (b := 1770) sub' (by decide)
  · exact good_sound (a := 10517) (b := 5866) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2133) (b := 14250) sub' (by decide)
  · exact good_sound (a := 12345) (b := 4038) sub' (by decide)
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)
  · exact good_sound (a := 81) (b := 16302) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 13881) (b := 2502) sub' (by decide)
  · exact good_sound (a := 13369) (b := 3014) sub' (by decide)
  · exact good_sound (a := 2129) (b := 14254) sub' (by decide)
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)
  · exact good_sound (a := 12337) (b := 4038) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12344) (b := 4039) sub' (by decide)
  · exact good_sound (a := 12336) (b := 4039) sub' (by decide)
  · exact good_sound (a := 12336) (b := 4039) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 77 _ sub' cert_7
  · exact node_12 deg sub'
  · exact good_sound (a := 12860) (b := 449) sub' (by decide)
  · exact good_sound (a := 13368) (b := 3015) sub' (by decide)
  · exact good_sound (a := 14384) (b := 449) sub' (by decide)
  · exact good_sound (a := 12336) (b := 4039) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 96 (extend g_s7 8 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 12713) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 94) (b := 12705) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 127) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2134) (b := 14249) sub' (by decide)
  · exact good_sound (a := 2134) (b := 13737) sub' (by decide)
  · exact sound deg 2 96 _ sub' cert_9
  · exact good_sound (a := 126) (b := 12673) sub' (by decide)
  · exact good_sound (a := 126) (b := 8577) sub' (by decide)

private def g_s14 : Graph := extend g_0 11 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 98 (extend g_s14 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 99 (extend g_s14 1 8) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 115) (b := 3972) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 123) (b := 3972) sub' (by decide)
  · exact good_sound (a := 114) (b := 3972) sub' (by decide)
  · exact good_sound (a := 114) (b := 3972) sub' (by decide)
  · exact good_sound (a := 114) (b := 3972) sub' (by decide)
  · exact sound deg 2 98 _ sub' cert_10
  · exact sound deg 6 99 _ sub' cert_11
  · exact absurd (by decide) hn
  · exact good_sound (a := 1147) (b := 2948) sub' (by decide)
  · exact good_sound (a := 2130) (b := 12717) sub' (by decide)
  · exact good_sound (a := 4211) (b := 3972) sub' (by decide)
  · exact good_sound (a := 8307) (b := 3972) sub' (by decide)

private def g_s15 : Graph := extend g_0 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 105 (extend g_s15 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 106 (extend g_s15 1 8) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s15 1 10

private def g_s17 : Graph := extend g_s16 9 7

private def g_s18 : Graph := extend g_s17 0 9

private def g_s19 : Graph := extend g_s18 13 9

private def g_s20 : Graph := extend g_s19 6 7

private def g_s21 : Graph := extend g_s20 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 117 (extend g_s21 8 4) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 118) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 87) (b := 14248) sub' (by decide)
  · exact sound deg 6 117 _ sub' cert_14
  · exact good_sound (a := 87) (b := 14248) sub' (by decide)
  · exact good_sound (a := 12343) (b := 448) sub' (by decide)
  · exact good_sound (a := 119) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 119) (b := 896) sub' (by decide)
  · exact good_sound (a := 87) (b := 14248) sub' (by decide)
  · exact good_sound (a := 87) (b := 16296) sub' (by decide)
  · exact good_sound (a := 119) (b := 13184) sub' (by decide)
  · exact good_sound (a := 119) (b := 9088) sub' (by decide)

private def g_s22 : Graph := extend g_s20 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 136 (extend g_s22 8 4) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1111) (b := 13224) sub' (by decide)
  · exact sound deg 6 136 _ sub' cert_15
  · exact good_sound (a := 95) (b := 13216) sub' (by decide)
  · exact good_sound (a := 12351) (b := 448) sub' (by decide)
  · exact good_sound (a := 127) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 127) (b := 896) sub' (by decide)
  · exact good_sound (a := 2135) (b := 14248) sub' (by decide)
  · exact good_sound (a := 1111) (b := 15272) sub' (by decide)
  · exact good_sound (a := 127) (b := 13184) sub' (by decide)
  · exact good_sound (a := 127) (b := 9088) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1658) (b := 389) sub' (by decide)
  · exact good_sound (a := 1657) (b := 390) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_21 deg sub'
  · exact good_sound (a := 1115) (b := 13220) sub' (by decide)
  · exact good_sound (a := 13883) (b := 452) sub' (by decide)
  · exact good_sound (a := 1659) (b := 388) sub' (by decide)
  · exact good_sound (a := 1659) (b := 388) sub' (by decide)
  · exact good_sound (a := 1147) (b := 900) sub' (by decide)
  · exact node_22 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1147) (b := 13188) sub' (by decide)
  · exact good_sound (a := 1147) (b := 9092) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 124) (b := 898) sub' (by decide)
  · exact good_sound (a := 120) (b := 3974) sub' (by decide)
  · exact good_sound (a := 80) (b := 16303) sub' (by decide)
  · exact good_sound (a := 112) (b := 3974) sub' (by decide)
  · exact absurd rfl hne
  · exact node_20 deg sub'
  · exact good_sound (a := 380) (b := 642) sub' (by decide)
  · exact good_sound (a := 2644) (b := 13739) sub' (by decide)
  · exact good_sound (a := 1144) (b := 898) sub' (by decide)
  · exact good_sound (a := 2160) (b := 898) sub' (by decide)
  · exact good_sound (a := 4208) (b := 3974) sub' (by decide)
  · exact good_sound (a := 8304) (b := 3974) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2645) (b := 13738) sub' (by decide)
  · exact good_sound (a := 12348) (b := 898) sub' (by decide)
  · exact good_sound (a := 12344) (b := 3974) sub' (by decide)
  · exact good_sound (a := 12336) (b := 3974) sub' (by decide)
  · exact good_sound (a := 12336) (b := 3974) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2645) (b := 13738) sub' (by decide)
  · exact good_sound (a := 12604) (b := 642) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 13368) (b := 898) sub' (by decide)
  · exact good_sound (a := 14384) (b := 898) sub' (by decide)
  · exact good_sound (a := 12336) (b := 3974) sub' (by decide)
  · exact absurd rfl hne

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 125) (b := 898) sub' (by decide)
  · exact good_sound (a := 121) (b := 3974) sub' (by decide)
  · exact good_sound (a := 113) (b := 3974) sub' (by decide)
  · exact good_sound (a := 113) (b := 3974) sub' (by decide)
  · exact good_sound (a := 113) (b := 3974) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 381) (b := 642) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 1145) (b := 898) sub' (by decide)
  · exact good_sound (a := 2161) (b := 898) sub' (by decide)
  · exact good_sound (a := 4209) (b := 3974) sub' (by decide)
  · exact good_sound (a := 8305) (b := 3974) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 154 (extend g_s16 9 8) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 627) (b := 3460) sub' (by decide)
  · exact good_sound (a := 627) (b := 3460) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 635) (b := 3460) sub' (by decide)
  · exact good_sound (a := 627) (b := 3460) sub' (by decide)
  · exact good_sound (a := 627) (b := 3460) sub' (by decide)
  · exact good_sound (a := 627) (b := 3460) sub' (by decide)
  · exact node_17 deg sub'
  · exact sound deg 6 154 _ sub' cert_16
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2642) (b := 12717) sub' (by decide)
  · exact good_sound (a := 4723) (b := 3460) sub' (by decide)
  · exact good_sound (a := 8819) (b := 3460) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 115) (b := 3460) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 123) (b := 3460) sub' (by decide)
  · exact good_sound (a := 114) (b := 3460) sub' (by decide)
  · exact good_sound (a := 114) (b := 3460) sub' (by decide)
  · exact good_sound (a := 114) (b := 3460) sub' (by decide)
  · exact sound deg 2 105 _ sub' cert_12
  · exact sound deg 6 106 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 2130) (b := 12717) sub' (by decide)
  · exact good_sound (a := 4211) (b := 3460) sub' (by decide)
  · exact good_sound (a := 8307) (b := 3460) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1658) (b := 2437) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1659) (b := 2436) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1626) (b := 14757) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 1659) (b := 2436) sub' (by decide)
  · exact good_sound (a := 1659) (b := 2436) sub' (by decide)
  · exact node_14 deg sub'
  · exact node_15 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 1658) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1658) (b := 10629) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29802

theorem PEqualNP.Outside.L_lib_29802 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29802.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
