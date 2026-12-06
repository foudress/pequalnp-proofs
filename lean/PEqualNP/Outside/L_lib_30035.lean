import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30035

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [0, 15], [0, 5], [1, 9], [1, 2], [2, 8], [2, 3], [3, 4], [4, 13], [6, 14], [4, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 8 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 150, 2, 150, 0, 151, 0, 78, 150, 84, 150, 108, 150, 150, 0, 152]), (6, [0, 153, 154, 153, 154, 0, 0, 155, 154, 156, 153, 154, 153, 153, 153, 157]), (8, [158, 0, 0, 159, 160, 3, 161, 162, 0, 163, 164, 165, 166, 167, 168, 73]), (1, [169, 0, 0, 4, 170, 169, 171, 172, 173, 21, 0, 174, 71, 72, 175, 176]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 181, 5, 0, 182, 19, 20, 183, 184]), (15, [0, 0, 185, 186, 187, 188, 189, 190, 6, 191, 192, 193, 194, 195, 196, 0]), (5, [0, 7, 197, 198, 199, 0, 200, 201, 13, 202, 203, 204, 205, 206, 207, 0]), (7, [208, 0, 209, 210, 211, 208, 212, 0, 8, 0, 11, 213, 214, 215, 216, 217]), (11, [218, 9, 219, 0, 0, 10, 220, 221, 219, 222, 223, 0, 224, 225, 226, 227]), (9, [228, 228, 0, 229, 230, 228, 231, 232, 0, 0, 228, 233, 234, 235, 236, 237]), (4, [238, 239, 240, 239, 0, 0, 0, 241, 240, 242, 243, 240, 239, 239, 244, 245]), (11, [246, 247, 219, 0, 0, 12, 248, 249, 219, 222, 223, 0, 224, 225, 226, 227]), (4, [250, 239, 240, 239, 0, 0, 0, 251, 240, 242, 243, 240, 239, 239, 244, 245]), (7, [208, 0, 209, 210, 211, 208, 212, 0, 14, 0, 17, 213, 214, 215, 216, 217]), (11, [252, 15, 219, 0, 0, 16, 253, 221, 219, 222, 223, 0, 224, 225, 226, 227]), (9, [228, 228, 0, 229, 230, 228, 231, 232, 0, 0, 228, 233, 234, 235, 236, 237]), (4, [254, 239, 240, 239, 0, 0, 0, 241, 240, 242, 243, 240, 239, 239, 244, 245]), (11, [255, 247, 219, 0, 0, 18, 256, 249, 219, 222, 223, 0, 224, 225, 226, 227]), (4, [257, 239, 240, 239, 0, 0, 0, 251, 240, 242, 243, 240, 239, 239, 244, 245]), (3, [258, 259, 260, 0, 0, 261, 262, 263, 260, 264, 259, 260, 0, 265, 266, 267]), (12, [268, 269, 270, 270, 0, 271, 272, 273, 270, 274, 269, 270, 0, 0, 275, 276]), (15, [0, 0, 277, 278, 187, 188, 189, 190, 22, 191, 279, 193, 280, 281, 196, 0]), (0, [0, 0, 282, 283, 284, 285, 286, 0, 23, 47, 287, 288, 289, 290, 291, 292]), (7, [208, 0, 293, 294, 211, 208, 212, 0, 24, 0, 295, 213, 296, 297, 298, 217]), (5, [0, 25, 299, 300, 199, 0, 200, 201, 36, 202, 301, 204, 302, 303, 207, 0]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 181, 26, 0, 182, 34, 35, 304, 184]), (9, [305, 305, 0, 27, 306, 305, 307, 308, 0, 0, 228, 309, 29, 32, 310, 311]), (11, [312, 229, 313, 0, 0, 28, 314, 315, 313, 316, 317, 0, 318, 319, 320, 321]), (4, [322, 239, 323, 239, 0, 0, 0, 324, 323, 325, 326, 323, 239, 239, 327, 328]), (3, [329, 259, 330, 0, 0, 331, 332, 333, 330, 30, 334, 330, 0, 335, 336, 337]), (11, [338, 234, 339, 0, 0, 31, 340, 341, 339, 342, 343, 0, 344, 345, 346, 347]), (4, [348, 239, 349, 349, 0, 0, 0, 350, 349, 325, 351, 349, 239, 239, 352, 353])]
private def br_1 : List (Nat × List Nat) := [(4, [354, 355, 356, 356, 0, 0, 0, 357, 356, 325, 358, 356, 356, 33, 359, 360]), (11, [239, 235, 361, 0, 0, 239, 362, 363, 361, 364, 365, 0, 344, 366, 367, 368]), (3, [369, 259, 260, 0, 0, 370, 371, 263, 260, 264, 259, 260, 0, 265, 266, 372]), (12, [373, 269, 270, 270, 0, 374, 375, 273, 270, 274, 269, 270, 0, 0, 275, 376]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 181, 37, 0, 182, 45, 46, 183, 184]), (9, [305, 305, 0, 38, 306, 305, 307, 308, 0, 0, 228, 309, 40, 43, 377, 311]), (11, [378, 229, 313, 0, 0, 39, 379, 315, 313, 316, 317, 0, 318, 319, 320, 321]), (4, [380, 239, 323, 239, 0, 0, 0, 324, 323, 325, 326, 323, 239, 239, 327, 328]), (3, [381, 259, 330, 0, 0, 382, 383, 333, 330, 41, 334, 330, 0, 335, 336, 337]), (11, [384, 234, 339, 0, 0, 42, 385, 341, 339, 342, 343, 0, 344, 345, 346, 347]), (4, [386, 239, 349, 349, 0, 0, 0, 350, 349, 325, 351, 349, 239, 239, 352, 353]), (4, [387, 355, 356, 356, 0, 0, 0, 357, 356, 325, 358, 356, 356, 44, 359, 360]), (11, [239, 235, 361, 0, 0, 239, 362, 363, 361, 364, 365, 0, 344, 366, 367, 368]), (3, [258, 259, 260, 0, 0, 388, 262, 263, 260, 264, 259, 260, 0, 265, 266, 372]), (12, [268, 269, 270, 270, 0, 389, 272, 273, 270, 274, 269, 270, 0, 0, 275, 376]), (7, [208, 0, 293, 294, 211, 208, 212, 0, 48, 0, 295, 213, 296, 297, 298, 217]), (5, [0, 49, 299, 300, 199, 0, 200, 201, 60, 202, 301, 204, 302, 303, 207, 0]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 181, 50, 0, 182, 58, 59, 304, 184]), (9, [390, 305, 0, 51, 306, 390, 307, 308, 0, 0, 228, 309, 53, 56, 310, 311]), (11, [312, 229, 313, 0, 0, 52, 314, 315, 313, 316, 317, 0, 318, 319, 320, 321]), (4, [322, 239, 323, 239, 0, 0, 0, 324, 323, 325, 326, 323, 239, 239, 327, 328]), (3, [329, 259, 330, 0, 0, 331, 332, 333, 330, 54, 334, 330, 0, 335, 336, 337]), (11, [338, 234, 339, 0, 0, 55, 340, 341, 339, 342, 343, 0, 344, 345, 346, 347]), (4, [348, 239, 349, 349, 0, 0, 0, 350, 349, 325, 351, 349, 239, 239, 352, 353]), (4, [354, 355, 356, 356, 0, 0, 0, 357, 356, 325, 358, 356, 356, 57, 359, 360]), (11, [239, 235, 361, 0, 0, 239, 362, 363, 361, 364, 365, 0, 344, 366, 367, 368]), (3, [369, 259, 260, 0, 0, 370, 371, 263, 260, 264, 259, 260, 0, 265, 266, 372]), (12, [373, 269, 270, 270, 0, 374, 375, 273, 270, 274, 269, 270, 0, 0, 275, 376]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 181, 61, 0, 182, 69, 70, 183, 184]), (9, [390, 305, 0, 62, 306, 390, 307, 308, 0, 0, 228, 309, 64, 67, 377, 311]), (11, [378, 229, 313, 0, 0, 63, 379, 315, 313, 316, 317, 0, 318, 319, 320, 321]), (4, [380, 239, 323, 239, 0, 0, 0, 324, 323, 325, 326, 323, 239, 239, 327, 328])]
private def br_2 : List (Nat × List Nat) := [(3, [381, 259, 330, 0, 0, 382, 383, 333, 330, 65, 334, 330, 0, 335, 336, 337]), (11, [384, 234, 339, 0, 0, 66, 385, 341, 339, 342, 343, 0, 344, 345, 346, 347]), (4, [386, 239, 349, 349, 0, 0, 0, 350, 349, 325, 351, 349, 239, 239, 352, 353]), (4, [387, 355, 356, 356, 0, 0, 0, 357, 356, 325, 358, 356, 356, 68, 359, 360]), (11, [239, 235, 361, 0, 0, 239, 362, 363, 361, 364, 365, 0, 344, 366, 367, 368]), (3, [258, 259, 260, 0, 0, 388, 262, 263, 260, 264, 259, 260, 0, 265, 266, 372]), (12, [268, 269, 270, 270, 0, 389, 272, 273, 270, 274, 269, 270, 0, 0, 275, 376]), (3, [391, 259, 392, 0, 0, 388, 393, 394, 392, 395, 396, 392, 0, 397, 398, 267]), (12, [399, 269, 400, 400, 0, 389, 401, 402, 400, 403, 404, 400, 0, 0, 405, 276]), (5, [0, 406, 407, 408, 409, 0, 410, 411, 74, 412, 413, 414, 415, 416, 417, 0]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 418, 75, 0, 182, 76, 77, 183, 184]), (15, [0, 0, 185, 186, 187, 188, 189, 419, 420, 421, 422, 193, 194, 195, 196, 0]), (3, [258, 267, 260, 0, 0, 388, 262, 263, 260, 264, 267, 260, 0, 265, 266, 267]), (12, [268, 276, 270, 270, 0, 389, 272, 273, 270, 274, 276, 270, 0, 0, 275, 276]), (6, [0, 153, 423, 153, 423, 0, 0, 79, 423, 424, 153, 423, 153, 153, 153, 157]), (0, [0, 0, 425, 80, 426, 427, 428, 0, 429, 430, 81, 431, 82, 83, 432, 433]), (10, [434, 434, 0, 0, 435, 434, 436, 437, 438, 439, 0, 440, 441, 442, 443, 444]), (1, [445, 0, 0, 446, 447, 445, 448, 449, 173, 287, 0, 450, 451, 452, 453, 454]), (3, [455, 455, 456, 0, 0, 455, 457, 458, 259, 459, 455, 456, 0, 460, 461, 462]), (12, [463, 463, 464, 463, 0, 463, 465, 466, 269, 467, 463, 464, 0, 0, 468, 469]), (10, [470, 470, 0, 0, 471, 470, 472, 473, 181, 85, 0, 474, 106, 107, 183, 475]), (7, [208, 0, 209, 210, 211, 208, 212, 0, 86, 0, 105, 213, 214, 215, 216, 217]), (15, [0, 0, 185, 186, 187, 188, 189, 190, 87, 191, 104, 193, 194, 195, 196, 0]), (0, [0, 0, 476, 439, 284, 285, 286, 0, 88, 92, 103, 288, 477, 478, 479, 292]), (8, [158, 0, 0, 480, 481, 89, 161, 162, 0, 163, 482, 483, 484, 485, 486, 420]), (9, [90, 487, 0, 488, 489, 487, 91, 490, 0, 0, 487, 491, 488, 488, 488, 487]), (4, [492, 493, 494, 494, 0, 0, 0, 495, 494, 325, 493, 494, 494, 494, 494, 496]), (4, [492, 497, 498, 499, 0, 0, 0, 500, 498, 325, 497, 498, 499, 499, 501, 502]), (8, [158, 0, 0, 480, 481, 93, 161, 162, 0, 163, 482, 483, 484, 485, 486, 420]), (5, [0, 94, 197, 198, 199, 0, 200, 201, 98, 202, 102, 204, 205, 206, 207, 0]), (9, [95, 503, 0, 504, 505, 503, 96, 97, 0, 0, 503, 506, 504, 504, 504, 488]), (4, [507, 508, 508, 508, 0, 0, 0, 509, 508, 325, 508, 508, 508, 508, 508, 510])]
private def br_3 : List (Nat × List Nat) := [(4, [507, 497, 498, 499, 0, 0, 0, 500, 498, 325, 497, 498, 499, 499, 501, 502]), (4, [507, 493, 498, 511, 0, 0, 0, 500, 498, 500, 493, 498, 511, 511, 512, 502]), (9, [99, 487, 0, 488, 489, 487, 100, 101, 0, 0, 487, 491, 488, 488, 488, 487]), (4, [492, 508, 508, 508, 0, 0, 0, 509, 508, 325, 508, 508, 508, 508, 508, 510]), (4, [492, 497, 498, 499, 0, 0, 0, 500, 498, 325, 497, 498, 499, 499, 501, 502]), (4, [492, 493, 498, 511, 0, 0, 0, 500, 498, 500, 493, 498, 511, 511, 512, 502]), (1, [513, 0, 0, 203, 514, 513, 515, 516, 173, 301, 0, 517, 518, 519, 520, 521]), (1, [513, 0, 0, 522, 514, 513, 515, 516, 173, 287, 0, 517, 523, 524, 525, 521]), (1, [513, 0, 0, 192, 514, 513, 515, 516, 173, 279, 0, 517, 526, 527, 175, 521]), (1, [513, 0, 0, 528, 514, 513, 515, 516, 173, 295, 0, 517, 529, 530, 531, 521]), (3, [258, 259, 260, 0, 0, 388, 262, 263, 260, 264, 259, 260, 0, 532, 533, 267]), (12, [268, 269, 270, 270, 0, 389, 272, 273, 270, 274, 269, 270, 0, 0, 534, 276]), (2, [535, 109, 0, 0, 536, 535, 537, 538, 539, 540, 127, 0, 541, 542, 543, 544]), (9, [545, 110, 0, 546, 547, 545, 548, 545, 0, 0, 549, 550, 551, 552, 553, 554]), (15, [0, 0, 555, 556, 187, 188, 557, 190, 111, 191, 558, 193, 559, 560, 196, 0]), (8, [561, 0, 0, 562, 563, 112, 564, 565, 0, 566, 567, 562, 562, 562, 562, 568]), (5, [0, 113, 569, 570, 199, 0, 571, 201, 120, 202, 572, 204, 573, 574, 207, 0]), (7, [575, 0, 114, 576, 577, 575, 578, 0, 117, 0, 579, 580, 581, 582, 583, 584]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 585, 228, 0, 586, 115, 116, 304, 184]), (3, [369, 587, 260, 0, 0, 370, 371, 263, 260, 264, 587, 260, 0, 265, 266, 372]), (11, [588, 589, 590, 0, 0, 591, 592, 593, 590, 316, 589, 0, 344, 366, 594, 595]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 181, 228, 0, 586, 118, 119, 304, 184]), (3, [369, 259, 260, 0, 0, 370, 371, 263, 260, 264, 259, 260, 0, 265, 266, 372]), (11, [588, 596, 590, 0, 0, 591, 592, 593, 590, 316, 596, 0, 344, 366, 594, 595]), (7, [575, 0, 121, 576, 577, 575, 578, 0, 124, 0, 579, 580, 581, 582, 583, 584]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 585, 228, 0, 597, 122, 123, 183, 184]), (3, [258, 587, 260, 0, 0, 388, 262, 263, 260, 264, 587, 260, 0, 265, 266, 372]), (11, [598, 589, 590, 0, 0, 599, 600, 593, 590, 316, 589, 0, 344, 366, 594, 595]), (10, [177, 177, 0, 0, 178, 177, 179, 180, 181, 228, 0, 597, 125, 126, 183, 184]), (3, [258, 259, 260, 0, 0, 388, 262, 263, 260, 264, 259, 260, 0, 265, 266, 372]), (11, [598, 596, 590, 0, 0, 599, 600, 593, 590, 316, 596, 0, 344, 366, 594, 595]), (8, [601, 0, 0, 602, 603, 128, 604, 605, 0, 606, 164, 602, 602, 602, 602, 148])]
private def br_4 : List (Nat × List Nat) := [(9, [545, 129, 0, 546, 547, 545, 548, 545, 0, 0, 130, 550, 551, 552, 553, 554]), (1, [607, 0, 0, 608, 609, 607, 610, 611, 612, 613, 0, 614, 615, 616, 617, 618]), (1, [607, 0, 0, 608, 609, 607, 610, 611, 612, 131, 0, 614, 615, 616, 617, 618]), (7, [208, 0, 619, 620, 211, 208, 212, 0, 132, 0, 619, 621, 622, 623, 624, 217]), (15, [0, 0, 625, 626, 187, 188, 189, 190, 133, 191, 625, 193, 627, 628, 196, 0]), (0, [0, 0, 629, 630, 284, 285, 286, 0, 134, 141, 629, 631, 632, 633, 634, 292]), (5, [0, 135, 635, 636, 199, 0, 200, 201, 138, 202, 635, 204, 637, 638, 207, 0]), (10, [177, 177, 0, 0, 230, 177, 231, 232, 181, 228, 0, 506, 136, 137, 639, 237]), (3, [640, 259, 641, 0, 0, 642, 643, 644, 641, 264, 259, 641, 0, 645, 646, 647]), (11, [648, 596, 649, 0, 0, 650, 651, 652, 649, 316, 596, 0, 653, 654, 655, 656]), (10, [177, 177, 0, 0, 230, 177, 231, 232, 181, 228, 0, 491, 139, 140, 657, 237]), (3, [658, 259, 641, 0, 0, 659, 660, 644, 641, 264, 259, 641, 0, 645, 646, 647]), (11, [661, 596, 649, 0, 0, 662, 663, 652, 649, 316, 596, 0, 653, 654, 655, 656]), (5, [0, 142, 635, 636, 199, 0, 200, 201, 145, 202, 635, 204, 637, 638, 207, 0]), (10, [177, 177, 0, 0, 230, 177, 231, 232, 181, 228, 0, 506, 143, 144, 639, 237]), (3, [640, 259, 641, 0, 0, 642, 643, 644, 641, 264, 259, 641, 0, 645, 646, 647]), (11, [648, 596, 649, 0, 0, 650, 651, 652, 649, 316, 596, 0, 653, 654, 655, 656]), (10, [177, 177, 0, 0, 230, 177, 231, 232, 181, 228, 0, 491, 146, 147, 657, 237]), (3, [658, 259, 641, 0, 0, 659, 660, 644, 641, 264, 259, 641, 0, 645, 646, 647]), (11, [661, 596, 649, 0, 0, 662, 663, 652, 649, 316, 596, 0, 653, 654, 655, 656]), (1, [607, 0, 0, 608, 609, 607, 610, 611, 664, 149, 0, 614, 615, 616, 617, 618]), (15, [0, 0, 625, 665, 187, 188, 189, 666, 667, 668, 625, 665, 665, 665, 665, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(2741, 29962), (62506, 3029), (2741, 62730), (2741, 30026), (29739, 2388), (29739, 3028), (29739, 2900), (2741, 62794), (32830, 897), (34870, 29641), (61486, 977), (32830, 961), (63, 896), (63, 768), (34870, 30665), (61486, 3025), (32830, 29633), (32830, 25537), (32830, 17345), (35, 30988), (51, 30988), (99, 30988), (163, 30988), (701, 258), (2099, 28940), (49202, 15309), (32803, 30988), (1059, 30988), (1075, 30988), (1123, 30988), (1187, 30988), (701, 1282)]
private def lf_1 : List (Nat × Nat) := [(3123, 28940), (50226, 15309), (33827, 30988), (32828, 1794), (32824, 1794), (32816, 32719), (32800, 32735), (32864, 32526), (35508, 30027), (35380, 30155), (35892, 29643), (34864, 30671), (36912, 1794), (41056, 1794), (49200, 16335), (60, 1794), (56, 1794), (48, 32719), (96, 32526), (2740, 30027), (2612, 30155), (3124, 29643), (2096, 30671), (4144, 1794), (8288, 1794), (16432, 16335), (161, 32526), (189, 1794), (185, 1794), (177, 32526), (225, 32526), (2225, 30478)]
private def lf_2 : List (Nat × Nat) := [(4273, 1794), (8417, 1794), (16561, 1794), (32929, 32526), (58, 2949), (59, 2308), (58, 3013), (59, 2948), (59, 2820), (59, 3844), (59, 30980), (59, 26884), (59, 18692), (59, 35076), (1571, 30988), (697, 3334), (1587, 30988), (1635, 30988), (1699, 30988), (3619, 28940), (4785, 3334), (8929, 3334), (17073, 3334), (34339, 30988), (12394, 2965), (2725, 29978), (12395, 2324), (12395, 2964), (12395, 2836), (12395, 3860), (12395, 18708), (12395, 35092)]
private def lf_3 : List (Nat × Nat) := [(58, 3973), (1209, 2310), (58, 4037), (59, 3972), (12394, 3989), (12395, 3988), (32826, 2949), (32826, 3013), (45162, 2965), (32826, 3973), (32826, 4037), (45162, 3989), (37938, 2957), (2741, 1290), (5171, 2316), (32810, 3029), (37938, 3021), (5171, 2956), (5171, 2828), (5171, 26892), (5171, 18700), (2741, 34058), (42082, 7053), (2741, 5386), (9315, 6412), (36906, 3029), (58418, 7117), (9315, 7052), (9315, 6924), (9315, 22796), (2741, 38154), (32828, 770)]
private def lf_4 : List (Nat × Nat) := [(32824, 770), (33852, 770), (36912, 770), (41056, 770), (61, 770), (57, 770), (49, 32526), (33, 32526), (97, 32526), (1085, 770), (2097, 30478), (4145, 770), (8289, 770), (16433, 770), (32801, 32526), (189, 770), (185, 770), (1213, 770), (4273, 770), (8417, 770), (16561, 770), (60, 770), (56, 770), (1084, 770), (4144, 770), (8288, 770), (17458, 15309), (547, 30988), (563, 30988), (611, 30988), (675, 30988), (2611, 28940)]
private def lf_5 : List (Nat × Nat) := [(16946, 14797), (33315, 30988), (570, 2437), (571, 2308), (570, 2501), (571, 2436), (1083, 2820), (571, 3332), (571, 30980), (571, 26884), (571, 18692), (571, 35076), (12906, 2453), (12907, 2324), (12907, 2452), (13419, 2836), (12907, 3348), (12907, 18708), (12907, 35092), (4658, 2445), (4659, 2316), (1066, 31701), (4658, 2509), (4659, 2444), (4659, 3340), (4659, 26892), (4659, 18700), (4659, 35084), (4658, 2437), (4659, 2308), (4658, 2501), (4659, 2436)]
private def lf_6 : List (Nat × Nat) := [(1083, 31492), (4659, 3332), (1083, 30980), (4659, 26884), (4659, 18692), (4659, 35076), (12898, 2461), (12899, 2332), (12899, 2460), (12899, 3356), (12899, 18716), (12899, 35100), (8802, 6557), (8929, 7454), (8803, 6428), (8803, 6556), (8803, 7452), (8803, 22812), (8803, 39196), (8803, 2308), (2789, 29978), (8803, 2436), (1083, 27396), (8803, 3332), (1083, 26884), (8803, 18692), (8803, 35076), (5170, 2957), (1066, 3029), (5170, 3021), (5171, 35084), (9314, 7053)]
private def lf_7 : List (Nat × Nat) := [(5162, 3029), (25650, 7117), (9315, 39180), (49714, 14797), (33338, 2437), (33338, 2501), (45674, 2453), (37426, 2445), (33834, 31701), (37426, 2509), (37426, 2437), (37426, 2501), (45666, 2461), (41570, 6557), (33834, 3029), (37930, 3029), (545, 32014), (36914, 2957), (4147, 2316), (36914, 3021), (4147, 2956), (4147, 2828), (4147, 3340), (4147, 26892), (4147, 18700), (41058, 7053), (8291, 6412), (57394, 7117), (8291, 7052), (8291, 6924), (8291, 7436), (8291, 22796)]
private def lf_8 : List (Nat × Nat) := [(62, 33665), (60, 33665), (56, 33665), (48, 65487), (96, 65423), (2740, 62795), (2612, 62923), (1084, 33665), (2096, 63439), (4144, 33665), (8288, 33665), (16432, 49103), (701, 34050), (63, 33664), (63, 33024), (63, 33536), (63, 34560), (29867, 2388), (29867, 2900), (2101, 30666), (49, 32718), (33, 32734), (97, 32654), (62634, 2389), (2613, 30154), (2097, 30670), (16433, 16334), (32801, 32734), (1059, 31708), (1075, 31692), (1123, 31628), (57, 1922)]
private def lf_9 : List (Nat × Nat) := [(57, 1282), (57, 1794), (3123, 29644), (57, 30658), (57, 26562), (17459, 15308), (33827, 31708), (35, 31708), (3125, 29642), (51, 31692), (99, 31628), (1085, 898), (2099, 29644), (1085, 29634), (1085, 25538), (16435, 15308), (32803, 31708), (1067, 3028), (4145, 3342), (4145, 4046), (4145, 3982), (4145, 3854), (4145, 28622), (4145, 20430), (33835, 3028), (5163, 3028), (8289, 7438), (24625, 8142), (8289, 8078), (8289, 7950), (8289, 24462), (37931, 3028)]
private def lf_10 : List (Nat × Nat) := [(1059, 31500), (1075, 31500), (1123, 31500), (1187, 31500), (3123, 29452), (33827, 31500), (61, 1794), (4145, 1794), (8289, 1794), (16433, 1794), (2103, 29448), (61998, 465), (63, 1792), (61998, 2513), (63, 29440), (63, 25344), (63, 17152), (34338, 31197), (63018, 2517), (34354, 31181), (63146, 2389), (36402, 29133), (46186, 2965), (673, 32030), (1571, 31004), (1571, 31132), (1571, 63772), (737, 32030), (13419, 2324), (1635, 31004), (13419, 2964), (13419, 19220)]
private def lf_11 : List (Nat × Nat) := [(13419, 35092), (1570, 31197), (30250, 2517), (1586, 31181), (3634, 29133), (13418, 2965), (545, 32030), (545, 32158), (545, 64798), (1699, 31004), (13419, 19348), (35, 31500), (51, 31500), (99, 31500), (163, 31500), (2099, 29452), (1084, 29635), (1084, 25539), (1084, 17347), (32803, 31500), (3125, 29450), (1085, 29442), (1085, 25346), (1085, 17154), (33852, 29635), (33852, 25539), (3253, 29450), (1213, 29442), (1213, 25346), (1213, 17154), (5171, 27404), (5171, 19212)]
private def lf_12 : List (Nat × Nat) := [(9315, 23308), (677, 32010), (693, 32010), (741, 32010), (1083, 900), (1083, 260), (1083, 772), (33850, 29637), (33850, 25541), (33850, 17349), (33445, 32010), (673, 32014), (697, 1286), (689, 32014), (737, 32014), (1721, 262), (2737, 1286), (4785, 1286), (8929, 1286), (17073, 1286), (33441, 32014), (34868, 30667), (32824, 1286), (32864, 32014), (33848, 262), (36912, 1286), (41056, 1286), (32806, 897), (39, 30984), (32806, 977), (32806, 961), (39, 896)]
private def lf_13 : List (Nat × Nat) := [(39, 768), (39, 32008), (39, 33024), (2100, 30667), (56, 1286), (96, 32014), (1080, 262), (4144, 1286), (8288, 1286), (161, 32014), (185, 1286), (177, 32014), (225, 32014), (1209, 262), (2225, 1286), (4273, 1286), (8417, 1286), (16561, 1286), (32929, 32014), (189, 1282), (3122, 29645), (2229, 1290), (1082, 2949), (189, 27906), (1083, 2308), (27682, 5085), (1082, 3013), (1083, 2948), (1083, 18692), (1083, 35076), (701, 27906), (35890, 29645)]
private def lf_14 : List (Nat × Nat) := [(33850, 2949), (60450, 5085), (33850, 3013), (33830, 897), (1063, 30984), (33830, 977), (33830, 961), (1063, 896), (1063, 768), (35, 32012), (59, 1284), (51, 32012), (99, 32012), (163, 32012), (1701, 258), (547, 32012), (2099, 1284), (4147, 1284), (8291, 1284), (16435, 1284), (32803, 32012), (1189, 770), (185, 1798), (2225, 1798), (4273, 1798), (8417, 1798), (16561, 1798), (33828, 770), (32824, 1798), (36912, 1798), (41056, 1798), (1061, 770)]
private def lf_15 : List (Nat × Nat) := [(57, 1798), (2097, 1798), (4145, 1798), (8289, 1798), (16433, 1798), (1060, 770), (56, 1798), (4144, 1798), (8288, 1798), (17970, 14797), (5682, 2445), (5683, 2316), (1578, 2517), (5682, 2509), (5683, 2444), (5683, 26892), (5683, 18700), (5683, 35084), (1594, 2437), (1595, 2308), (28194, 4573), (1594, 2501), (1595, 2436), (1595, 30980), (1595, 26884), (1595, 18692), (1595, 35076), (50738, 14797), (38450, 2445), (34346, 2517), (38450, 2509), (34362, 2437)]
private def lf_16 : List (Nat × Nat) := [(60962, 4573), (34362, 2501), (1701, 33026), (1063, 63752), (1063, 33664), (1063, 33024), (1063, 33536)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 150 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 150
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 14 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 2

private def g_s2 : Graph := extend g_s1 8 5

private def g_s3 : Graph := extend g_s2 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 19 (extend g_s3 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 20 (extend g_s3 10 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1059) (b := 30988) sub' (by decide)
  · exact good_sound (a := 1059) (b := 30988) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1075) (b := 30988) sub' (by decide)
  · exact good_sound (a := 1059) (b := 30988) sub' (by decide)
  · exact good_sound (a := 1123) (b := 30988) sub' (by decide)
  · exact good_sound (a := 1187) (b := 30988) sub' (by decide)
  · exact good_sound (a := 701) (b := 1282) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 3123) (b := 28940) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_2
  · exact sound deg 2 20 _ sub' cert_3
  · exact good_sound (a := 50226) (b := 15309) sub' (by decide)
  · exact good_sound (a := 33827) (b := 30988) sub' (by decide)

private def g_s4 : Graph := extend g_s2 1 9

private def g_s5 : Graph := extend g_s4 15 8

private def g_s6 : Graph := extend g_s5 0 8

private def g_s7 : Graph := extend g_s6 7 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 25 (extend g_s7 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 36 (extend g_s7 5 8) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 25 _ sub' cert_4
  · exact good_sound (a := 60) (b := 770) sub' (by decide)
  · exact good_sound (a := 56) (b := 770) sub' (by decide)
  · exact good_sound (a := 48) (b := 32719) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 96) (b := 32526) sub' (by decide)
  · exact good_sound (a := 2740) (b := 30027) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_5
  · exact good_sound (a := 2612) (b := 30155) sub' (by decide)
  · exact good_sound (a := 1084) (b := 770) sub' (by decide)
  · exact good_sound (a := 2096) (b := 30671) sub' (by decide)
  · exact good_sound (a := 4144) (b := 770) sub' (by decide)
  · exact good_sound (a := 8288) (b := 770) sub' (by decide)
  · exact good_sound (a := 16432) (b := 16335) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 189) (b := 770) sub' (by decide)
  · exact good_sound (a := 185) (b := 770) sub' (by decide)
  · exact good_sound (a := 177) (b := 32526) sub' (by decide)
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact good_sound (a := 225) (b := 32526) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1213) (b := 770) sub' (by decide)
  · exact good_sound (a := 2225) (b := 30478) sub' (by decide)
  · exact good_sound (a := 4273) (b := 770) sub' (by decide)
  · exact good_sound (a := 8417) (b := 770) sub' (by decide)
  · exact good_sound (a := 16561) (b := 770) sub' (by decide)
  · exact good_sound (a := 32929) (b := 32526) sub' (by decide)

private def g_s8 : Graph := extend g_s5 0 9

private def g_s9 : Graph := extend g_s8 7 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 49 (extend g_s9 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 60 (extend g_s9 5 8) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 49 _ sub' cert_6
  · exact good_sound (a := 60) (b := 770) sub' (by decide)
  · exact good_sound (a := 56) (b := 770) sub' (by decide)
  · exact good_sound (a := 48) (b := 32719) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 96) (b := 32526) sub' (by decide)
  · exact good_sound (a := 2740) (b := 30027) sub' (by decide)
  · exact sound deg 6 60 _ sub' cert_7
  · exact good_sound (a := 2612) (b := 30155) sub' (by decide)
  · exact good_sound (a := 1084) (b := 770) sub' (by decide)
  · exact good_sound (a := 2096) (b := 30671) sub' (by decide)
  · exact good_sound (a := 4144) (b := 770) sub' (by decide)
  · exact good_sound (a := 8288) (b := 770) sub' (by decide)
  · exact good_sound (a := 16432) (b := 16335) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 189) (b := 770) sub' (by decide)
  · exact good_sound (a := 185) (b := 770) sub' (by decide)
  · exact good_sound (a := 177) (b := 32526) sub' (by decide)
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact good_sound (a := 225) (b := 32526) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1213) (b := 770) sub' (by decide)
  · exact good_sound (a := 2225) (b := 30478) sub' (by decide)
  · exact good_sound (a := 4273) (b := 770) sub' (by decide)
  · exact good_sound (a := 8417) (b := 770) sub' (by decide)
  · exact good_sound (a := 16561) (b := 770) sub' (by decide)
  · exact good_sound (a := 32929) (b := 32526) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 61) (b := 770) sub' (by decide)
  · exact good_sound (a := 57) (b := 770) sub' (by decide)
  · exact good_sound (a := 49) (b := 32526) sub' (by decide)
  · exact good_sound (a := 33) (b := 32526) sub' (by decide)
  · exact good_sound (a := 97) (b := 32526) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact node_8 deg sub'
  · exact good_sound (a := 1085) (b := 770) sub' (by decide)
  · exact good_sound (a := 2097) (b := 30478) sub' (by decide)
  · exact good_sound (a := 4145) (b := 770) sub' (by decide)
  · exact good_sound (a := 8289) (b := 770) sub' (by decide)
  · exact good_sound (a := 16433) (b := 770) sub' (by decide)
  · exact good_sound (a := 32801) (b := 32526) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32828) (b := 770) sub' (by decide)
  · exact good_sound (a := 32824) (b := 770) sub' (by decide)
  · exact good_sound (a := 32816) (b := 32719) sub' (by decide)
  · exact good_sound (a := 32800) (b := 32735) sub' (by decide)
  · exact good_sound (a := 32864) (b := 32526) sub' (by decide)
  · exact good_sound (a := 35508) (b := 30027) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 35380) (b := 30155) sub' (by decide)
  · exact good_sound (a := 33852) (b := 770) sub' (by decide)
  · exact good_sound (a := 34864) (b := 30671) sub' (by decide)
  · exact good_sound (a := 36912) (b := 770) sub' (by decide)
  · exact good_sound (a := 41056) (b := 770) sub' (by decide)
  · exact good_sound (a := 49200) (b := 16335) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 71 (extend g_s2 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 72 (extend g_s2 1 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35) (b := 30988) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 51) (b := 30988) sub' (by decide)
  · exact good_sound (a := 35) (b := 30988) sub' (by decide)
  · exact good_sound (a := 99) (b := 30988) sub' (by decide)
  · exact good_sound (a := 163) (b := 30988) sub' (by decide)
  · exact good_sound (a := 701) (b := 258) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 2099) (b := 28940) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_8
  · exact sound deg 2 72 _ sub' cert_9
  · exact good_sound (a := 49202) (b := 15309) sub' (by decide)
  · exact good_sound (a := 32803) (b := 30988) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 73 (extend g_s1 8 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32830) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34870) (b := 29641) sub' (by decide)
  · exact good_sound (a := 61486) (b := 977) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 32830) (b := 961) sub' (by decide)
  · exact good_sound (a := 63) (b := 896) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 63) (b := 768) sub' (by decide)
  · exact good_sound (a := 34870) (b := 30665) sub' (by decide)
  · exact good_sound (a := 61486) (b := 3025) sub' (by decide)
  · exact good_sound (a := 32830) (b := 29633) sub' (by decide)
  · exact good_sound (a := 32830) (b := 25537) sub' (by decide)
  · exact good_sound (a := 32830) (b := 17345) sub' (by decide)
  · exact sound deg 4 73 _ sub' cert_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 78 (extend g_0 14 7) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_0 14 9

private def g_s11 : Graph := extend g_s10 10 9

private def g_s12 : Graph := extend g_s11 7 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 87 (extend g_s12 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 104 (extend g_s12 15 10) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32828) (b := 1794) sub' (by decide)
  · exact good_sound (a := 32824) (b := 1794) sub' (by decide)
  · exact good_sound (a := 32816) (b := 32719) sub' (by decide)
  · exact good_sound (a := 32800) (b := 32735) sub' (by decide)
  · exact good_sound (a := 32864) (b := 32526) sub' (by decide)
  · exact good_sound (a := 35508) (b := 30027) sub' (by decide)
  · exact sound deg 6 87 _ sub' cert_12
  · exact good_sound (a := 35380) (b := 30155) sub' (by decide)
  · exact sound deg 2 104 _ sub' cert_13
  · exact good_sound (a := 34864) (b := 30671) sub' (by decide)
  · exact good_sound (a := 36912) (b := 1794) sub' (by decide)
  · exact good_sound (a := 41056) (b := 1794) sub' (by decide)
  · exact good_sound (a := 49200) (b := 16335) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 105 (extend g_s11 7 10) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 189) (b := 1794) sub' (by decide)
  · exact good_sound (a := 185) (b := 1794) sub' (by decide)
  · exact good_sound (a := 177) (b := 32526) sub' (by decide)
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact good_sound (a := 225) (b := 32526) sub' (by decide)
  · exact absurd rfl hne
  · exact node_12 deg sub'
  · exact absurd (by decide) hn
  · exact sound deg 2 105 _ sub' cert_14
  · exact good_sound (a := 2225) (b := 30478) sub' (by decide)
  · exact good_sound (a := 4273) (b := 1794) sub' (by decide)
  · exact good_sound (a := 8417) (b := 1794) sub' (by decide)
  · exact good_sound (a := 16561) (b := 1794) sub' (by decide)
  · exact good_sound (a := 32929) (b := 32526) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 106 (extend g_s10 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 107 (extend g_s10 10 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1059) (b := 31500) sub' (by decide)
  · exact good_sound (a := 1059) (b := 31500) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1075) (b := 31500) sub' (by decide)
  · exact good_sound (a := 1059) (b := 31500) sub' (by decide)
  · exact good_sound (a := 1123) (b := 31500) sub' (by decide)
  · exact good_sound (a := 1187) (b := 31500) sub' (by decide)
  · exact good_sound (a := 701) (b := 1282) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 3123) (b := 29452) sub' (by decide)
  · exact sound deg 2 106 _ sub' cert_15
  · exact sound deg 2 107 _ sub' cert_16
  · exact good_sound (a := 50226) (b := 15309) sub' (by decide)
  · exact good_sound (a := 33827) (b := 31500) sub' (by decide)

private def g_s13 : Graph := extend g_0 14 11

private def g_s14 : Graph := extend g_s13 2 1

private def g_s15 : Graph := extend g_s14 9 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 111 (extend g_s15 15 8) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34868) (b := 30667) sub' (by decide)
  · exact good_sound (a := 32824) (b := 1286) sub' (by decide)
  · exact good_sound (a := 32816) (b := 32719) sub' (by decide)
  · exact good_sound (a := 32800) (b := 32735) sub' (by decide)
  · exact good_sound (a := 32864) (b := 32014) sub' (by decide)
  · exact good_sound (a := 35508) (b := 30027) sub' (by decide)
  · exact sound deg 6 111 _ sub' cert_17
  · exact good_sound (a := 35380) (b := 30155) sub' (by decide)
  · exact good_sound (a := 33848) (b := 262) sub' (by decide)
  · exact good_sound (a := 34864) (b := 30671) sub' (by decide)
  · exact good_sound (a := 36912) (b := 1286) sub' (by decide)
  · exact good_sound (a := 41056) (b := 1286) sub' (by decide)
  · exact good_sound (a := 49200) (b := 16335) sub' (by decide)
  · exact absurd rfl hne

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 673) (b := 32014) sub' (by decide)
  · exact node_15 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 697) (b := 1286) sub' (by decide)
  · exact good_sound (a := 689) (b := 32014) sub' (by decide)
  · exact good_sound (a := 673) (b := 32014) sub' (by decide)
  · exact good_sound (a := 737) (b := 32014) sub' (by decide)
  · exact good_sound (a := 673) (b := 32014) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 1721) (b := 262) sub' (by decide)
  · exact good_sound (a := 2737) (b := 1286) sub' (by decide)
  · exact good_sound (a := 4785) (b := 1286) sub' (by decide)
  · exact good_sound (a := 8929) (b := 1286) sub' (by decide)
  · exact good_sound (a := 17073) (b := 1286) sub' (by decide)
  · exact good_sound (a := 33441) (b := 32014) sub' (by decide)

private def g_s16 : Graph := extend g_s13 2 10

private def g_s17 : Graph := extend g_s16 8 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 129 (extend g_s17 9 1) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 9 10

private def g_s19 : Graph := extend g_s18 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 132 (extend g_s19 7 8) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 770) sub' (by decide)
  · exact good_sound (a := 185) (b := 1798) sub' (by decide)
  · exact good_sound (a := 177) (b := 32526) sub' (by decide)
  · exact good_sound (a := 161) (b := 32526) sub' (by decide)
  · exact good_sound (a := 225) (b := 32526) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 132 _ sub' cert_19
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 770) sub' (by decide)
  · exact good_sound (a := 2225) (b := 1798) sub' (by decide)
  · exact good_sound (a := 4273) (b := 1798) sub' (by decide)
  · exact good_sound (a := 8417) (b := 1798) sub' (by decide)
  · exact good_sound (a := 16561) (b := 1798) sub' (by decide)
  · exact good_sound (a := 32929) (b := 32526) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35) (b := 32012) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 1284) sub' (by decide)
  · exact good_sound (a := 51) (b := 32012) sub' (by decide)
  · exact good_sound (a := 35) (b := 32012) sub' (by decide)
  · exact good_sound (a := 99) (b := 32012) sub' (by decide)
  · exact good_sound (a := 163) (b := 32012) sub' (by decide)
  · exact good_sound (a := 1701) (b := 258) sub' (by decide)
  · exact node_19 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 2099) (b := 1284) sub' (by decide)
  · exact good_sound (a := 4147) (b := 1284) sub' (by decide)
  · exact good_sound (a := 8291) (b := 1284) sub' (by decide)
  · exact good_sound (a := 16435) (b := 1284) sub' (by decide)
  · exact good_sound (a := 32803) (b := 32012) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 673) (b := 32014) sub' (by decide)
  · exact sound deg 2 129 _ sub' cert_18
  · exact absurd (by decide) hn
  · exact good_sound (a := 697) (b := 1286) sub' (by decide)
  · exact good_sound (a := 689) (b := 32014) sub' (by decide)
  · exact good_sound (a := 673) (b := 32014) sub' (by decide)
  · exact good_sound (a := 737) (b := 32014) sub' (by decide)
  · exact good_sound (a := 673) (b := 32014) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact node_18 deg sub'
  · exact good_sound (a := 2737) (b := 1286) sub' (by decide)
  · exact good_sound (a := 4785) (b := 1286) sub' (by decide)
  · exact good_sound (a := 8929) (b := 1286) sub' (by decide)
  · exact good_sound (a := 17073) (b := 1286) sub' (by decide)
  · exact good_sound (a := 33441) (b := 32014) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 148 (extend g_s16 8 15) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33830) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1063) (b := 30984) sub' (by decide)
  · exact good_sound (a := 33830) (b := 977) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 33830) (b := 961) sub' (by decide)
  · exact good_sound (a := 1063) (b := 896) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1063) (b := 768) sub' (by decide)
  · exact good_sound (a := 34870) (b := 30665) sub' (by decide)
  · exact good_sound (a := 1063) (b := 30984) sub' (by decide)
  · exact good_sound (a := 1063) (b := 30984) sub' (by decide)
  · exact good_sound (a := 1063) (b := 30984) sub' (by decide)
  · exact good_sound (a := 1063) (b := 30984) sub' (by decide)
  · exact sound deg 3 148 _ sub' cert_20

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 677) (b := 32010) sub' (by decide)
  · exact node_14 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 693) (b := 32010) sub' (by decide)
  · exact good_sound (a := 677) (b := 32010) sub' (by decide)
  · exact good_sound (a := 741) (b := 32010) sub' (by decide)
  · exact good_sound (a := 1083) (b := 900) sub' (by decide)
  · exact good_sound (a := 1083) (b := 260) sub' (by decide)
  · exact good_sound (a := 1083) (b := 772) sub' (by decide)
  · exact node_16 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 33850) (b := 29637) sub' (by decide)
  · exact good_sound (a := 33850) (b := 25541) sub' (by decide)
  · exact good_sound (a := 33850) (b := 17349) sub' (by decide)
  · exact good_sound (a := 33445) (b := 32010) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2741) (b := 29962) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2741) (b := 29962) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 62506) (b := 3029) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 78 _ sub' cert_11
  · exact good_sound (a := 2741) (b := 29962) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 2741) (b := 29962) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 2741) (b := 29962) sub' (by decide)
  · exact good_sound (a := 2741) (b := 29962) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2741) (b := 62730) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30035

theorem PEqualNP.Outside.L_lib_30035 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [0, 15], [0, 5], [1, 9], [1, 2], [2, 8], [2, 3], [3, 4], [4, 13], [6, 14], [4, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30035.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
