import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29714

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 9 ∧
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
  a.testBit 5 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [1, 141, 0, 0, 142, 27, 143, 144, 145, 0, 146, 147, 148, 149, 92, 150]), (15, [0, 0, 151, 152, 153, 154, 154, 155, 156, 2, 157, 158, 159, 160, 161, 0]), (6, [0, 3, 162, 163, 164, 165, 0, 166, 167, 18, 168, 169, 170, 171, 172, 0]), (10, [173, 173, 173, 0, 0, 173, 4, 173, 174, 9, 0, 175, 176, 10, 173, 177]), (8, [178, 0, 0, 179, 180, 181, 5, 178, 0, 178, 8, 182, 183, 184, 185, 186]), (14, [0, 187, 188, 189, 190, 191, 0, 192, 193, 6, 194, 195, 196, 197, 0, 198]), (12, [7, 199, 200, 200, 0, 0, 201, 202, 203, 200, 200, 200, 0, 204, 205, 206]), (1, [207, 0, 0, 208, 209, 210, 210, 211, 212, 0, 213, 214, 215, 216, 217, 218]), (2, [219, 220, 0, 0, 221, 219, 222, 223, 224, 225, 0, 226, 227, 228, 219, 229]), (8, [230, 0, 0, 231, 232, 230, 230, 233, 0, 234, 235, 236, 237, 238, 239, 240]), (8, [234, 0, 0, 179, 241, 181, 11, 234, 0, 234, 14, 182, 183, 15, 242, 243]), (14, [0, 187, 188, 189, 244, 191, 0, 192, 193, 12, 194, 195, 196, 245, 0, 198]), (4, [13, 246, 247, 247, 0, 0, 248, 249, 250, 247, 247, 247, 247, 0, 251, 252]), (1, [207, 0, 0, 253, 254, 255, 255, 256, 257, 0, 258, 259, 260, 261, 262, 263]), (2, [219, 264, 0, 0, 221, 219, 222, 265, 224, 266, 0, 226, 227, 228, 219, 267]), (14, [0, 268, 269, 189, 244, 191, 0, 270, 271, 16, 272, 195, 196, 273, 0, 274]), (4, [17, 275, 276, 277, 0, 0, 248, 278, 250, 277, 276, 277, 277, 0, 279, 280]), (1, [207, 0, 0, 253, 254, 255, 255, 256, 257, 0, 258, 259, 260, 261, 262, 263]), (10, [173, 173, 173, 0, 0, 173, 19, 173, 174, 22, 0, 175, 176, 23, 173, 281]), (1, [207, 0, 0, 208, 282, 207, 20, 207, 283, 0, 21, 284, 215, 285, 207, 286]), (12, [218, 287, 288, 288, 0, 0, 201, 289, 290, 288, 288, 288, 0, 204, 291, 292]), (2, [293, 294, 0, 0, 295, 296, 297, 298, 299, 300, 0, 226, 227, 301, 302, 303]), (8, [230, 0, 0, 231, 232, 230, 230, 233, 0, 304, 305, 236, 237, 238, 239, 240]), (1, [207, 0, 0, 208, 254, 207, 24, 207, 283, 0, 25, 284, 215, 26, 207, 286]), (4, [263, 275, 306, 306, 0, 0, 248, 307, 308, 306, 306, 306, 306, 0, 309, 310]), (2, [311, 294, 0, 0, 295, 296, 297, 312, 313, 314, 0, 226, 227, 301, 315, 316]), (4, [317, 275, 318, 318, 0, 0, 319, 320, 321, 318, 318, 318, 318, 0, 322, 323]), (10, [324, 28, 324, 0, 0, 324, 36, 324, 325, 53, 0, 326, 327, 56, 324, 85]), (8, [328, 0, 0, 329, 330, 328, 328, 331, 0, 29, 35, 332, 333, 334, 335, 336]), (12, [337, 338, 30, 339, 0, 0, 340, 341, 342, 339, 33, 339, 0, 343, 344, 345]), (1, [288, 0, 0, 31, 346, 288, 288, 288, 347, 0, 348, 349, 32, 350, 351, 352]), (15, [0, 0, 208, 353, 354, 355, 355, 356, 357, 173, 358, 359, 360, 361, 362, 0])]
private def br_1 : List (Nat × List Nat) := [(15, [0, 0, 215, 363, 354, 355, 355, 364, 365, 215, 358, 359, 360, 361, 362, 0]), (2, [366, 367, 0, 0, 368, 366, 366, 366, 369, 34, 0, 370, 371, 372, 373, 374]), (1, [288, 0, 0, 375, 346, 288, 288, 288, 347, 0, 300, 349, 376, 350, 351, 352]), (2, [219, 264, 0, 0, 221, 219, 222, 265, 377, 266, 0, 378, 371, 228, 219, 267]), (8, [181, 0, 0, 179, 180, 181, 37, 379, 0, 43, 49, 182, 183, 184, 181, 50]), (12, [38, 199, 200, 200, 0, 0, 340, 202, 203, 200, 200, 200, 0, 343, 42, 206]), (14, [0, 380, 381, 189, 382, 191, 0, 383, 384, 39, 385, 195, 196, 386, 0, 387]), (13, [40, 388, 389, 389, 389, 0, 0, 390, 391, 389, 389, 389, 389, 0, 392, 393]), (1, [41, 0, 0, 394, 395, 396, 396, 397, 398, 0, 399, 400, 401, 402, 403, 396]), (15, [0, 0, 404, 405, 406, 407, 407, 408, 409, 207, 410, 411, 412, 413, 414, 0]), (14, [0, 415, 205, 205, 190, 191, 0, 416, 417, 205, 205, 205, 205, 197, 0, 418]), (12, [337, 287, 44, 339, 0, 0, 340, 419, 342, 339, 47, 339, 0, 343, 344, 420]), (1, [288, 0, 0, 45, 346, 288, 288, 288, 347, 0, 348, 349, 46, 350, 351, 352]), (13, [421, 422, 423, 424, 424, 0, 0, 425, 426, 424, 423, 424, 424, 0, 427, 428]), (13, [401, 422, 429, 429, 429, 0, 0, 430, 431, 429, 429, 429, 424, 0, 432, 428]), (2, [433, 367, 0, 0, 368, 433, 433, 433, 369, 48, 0, 370, 371, 372, 373, 374]), (1, [288, 0, 0, 375, 346, 288, 288, 288, 347, 0, 300, 349, 376, 350, 351, 352]), (2, [219, 220, 0, 0, 221, 219, 222, 223, 377, 225, 0, 378, 371, 228, 219, 229]), (12, [51, 287, 434, 339, 0, 0, 340, 435, 436, 339, 434, 339, 0, 343, 52, 420]), (6, [0, 437, 438, 439, 440, 441, 0, 442, 443, 439, 444, 445, 439, 446, 447, 0]), (14, [0, 448, 449, 450, 190, 191, 0, 451, 452, 450, 449, 450, 450, 197, 0, 453]), (1, [454, 0, 0, 455, 456, 454, 454, 454, 457, 0, 54, 458, 459, 460, 461, 462]), (12, [463, 338, 464, 465, 0, 0, 340, 466, 467, 465, 55, 465, 0, 343, 468, 345]), (2, [433, 367, 0, 0, 368, 433, 433, 433, 369, 314, 0, 370, 469, 372, 373, 374]), (4, [57, 275, 60, 277, 0, 0, 470, 471, 250, 277, 62, 277, 277, 0, 66, 472]), (1, [58, 0, 0, 473, 59, 263, 263, 474, 475, 0, 476, 477, 478, 317, 479, 263]), (15, [0, 0, 480, 481, 207, 482, 482, 483, 484, 207, 485, 486, 487, 488, 489, 0]), (12, [395, 338, 346, 346, 0, 0, 340, 490, 491, 346, 346, 346, 0, 343, 492, 345]), (1, [306, 0, 0, 493, 61, 306, 306, 306, 494, 0, 495, 496, 497, 318, 498, 499]), (12, [395, 338, 346, 346, 0, 0, 340, 490, 491, 346, 346, 346, 0, 343, 492, 345]), (1, [306, 0, 0, 493, 63, 306, 306, 306, 494, 0, 64, 496, 497, 318, 498, 499]), (12, [395, 338, 346, 346, 0, 0, 340, 490, 491, 346, 346, 346, 0, 343, 492, 345])]
private def br_2 : List (Nat × List Nat) := [(2, [500, 501, 0, 0, 65, 500, 500, 500, 502, 314, 0, 503, 504, 505, 506, 507]), (12, [463, 508, 464, 509, 0, 0, 510, 466, 467, 509, 368, 509, 0, 510, 468, 511]), (1, [67, 0, 0, 512, 71, 309, 309, 513, 514, 0, 515, 516, 517, 322, 72, 309]), (14, [0, 518, 519, 519, 519, 191, 0, 520, 521, 519, 519, 519, 519, 68, 0, 522]), (12, [523, 338, 288, 288, 0, 0, 386, 289, 290, 288, 288, 288, 0, 343, 69, 345]), (13, [70, 524, 525, 525, 525, 0, 0, 526, 527, 525, 525, 525, 525, 0, 525, 528]), (15, [0, 0, 529, 530, 531, 532, 532, 533, 534, 207, 535, 536, 537, 538, 414, 0]), (12, [395, 338, 346, 346, 0, 0, 340, 490, 491, 346, 346, 346, 0, 343, 492, 345]), (12, [539, 338, 351, 351, 0, 0, 340, 540, 541, 351, 351, 351, 0, 343, 73, 345]), (15, [0, 0, 542, 543, 544, 545, 545, 546, 547, 207, 548, 549, 550, 538, 74, 0]), (5, [551, 552, 553, 554, 555, 0, 0, 556, 557, 75, 558, 559, 560, 561, 0, 84]), (6, [0, 76, 562, 563, 564, 565, 0, 566, 567, 568, 569, 570, 571, 572, 80, 0]), (13, [573, 574, 575, 575, 575, 0, 0, 576, 577, 575, 575, 575, 575, 0, 77, 578]), (8, [579, 0, 0, 579, 580, 181, 78, 579, 0, 579, 79, 579, 579, 581, 579, 582]), (14, [0, 583, 392, 392, 392, 191, 0, 584, 585, 392, 392, 392, 392, 392, 0, 586]), (2, [587, 264, 0, 0, 588, 589, 589, 590, 591, 592, 0, 593, 594, 595, 219, 267]), (13, [596, 597, 598, 598, 598, 0, 0, 599, 600, 598, 598, 598, 598, 0, 81, 601]), (14, [0, 602, 82, 603, 279, 191, 0, 604, 585, 603, 83, 603, 603, 605, 0, 606]), (8, [392, 0, 0, 607, 608, 392, 392, 609, 0, 610, 611, 612, 613, 614, 610, 615]), (2, [616, 617, 0, 0, 618, 619, 619, 620, 621, 622, 0, 623, 624, 625, 219, 626]), (6, [0, 627, 562, 563, 564, 565, 0, 566, 567, 568, 569, 570, 571, 572, 628, 0]), (6, [0, 177, 86, 629, 630, 631, 0, 632, 633, 281, 90, 634, 635, 636, 637, 0]), (8, [638, 0, 0, 639, 640, 638, 638, 641, 0, 87, 642, 643, 644, 645, 646, 439]), (12, [647, 338, 88, 465, 0, 0, 340, 341, 648, 465, 89, 465, 0, 343, 562, 345]), (1, [288, 0, 0, 649, 346, 288, 288, 288, 347, 0, 464, 349, 650, 350, 351, 352]), (1, [288, 0, 0, 649, 346, 288, 288, 288, 347, 0, 651, 349, 650, 350, 351, 352]), (12, [652, 338, 653, 465, 0, 0, 340, 341, 654, 465, 91, 465, 0, 343, 569, 345]), (2, [655, 367, 0, 0, 368, 655, 655, 655, 369, 656, 0, 370, 657, 372, 373, 374]), (15, [0, 0, 658, 659, 660, 661, 661, 662, 663, 93, 664, 665, 666, 667, 133, 0]), (6, [0, 94, 668, 669, 670, 671, 0, 672, 673, 120, 674, 675, 676, 677, 130, 0]), (5, [678, 679, 680, 554, 681, 0, 0, 682, 683, 95, 684, 559, 560, 685, 0, 686]), (2, [219, 294, 0, 0, 96, 219, 108, 219, 224, 111, 0, 226, 227, 112, 219, 687])]
private def br_3 : List (Nat × List Nat) := [(8, [688, 0, 0, 179, 97, 181, 98, 688, 0, 688, 221, 182, 183, 104, 688, 689]), (10, [173, 330, 232, 0, 0, 173, 180, 690, 174, 232, 0, 175, 176, 241, 173, 640]), (10, [173, 328, 230, 0, 0, 173, 99, 691, 174, 230, 0, 175, 176, 101, 173, 638]), (14, [0, 692, 100, 189, 190, 191, 0, 693, 694, 695, 696, 195, 196, 197, 0, 697]), (12, [698, 415, 205, 205, 0, 0, 699, 416, 700, 205, 205, 205, 0, 701, 205, 418]), (4, [102, 246, 247, 247, 0, 0, 248, 249, 250, 247, 247, 247, 247, 0, 103, 252]), (1, [207, 0, 0, 702, 254, 703, 703, 704, 705, 0, 706, 707, 708, 709, 262, 309]), (1, [207, 0, 0, 702, 254, 703, 703, 704, 705, 0, 706, 707, 708, 709, 207, 309]), (10, [173, 334, 238, 0, 0, 173, 184, 710, 174, 238, 0, 175, 176, 105, 173, 645]), (4, [106, 275, 276, 277, 0, 0, 248, 278, 250, 277, 276, 277, 277, 0, 107, 280]), (1, [207, 0, 0, 702, 254, 703, 703, 704, 705, 0, 706, 707, 708, 709, 262, 309]), (1, [207, 0, 0, 702, 254, 703, 703, 704, 705, 0, 706, 707, 708, 709, 207, 309]), (8, [711, 0, 0, 179, 712, 181, 109, 711, 0, 711, 222, 182, 183, 713, 711, 714]), (14, [0, 692, 110, 189, 715, 191, 0, 693, 716, 695, 717, 195, 196, 718, 0, 697]), (12, [381, 415, 205, 205, 0, 0, 201, 416, 719, 205, 205, 205, 0, 204, 205, 418]), (1, [720, 0, 0, 375, 721, 722, 722, 720, 723, 0, 314, 724, 376, 725, 592, 726]), (8, [727, 0, 0, 179, 728, 181, 113, 727, 0, 727, 228, 182, 183, 116, 727, 729]), (4, [114, 246, 247, 247, 0, 0, 730, 249, 731, 247, 247, 247, 247, 0, 115, 252]), (1, [207, 0, 0, 702, 732, 703, 703, 704, 705, 0, 301, 707, 708, 709, 262, 309]), (1, [207, 0, 0, 702, 732, 703, 703, 704, 705, 0, 301, 707, 708, 709, 207, 309]), (10, [173, 334, 238, 0, 0, 173, 184, 710, 174, 238, 0, 175, 176, 117, 173, 645]), (4, [118, 733, 276, 734, 0, 0, 730, 278, 731, 734, 505, 734, 734, 0, 119, 735]), (1, [207, 0, 0, 702, 254, 703, 703, 704, 705, 0, 706, 707, 708, 709, 262, 309]), (1, [207, 0, 0, 702, 254, 703, 703, 704, 705, 0, 706, 707, 708, 709, 207, 309]), (5, [678, 679, 680, 554, 681, 0, 0, 682, 683, 121, 684, 559, 560, 685, 0, 736]), (10, [173, 173, 173, 0, 0, 173, 122, 173, 174, 125, 0, 175, 176, 126, 173, 281]), (1, [207, 0, 0, 208, 282, 207, 123, 207, 283, 0, 124, 284, 215, 285, 207, 286]), (12, [291, 287, 288, 288, 0, 0, 201, 289, 290, 288, 288, 288, 0, 204, 291, 292]), (2, [302, 294, 0, 0, 295, 296, 297, 298, 299, 300, 0, 226, 227, 301, 302, 303]), (8, [230, 0, 0, 231, 232, 230, 230, 233, 0, 737, 738, 236, 237, 238, 239, 240]), (1, [207, 0, 0, 208, 254, 207, 127, 207, 283, 0, 128, 284, 215, 129, 207, 286]), (4, [309, 275, 306, 306, 0, 0, 248, 307, 308, 306, 306, 306, 306, 0, 309, 310])]
private def br_4 : List (Nat × List Nat) := [(2, [315, 294, 0, 0, 295, 296, 297, 312, 313, 314, 0, 226, 227, 301, 315, 316]), (4, [322, 275, 318, 318, 0, 0, 319, 320, 321, 318, 318, 318, 318, 0, 322, 323]), (5, [678, 679, 680, 554, 681, 0, 0, 682, 683, 131, 684, 559, 560, 685, 0, 736]), (12, [739, 740, 741, 741, 0, 0, 201, 742, 743, 741, 741, 741, 0, 204, 132, 447]), (1, [207, 0, 0, 208, 492, 291, 291, 744, 745, 0, 468, 746, 215, 747, 207, 291]), (12, [748, 338, 749, 465, 0, 0, 340, 341, 654, 465, 749, 465, 0, 343, 134, 345]), (5, [678, 679, 680, 554, 750, 0, 0, 682, 683, 135, 558, 559, 560, 751, 0, 140]), (13, [414, 574, 752, 752, 752, 0, 0, 753, 754, 752, 752, 752, 752, 0, 136, 138]), (14, [0, 755, 137, 603, 756, 191, 0, 757, 758, 759, 760, 761, 762, 763, 0, 764]), (8, [392, 0, 0, 607, 765, 392, 392, 609, 0, 737, 611, 612, 613, 766, 737, 615]), (14, [0, 755, 139, 603, 767, 191, 0, 757, 758, 759, 768, 769, 770, 771, 0, 764]), (8, [586, 0, 0, 772, 765, 586, 586, 773, 0, 737, 611, 774, 775, 766, 776, 449]), (6, [0, 686, 668, 669, 564, 777, 0, 672, 673, 736, 569, 778, 676, 779, 736, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(2285, 514), (18605, 41554), (18605, 33346), (2413, 642), (2285, 770), (18605, 42578), (20653, 43602), (18605, 45650), (18605, 41538), (2285, 33282), (34924, 899), (34920, 899), (32880, 899), (32864, 899), (35052, 771), (35180, 643), (33904, 899), (34912, 899), (36960, 899), (41056, 899), (49248, 899), (2156, 899), (2152, 899), (112, 899), (96, 899), (2284, 771), (2412, 643), (1136, 899), (2144, 899), (4192, 899), (8288, 899), (16480, 899)]
private def lf_1 : List (Nat × Nat) := [(17575, 47704), (17831, 47704), (19623, 45656), (21671, 43608), (50341, 14938), (1126, 897), (18857, 42582), (16817, 34374), (16673, 48734), (18849, 46686), (20897, 44638), (24993, 34374), (1126, 17281), (1126, 33665), (18478, 33729), (18476, 33731), (18472, 42967), (16432, 34759), (16416, 49119), (18606, 33601), (18732, 643), (17456, 33731), (18464, 47071), (20512, 45023), (24608, 34759), (51246, 961), (353, 7694), (353, 7692), (17591, 39496), (353, 7822), (1253, 6922), (17591, 47688)]
private def lf_2 : List (Nat × Nat) := [(353, 24076), (353, 40462), (16547, 48732), (18603, 42580), (114, 8077), (98, 8077), (226, 7949), (354, 7821), (1122, 7053), (2146, 6029), (20643, 44636), (8290, 8077), (16482, 8077), (32866, 8077), (16549, 47706), (1505, 518), (19881, 41558), (17841, 33350), (1377, 646), (16807, 47704), (1505, 516), (18599, 45656), (20647, 43608), (17841, 41542), (1505, 33286), (353, 1540), (2537, 1540), (497, 1540), (481, 1540), (2158, 897), (2158, 1921), (2529, 1540)]
private def lf_3 : List (Nat × Nat) := [(4577, 1540), (8673, 1540), (16865, 1540), (33249, 1540), (16817, 42566), (2158, 17281), (2158, 33665), (16432, 42951), (24608, 33731), (353, 7710), (353, 7708), (25767, 39512), (353, 7838), (9445, 6938), (353, 24092), (353, 40478), (2154, 1941), (16563, 42564), (98, 8093), (226, 7965), (354, 7837), (9314, 7069), (2146, 6045), (4194, 3997), (8290, 8093), (16482, 8093), (32866, 8093), (1521, 518), (1393, 646), (1521, 516), (1521, 33286), (18478, 41921)]
private def lf_4 : List (Nat × Nat) := [(18476, 41923), (18606, 41793), (24864, 643), (17456, 41923), (24608, 899), (51246, 9153), (9445, 6682), (8673, 7708), (9447, 6680), (8545, 7838), (9447, 23064), (9447, 39448), (50343, 14936), (16563, 34372), (16803, 48732), (18595, 46684), (24739, 34372), (49315, 15964), (1253, 6666), (227, 7692), (355, 7820), (227, 7948), (32866, 24461), (227, 40460), (33890, 901), (16551, 47704), (19627, 41556), (16549, 48730), (17587, 33348), (1379, 644), (1251, 772), (1251, 516)]
private def lf_5 : List (Nat × Nat) := [(17587, 41540), (33890, 17285), (1251, 33284), (34926, 897), (34926, 1921), (227, 7708), (355, 7836), (227, 7964), (32866, 24477), (227, 40476), (33906, 901), (1395, 644), (1267, 772), (1267, 516), (33906, 17285), (1267, 33284), (41058, 8093), (8419, 7708), (24739, 40540), (8547, 7836), (8419, 7964), (41058, 24477), (8419, 40476), (17573, 47706), (17829, 47706), (19621, 45658), (21669, 43610), (353, 1542), (2537, 1542), (497, 1542), (481, 1542), (2529, 1542)]
private def lf_6 : List (Nat × Nat) := [(4577, 1542), (8673, 1542), (16865, 1542), (33249, 1542), (33894, 7049), (1269, 6666), (1255, 6664), (17589, 39498), (1397, 6794), (1255, 6920), (17589, 47690), (33894, 23433), (1269, 39434), (243, 7692), (483, 7692), (1251, 6668), (2275, 5644), (8419, 7692), (16611, 7692), (32995, 7692), (34920, 1542), (32880, 7694), (32864, 7694), (18731, 42708), (17575, 47960), (33904, 6668), (34912, 5646), (36960, 1542), (41056, 7694), (49248, 7694), (34920, 5638), (20771, 44764)]
private def lf_7 : List (Nat × Nat) := [(20643, 44892), (229, 7690), (231, 7688), (247, 7688), (487, 7688), (2279, 5640), (20645, 43610), (8423, 7688), (16615, 7688), (32999, 7688), (2283, 516), (4323, 516), (16805, 47706), (18597, 45658), (16801, 48734), (17462, 39881), (17460, 39883), (16432, 40911), (17590, 39753), (17716, 6795), (17456, 39887), (24608, 40911), (50230, 7113), (353, 15902), (353, 15900), (353, 16030), (1253, 15130), (353, 32284), (353, 48670), (34922, 10133), (32882, 8077), (32866, 16285)]
private def lf_8 : List (Nat × Nat) := [(32994, 16157), (33122, 16029), (33890, 15261), (34914, 14237), (36962, 12189), (41058, 8077), (49250, 16285), (33892, 15259), (34920, 10135), (32880, 8079), (32864, 16287), (34020, 15131), (33120, 16031), (33888, 15263), (34912, 14239), (36960, 12191), (41056, 8079), (49248, 16287), (353, 24078), (353, 24206), (1253, 23306), (353, 56846), (1381, 6794), (1253, 39434), (33894, 15257), (1253, 14874), (2283, 9748), (1255, 14872), (2411, 9876), (1255, 15128), (33894, 31641), (1253, 47642)]
private def lf_9 : List (Nat × Nat) := [(4323, 11804), (4451, 11932), (4323, 12060), (36962, 28573), (229, 7688), (33249, 7692), (33121, 7822), (1253, 39690), (1126, 39817), (1124, 39819), (49569, 15964), (112, 40847), (96, 40847), (1254, 39689), (1380, 6795), (1120, 39823), (2144, 38799), (8288, 40847), (16480, 40847), (1253, 23050), (33249, 24076), (1255, 23048), (33121, 24206), (1253, 56074), (1253, 55818), (227, 1540), (2283, 1540), (243, 1540), (483, 1540), (2275, 1540), (4323, 1540), (8419, 1540)]
private def lf_10 : List (Nat × Nat) := [(16611, 1540), (32995, 1540), (33906, 7053), (1267, 6668), (1271, 6664), (1395, 6796), (1267, 6924), (33906, 23437), (20645, 44634), (25765, 39514), (9573, 6810), (9445, 39450), (34922, 1941), (32994, 7965), (33122, 7837), (42082, 7069), (34914, 6045), (36962, 3997), (49250, 8093), (42084, 7067), (34920, 1943), (32864, 8095), (42212, 6939), (42340, 6811), (42080, 7071), (34912, 6047), (36960, 3999), (41056, 8095), (49248, 8095), (371, 7820), (243, 7948), (32882, 24461)]
private def lf_11 : List (Nat × Nat) := [(2283, 1556), (483, 7708), (9443, 6684), (2275, 5660), (4323, 3612), (16611, 7708), (32995, 7708), (229, 7704), (231, 7704), (487, 7704), (2279, 5656), (4327, 3608), (8423, 7704), (16615, 7704), (32999, 7704), (245, 7690), (247, 6664), (16565, 48714), (245, 40458), (34922, 18325), (32994, 24349), (33122, 24221), (42082, 23453), (34914, 22429), (36962, 20381), (9445, 23066), (227, 24092), (355, 24220), (227, 24348), (9445, 55834), (24608, 8079), (1269, 31242)]
private def lf_12 : List (Nat × Nat) := [(227, 32284), (355, 32412), (227, 32540), (1269, 64010), (33908, 31627), (34920, 26519), (32880, 32655), (32864, 32671), (34036, 31499), (34164, 31371), (33904, 31631), (34912, 30623), (36960, 28575), (41056, 24479), (49250, 8077), (16739, 7820), (16611, 7948), (33908, 23435), (34920, 18327), (32880, 24463), (32864, 24479), (34036, 23307), (34164, 23179), (33904, 23439), (34912, 22431), (36960, 20383), (1207, 55880), (1078, 55880), (1076, 56267), (2088, 59351), (48, 65487), (1206, 55880)]
private def lf_13 : List (Nat × Nat) := [(1334, 55880), (1072, 56271), (2080, 63455), (4128, 61407), (8224, 57311), (1140, 23435), (2152, 18327), (112, 24463), (96, 24479), (1268, 23307), (1396, 23179), (16547, 15964), (1136, 23439), (2144, 22431), (4192, 20383), (8288, 24479), (16482, 16285), (49248, 15902), (16611, 15900), (16739, 16028), (16611, 16156), (16482, 49053), (1142, 23433), (9318, 23449), (1142, 31625), (1142, 56201), (353, 32286), (353, 32414), (1269, 23306), (353, 65054), (16482, 901), (118, 32649)]
private def lf_14 : List (Nat × Nat) := [(102, 32665), (16739, 644), (16611, 772), (16611, 516), (2150, 30617), (4198, 28569), (8294, 24473), (16480, 16287), (16480, 15902), (16480, 15900), (16480, 16286), (16480, 16158), (16480, 49055), (1269, 23050), (1271, 23048), (1397, 23178), (1271, 31240), (1271, 55816), (2537, 26132), (497, 32268), (481, 32284), (33910, 23433), (1521, 23052), (2529, 30236), (4577, 28188), (8673, 24092), (33249, 32284), (16480, 903), (16480, 518), (247, 32264), (229, 32280), (16480, 902)]
private def lf_15 : List (Nat × Nat) := [(16480, 774), (16480, 516), (2279, 30232), (4327, 28184), (8423, 24088), (16480, 33671), (33973, 23114), (33975, 23112), (2152, 34695), (112, 34695), (96, 34695), (50469, 15066), (50341, 15194), (2144, 34695), (4192, 34695), (8288, 34695), (16480, 34695), (353, 34310), (2537, 34310), (497, 34310), (481, 34310), (50593, 14940), (2529, 34310), (4577, 34310), (8673, 34310), (16865, 34310), (1140, 7051), (1271, 6920), (18603, 9812), (20643, 11868), (50339, 14940), (1136, 7055)]
private def lf_16 : List (Nat × Nat) := [(1136, 6668), (1269, 6922), (229, 40458), (1136, 516), (20647, 11864), (34924, 17283), (34920, 17283), (32880, 17283), (32864, 17283), (35052, 17155), (35180, 17027), (33904, 17283), (34912, 17283), (36960, 17283), (41056, 17283), (2156, 17283), (2152, 17283), (112, 17283), (96, 17283), (2284, 17155), (2412, 17027), (1136, 17283), (2144, 17283), (4192, 17283), (8288, 17283), (2223, 49728), (2094, 49728), (2092, 50115), (48, 50115), (2222, 49728), (2350, 49728), (1072, 50115)]
private def lf_17 : List (Nat × Nat) := [(8224, 50115), (34989, 16962), (49317, 14938), (118, 17281), (118, 50049), (369, 1670), (353, 1670), (353, 16898), (353, 17026), (245, 17154), (353, 16896), (19496, 41943), (353, 49666), (16436, 39883), (16567, 39496), (245, 6922), (16567, 47688), (2154, 18325), (98, 24477), (226, 24349), (354, 24221), (9314, 23453), (2146, 22429), (4194, 20381), (8290, 24477), (8545, 1670), (102, 17281), (16817, 33350), (24993, 33350), (102, 50049), (16432, 33735), (229, 17154)]
private def lf_18 : List (Nat × Nat) := [(17456, 33735), (24608, 33735), (229, 6922), (227, 516), (243, 516), (98, 17285), (483, 516), (2275, 516), (8419, 516), (32995, 516), (8294, 17281), (16817, 41542), (8294, 50049), (24743, 39512), (8421, 6938), (16563, 41540), (8421, 6682), (8423, 6680), (8423, 39448), (34991, 16960), (34926, 17281), (34926, 18305), (16480, 8079), (16480, 7694), (16480, 7692), (16480, 8078), (16480, 7950), (32994, 24333), (33122, 24205), (34914, 22413), (41058, 24461), (49248, 8079)]
private def lf_19 : List (Nat × Nat) := [(49248, 7692), (48, 57295), (8224, 57295), (49248, 15900), (49248, 16286), (49248, 16158), (2285, 16898), (2287, 25104), (2413, 17026), (2285, 17154), (2287, 16896), (2287, 26128), (4335, 27152), (2287, 29200), (2287, 25088), (2287, 49664), (497, 24076), (8673, 24076), (2287, 57872), (2287, 58896), (4335, 59920), (2287, 61968), (2287, 57856), (2537, 58902), (481, 65054), (2529, 63006), (4577, 60958), (16865, 48670), (96, 24463), (2144, 22415), (8288, 24463)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17, lf_18, lf_19]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 141 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 141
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

private def g_s1 : Graph := extend g_0 9 0

private def g_s2 : Graph := extend g_s1 15 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 18 (extend g_s2 6 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 2156) (b := 899) sub' (by decide)
  · exact good_sound (a := 2152) (b := 899) sub' (by decide)
  · exact good_sound (a := 112) (b := 899) sub' (by decide)
  · exact good_sound (a := 96) (b := 899) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2284) (b := 771) sub' (by decide)
  · exact good_sound (a := 2412) (b := 643) sub' (by decide)
  · exact sound deg 4 18 _ sub' cert_1
  · exact good_sound (a := 1136) (b := 899) sub' (by decide)
  · exact good_sound (a := 2144) (b := 899) sub' (by decide)
  · exact good_sound (a := 4192) (b := 899) sub' (by decide)
  · exact good_sound (a := 8288) (b := 899) sub' (by decide)
  · exact good_sound (a := 16480) (b := 899) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34924) (b := 899) sub' (by decide)
  · exact good_sound (a := 34920) (b := 899) sub' (by decide)
  · exact good_sound (a := 32880) (b := 899) sub' (by decide)
  · exact good_sound (a := 32864) (b := 899) sub' (by decide)
  · exact good_sound (a := 32864) (b := 899) sub' (by decide)
  · exact good_sound (a := 35052) (b := 771) sub' (by decide)
  · exact good_sound (a := 35180) (b := 643) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 33904) (b := 899) sub' (by decide)
  · exact good_sound (a := 34912) (b := 899) sub' (by decide)
  · exact good_sound (a := 36960) (b := 899) sub' (by decide)
  · exact good_sound (a := 41056) (b := 899) sub' (by decide)
  · exact good_sound (a := 49248) (b := 899) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 28 (extend g_s3 10 1) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 37 (extend g_s4 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 43 (extend g_s4 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 49 (extend g_s4 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 50 (extend g_s4 8 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16673) (b := 48734) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18857) (b := 42582) sub' (by decide)
  · exact good_sound (a := 16817) (b := 34374) sub' (by decide)
  · exact good_sound (a := 16673) (b := 48734) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_3
  · exact good_sound (a := 16801) (b := 48734) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 43 _ sub' cert_4
  · exact sound deg 2 49 _ sub' cert_5
  · exact good_sound (a := 18849) (b := 46686) sub' (by decide)
  · exact good_sound (a := 20897) (b := 44638) sub' (by decide)
  · exact good_sound (a := 24993) (b := 34374) sub' (by decide)
  · exact good_sound (a := 16673) (b := 48734) sub' (by decide)
  · exact sound deg 3 50 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 53 (extend g_s3 10 9) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s3 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 57 (extend g_s5 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 60 (extend g_s5 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 62 (extend g_s5 4 10) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 67 (extend g_s6 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 71 (extend g_s6 1 4) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 1 14

private def g_s8 : Graph := extend g_s7 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 74 (extend g_s8 15 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33908) (b := 23435) sub' (by decide)
  · exact good_sound (a := 34920) (b := 18327) sub' (by decide)
  · exact good_sound (a := 32880) (b := 24463) sub' (by decide)
  · exact good_sound (a := 32864) (b := 24479) sub' (by decide)
  · exact good_sound (a := 32864) (b := 24479) sub' (by decide)
  · exact good_sound (a := 34036) (b := 23307) sub' (by decide)
  · exact good_sound (a := 34164) (b := 23179) sub' (by decide)
  · exact good_sound (a := 16547) (b := 48732) sub' (by decide)
  · exact good_sound (a := 33904) (b := 23439) sub' (by decide)
  · exact good_sound (a := 34912) (b := 22431) sub' (by decide)
  · exact good_sound (a := 36960) (b := 20383) sub' (by decide)
  · exact good_sound (a := 41056) (b := 24479) sub' (by decide)
  · exact sound deg 6 74 _ sub' cert_13
  · exact absurd rfl hne

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49250) (b := 8077) sub' (by decide)
  · exact good_sound (a := 1269) (b := 6666) sub' (by decide)
  · exact good_sound (a := 16611) (b := 7692) sub' (by decide)
  · exact good_sound (a := 16611) (b := 7692) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17589) (b := 39498) sub' (by decide)
  · exact good_sound (a := 16739) (b := 7820) sub' (by decide)
  · exact good_sound (a := 16611) (b := 7948) sub' (by decide)
  · exact good_sound (a := 16611) (b := 7692) sub' (by decide)
  · exact good_sound (a := 16611) (b := 7692) sub' (by decide)
  · exact good_sound (a := 16611) (b := 7692) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17589) (b := 47690) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 1269) (b := 39434) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 67 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34922) (b := 18325) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_12
  · exact good_sound (a := 32866) (b := 24477) sub' (by decide)
  · exact good_sound (a := 32866) (b := 24477) sub' (by decide)
  · exact good_sound (a := 32994) (b := 24349) sub' (by decide)
  · exact good_sound (a := 33122) (b := 24221) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 42082) (b := 23453) sub' (by decide)
  · exact good_sound (a := 34914) (b := 22429) sub' (by decide)
  · exact good_sound (a := 36962) (b := 20381) sub' (by decide)
  · exact good_sound (a := 41058) (b := 24477) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 32866) (b := 24477) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 57 _ sub' cert_8
  · exact good_sound (a := 9445) (b := 6682) sub' (by decide)
  · exact sound deg 3 60 _ sub' cert_9
  · exact good_sound (a := 9447) (b := 6680) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 25765) (b := 39514) sub' (by decide)
  · exact good_sound (a := 9573) (b := 6810) sub' (by decide)
  · exact good_sound (a := 9445) (b := 6938) sub' (by decide)
  · exact good_sound (a := 9447) (b := 6680) sub' (by decide)
  · exact sound deg 4 62 _ sub' cert_10
  · exact good_sound (a := 9447) (b := 6680) sub' (by decide)
  · exact good_sound (a := 9447) (b := 6680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 9445) (b := 39450) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 85 (extend g_s3 10 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17573) (b := 47706) sub' (by decide)
  · exact sound deg 5 28 _ sub' cert_2
  · exact good_sound (a := 17573) (b := 47706) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17573) (b := 47706) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 17573) (b := 47706) sub' (by decide)
  · exact good_sound (a := 17829) (b := 47706) sub' (by decide)
  · exact sound deg 4 53 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 19621) (b := 45658) sub' (by decide)
  · exact good_sound (a := 21669) (b := 43610) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 17573) (b := 47706) sub' (by decide)
  · exact sound deg 5 85 _ sub' cert_14

private def g_s9 : Graph := extend g_0 9 14

private def g_s10 : Graph := extend g_s9 15 9

private def g_s11 : Graph := extend g_s10 6 1

private def g_s12 : Graph := extend g_s11 5 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 96 (extend g_s12 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 108 (extend g_s12 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 111 (extend g_s12 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 5 112 (extend g_s12 2 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16549) (b := 47706) sub' (by decide)
  · exact good_sound (a := 16551) (b := 47704) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 96 _ sub' cert_15
  · exact good_sound (a := 16549) (b := 47706) sub' (by decide)
  · exact sound deg 4 108 _ sub' cert_16
  · exact good_sound (a := 16549) (b := 47706) sub' (by decide)
  · exact good_sound (a := 16807) (b := 47704) sub' (by decide)
  · exact sound deg 2 111 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact good_sound (a := 18599) (b := 45656) sub' (by decide)
  · exact good_sound (a := 20647) (b := 43608) sub' (by decide)
  · exact sound deg 5 112 _ sub' cert_18
  · exact good_sound (a := 16549) (b := 47706) sub' (by decide)
  · exact good_sound (a := 49317) (b := 14938) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2223) (b := 49728) sub' (by decide)
  · exact good_sound (a := 2094) (b := 49728) sub' (by decide)
  · exact good_sound (a := 2092) (b := 50115) sub' (by decide)
  · exact good_sound (a := 2088) (b := 59351) sub' (by decide)
  · exact good_sound (a := 48) (b := 50115) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2222) (b := 49728) sub' (by decide)
  · exact good_sound (a := 2350) (b := 49728) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 1072) (b := 50115) sub' (by decide)
  · exact good_sound (a := 2080) (b := 63455) sub' (by decide)
  · exact good_sound (a := 4128) (b := 61407) sub' (by decide)
  · exact good_sound (a := 8224) (b := 50115) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34989) (b := 16962) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 5 120 (extend g_s10 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 130 (extend g_s10 6 14) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 2156) (b := 17283) sub' (by decide)
  · exact good_sound (a := 2152) (b := 17283) sub' (by decide)
  · exact good_sound (a := 112) (b := 17283) sub' (by decide)
  · exact good_sound (a := 96) (b := 17283) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2284) (b := 17155) sub' (by decide)
  · exact good_sound (a := 2412) (b := 17027) sub' (by decide)
  · exact sound deg 5 120 _ sub' cert_19
  · exact good_sound (a := 1136) (b := 17283) sub' (by decide)
  · exact good_sound (a := 2144) (b := 17283) sub' (by decide)
  · exact good_sound (a := 4192) (b := 17283) sub' (by decide)
  · exact good_sound (a := 8288) (b := 17283) sub' (by decide)
  · exact sound deg 4 130 _ sub' cert_20
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 133 (extend g_s9 15 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34924) (b := 17283) sub' (by decide)
  · exact good_sound (a := 34920) (b := 17283) sub' (by decide)
  · exact good_sound (a := 32880) (b := 17283) sub' (by decide)
  · exact good_sound (a := 32864) (b := 17283) sub' (by decide)
  · exact good_sound (a := 32864) (b := 17283) sub' (by decide)
  · exact good_sound (a := 35052) (b := 17155) sub' (by decide)
  · exact good_sound (a := 35180) (b := 17027) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 33904) (b := 17283) sub' (by decide)
  · exact good_sound (a := 34912) (b := 17283) sub' (by decide)
  · exact good_sound (a := 36960) (b := 17283) sub' (by decide)
  · exact good_sound (a := 41056) (b := 17283) sub' (by decide)
  · exact sound deg 6 133 _ sub' cert_21
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2285) (b := 514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18605) (b := 41554) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 18605) (b := 33346) sub' (by decide)
  · exact good_sound (a := 2413) (b := 642) sub' (by decide)
  · exact good_sound (a := 2285) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18605) (b := 42578) sub' (by decide)
  · exact good_sound (a := 20653) (b := 43602) sub' (by decide)
  · exact good_sound (a := 18605) (b := 45650) sub' (by decide)
  · exact good_sound (a := 18605) (b := 41538) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2285) (b := 33282) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29714

theorem PEqualNP.Outside.L_lib_29714 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29714.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
