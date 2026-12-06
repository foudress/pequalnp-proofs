import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30109

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [0, 6], [0, 13], [1, 8], [1, 2], [2, 3], [3, 4], [4, 12], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 12 ∧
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
  a.testBit 5 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [162, 1, 162, 0, 0, 162, 48, 162, 162, 102, 0, 125, 126, 127]), (12, [2, 163, 3, 164, 0, 0, 165, 38, 43, 166, 47, 167, 0, 168]), (13, [0, 0, 169, 170, 171, 172, 171, 173, 174, 175, 176, 177, 171, 0]), (8, [178, 0, 0, 179, 180, 178, 181, 178, 0, 182, 183, 184, 4, 185]), (6, [0, 5, 21, 186, 187, 188, 0, 189, 190, 191, 192, 193, 187, 0]), (13, [0, 0, 6, 170, 171, 194, 171, 195, 196, 175, 197, 177, 171, 0]), (7, [198, 0, 7, 199, 200, 198, 201, 0, 0, 202, 203, 204, 11, 205]), (9, [206, 206, 0, 0, 207, 206, 208, 209, 210, 0, 211, 8, 9, 212]), (3, [213, 213, 214, 0, 0, 213, 215, 216, 217, 213, 214, 0, 214, 218]), (11, [219, 219, 220, 219, 0, 219, 10, 221, 222, 219, 223, 0, 0, 224]), (4, [225, 226, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235]), (5, [0, 236, 236, 237, 238, 0, 0, 12, 239, 240, 241, 242, 17, 243]), (0, [0, 0, 13, 244, 245, 246, 247, 0, 248, 249, 250, 251, 252, 253]), (9, [206, 206, 0, 0, 207, 206, 208, 209, 210, 0, 211, 14, 15, 212]), (3, [213, 213, 214, 0, 0, 213, 215, 216, 217, 213, 214, 0, 214, 218]), (11, [219, 219, 254, 219, 0, 219, 16, 221, 222, 219, 255, 0, 0, 256]), (4, [225, 257, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235]), (9, [206, 206, 0, 0, 207, 206, 208, 209, 210, 0, 211, 18, 19, 212]), (3, [213, 213, 214, 0, 0, 213, 215, 216, 217, 213, 214, 0, 214, 218]), (11, [219, 219, 258, 219, 0, 219, 20, 221, 222, 219, 259, 0, 0, 260]), (4, [225, 261, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235]), (7, [198, 0, 22, 199, 200, 198, 201, 0, 0, 202, 203, 204, 27, 205]), (13, [0, 0, 23, 170, 171, 194, 171, 195, 196, 175, 197, 177, 171, 0]), (9, [206, 206, 0, 0, 207, 206, 208, 209, 210, 0, 211, 24, 25, 262]), (3, [213, 213, 214, 0, 0, 213, 215, 216, 217, 213, 214, 0, 214, 263]), (11, [219, 219, 220, 219, 0, 219, 26, 221, 222, 219, 223, 0, 0, 264]), (4, [265, 226, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235]), (13, [0, 0, 28, 170, 171, 194, 171, 195, 196, 175, 197, 177, 171, 0]), (5, [0, 236, 236, 237, 238, 0, 0, 29, 239, 240, 241, 242, 34, 243]), (0, [0, 0, 30, 244, 245, 246, 247, 0, 248, 249, 250, 251, 252, 253]), (9, [206, 206, 0, 0, 207, 206, 208, 209, 210, 0, 211, 31, 32, 262]), (3, [213, 213, 214, 0, 0, 213, 215, 216, 217, 213, 214, 0, 214, 263])]
private def br_1 : List (Nat × List Nat) := [(11, [219, 219, 254, 219, 0, 219, 33, 221, 222, 219, 255, 0, 0, 264]), (4, [265, 257, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235]), (9, [206, 206, 0, 0, 207, 206, 208, 209, 210, 0, 211, 35, 36, 262]), (3, [213, 213, 214, 0, 0, 213, 215, 216, 217, 213, 214, 0, 214, 263]), (11, [219, 219, 258, 219, 0, 219, 37, 221, 222, 219, 259, 0, 0, 264]), (4, [265, 261, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235]), (0, [0, 0, 266, 267, 268, 269, 270, 0, 271, 272, 273, 274, 39, 275]), (5, [0, 276, 276, 277, 278, 0, 0, 252, 279, 280, 281, 282, 40, 283]), (13, [0, 0, 284, 170, 171, 285, 171, 41, 286, 175, 287, 177, 171, 0]), (8, [178, 0, 0, 288, 195, 178, 195, 195, 0, 289, 42, 290, 195, 195]), (2, [291, 291, 0, 0, 292, 291, 293, 294, 294, 295, 0, 296, 294, 297]), (7, [298, 0, 299, 300, 301, 298, 302, 0, 0, 303, 304, 305, 44, 306]), (13, [0, 0, 307, 170, 171, 308, 171, 309, 45, 175, 310, 177, 171, 0]), (8, [178, 0, 0, 311, 196, 178, 196, 195, 0, 312, 46, 313, 196, 196]), (2, [314, 314, 0, 0, 315, 314, 316, 317, 318, 319, 0, 320, 318, 321]), (9, [322, 322, 0, 0, 323, 322, 324, 325, 326, 0, 327, 328, 327, 329]), (12, [49, 163, 68, 330, 0, 0, 165, 81, 97, 331, 101, 332, 0, 168]), (5, [0, 333, 334, 335, 336, 0, 0, 337, 338, 339, 340, 341, 50, 342]), (13, [0, 0, 343, 51, 344, 172, 172, 345, 346, 52, 347, 53, 61, 0]), (9, [348, 348, 0, 0, 349, 348, 350, 351, 352, 0, 353, 354, 355, 350]), (1, [356, 0, 0, 357, 358, 356, 359, 360, 361, 0, 362, 363, 364, 359]), (9, [365, 365, 0, 0, 349, 365, 350, 366, 367, 0, 353, 54, 368, 350]), (1, [369, 0, 0, 55, 358, 369, 359, 370, 371, 0, 362, 58, 372, 359]), (3, [373, 373, 374, 0, 0, 373, 56, 375, 376, 377, 378, 0, 379, 57]), (4, [380, 381, 382, 383, 0, 0, 0, 384, 385, 386, 387, 388, 389, 390]), (4, [380, 391, 392, 393, 0, 0, 0, 394, 395, 396, 397, 398, 399, 400]), (3, [374, 374, 374, 0, 0, 374, 59, 375, 376, 377, 378, 0, 379, 60]), (4, [401, 381, 402, 383, 0, 0, 0, 403, 404, 386, 387, 388, 389, 390]), (4, [401, 391, 405, 393, 0, 0, 0, 406, 407, 396, 397, 398, 399, 400]), (9, [408, 408, 0, 0, 349, 408, 350, 409, 410, 0, 353, 62, 65, 350]), (3, [411, 411, 411, 0, 0, 411, 63, 412, 413, 414, 415, 0, 379, 64]), (4, [401, 381, 402, 383, 0, 0, 0, 403, 404, 386, 387, 388, 389, 416])]
private def br_2 : List (Nat × List Nat) := [(4, [401, 391, 405, 393, 0, 0, 0, 406, 407, 396, 397, 398, 399, 417]), (11, [418, 418, 418, 418, 0, 418, 66, 419, 420, 421, 422, 0, 0, 67]), (4, [423, 261, 227, 383, 0, 0, 0, 424, 425, 426, 232, 427, 428, 429]), (4, [423, 430, 431, 393, 0, 0, 0, 432, 433, 434, 435, 400, 436, 417]), (8, [178, 0, 0, 437, 438, 178, 439, 178, 0, 440, 183, 441, 69, 442]), (4, [443, 444, 70, 383, 0, 0, 0, 445, 446, 447, 77, 427, 448, 449]), (7, [198, 0, 71, 450, 451, 198, 452, 0, 0, 453, 203, 454, 74, 455]), (9, [456, 456, 0, 0, 207, 456, 457, 458, 459, 0, 460, 72, 73, 461]), (3, [462, 462, 214, 0, 0, 462, 402, 463, 464, 462, 214, 0, 214, 405]), (11, [465, 465, 220, 465, 0, 465, 227, 466, 467, 465, 223, 0, 0, 431]), (9, [456, 456, 0, 0, 207, 456, 457, 458, 459, 0, 460, 75, 76, 461]), (3, [462, 462, 214, 0, 0, 462, 402, 463, 464, 462, 214, 0, 214, 405]), (11, [465, 465, 258, 465, 0, 465, 227, 466, 467, 465, 259, 0, 0, 431]), (2, [468, 468, 0, 0, 78, 468, 469, 470, 471, 472, 0, 473, 474, 475]), (11, [476, 476, 476, 476, 0, 476, 232, 477, 478, 479, 79, 0, 0, 435]), (9, [456, 456, 0, 0, 207, 456, 457, 458, 459, 0, 460, 80, 259, 461]), (3, [480, 480, 480, 0, 0, 480, 387, 481, 482, 483, 214, 0, 214, 397]), (0, [0, 0, 266, 484, 485, 269, 270, 0, 271, 486, 273, 487, 82, 275]), (5, [0, 333, 488, 335, 336, 0, 0, 83, 489, 339, 281, 341, 94, 342]), (2, [490, 491, 0, 0, 84, 490, 89, 294, 294, 492, 0, 296, 294, 493]), (9, [494, 494, 0, 0, 495, 494, 496, 497, 498, 0, 499, 85, 87, 500]), (3, [501, 502, 503, 0, 0, 501, 86, 503, 503, 504, 503, 0, 503, 505]), (4, [506, 381, 403, 383, 0, 0, 0, 403, 403, 386, 387, 388, 389, 507]), (11, [258, 508, 258, 258, 0, 258, 88, 258, 258, 509, 259, 0, 0, 510]), (4, [511, 261, 424, 383, 0, 0, 0, 424, 424, 426, 232, 427, 428, 512]), (9, [494, 494, 0, 0, 495, 494, 496, 497, 498, 0, 499, 90, 92, 500]), (3, [501, 502, 503, 0, 0, 501, 91, 503, 503, 504, 503, 0, 503, 505]), (4, [513, 514, 403, 515, 0, 0, 0, 403, 403, 516, 469, 517, 518, 519]), (11, [258, 508, 258, 258, 0, 258, 93, 258, 258, 509, 259, 0, 0, 510]), (4, [513, 514, 424, 515, 0, 0, 0, 424, 424, 516, 469, 517, 518, 519]), (13, [0, 0, 520, 95, 521, 285, 520, 520, 520, 96, 520, 522, 520, 0]), (9, [523, 523, 0, 0, 524, 523, 496, 351, 352, 0, 499, 525, 526, 500])]
private def br_3 : List (Nat × List Nat) := [(1, [527, 0, 0, 528, 529, 527, 530, 360, 361, 0, 531, 532, 533, 534]), (7, [298, 0, 299, 535, 536, 298, 302, 0, 0, 537, 304, 538, 98, 306]), (13, [0, 0, 539, 99, 540, 308, 539, 520, 539, 100, 539, 541, 539, 0]), (9, [542, 542, 0, 0, 543, 542, 544, 545, 352, 0, 546, 547, 548, 549]), (1, [550, 0, 0, 551, 552, 550, 553, 554, 361, 0, 555, 556, 557, 558]), (9, [322, 322, 0, 0, 323, 322, 324, 325, 326, 0, 559, 560, 559, 329]), (1, [103, 0, 0, 561, 562, 105, 562, 106, 113, 0, 123, 563, 562, 562]), (12, [104, 163, 564, 565, 0, 0, 165, 566, 567, 564, 564, 568, 0, 168]), (13, [0, 0, 356, 569, 570, 172, 570, 527, 550, 356, 356, 369, 570, 0]), (12, [571, 163, 564, 565, 0, 0, 165, 566, 567, 564, 564, 568, 0, 168]), (12, [107, 163, 572, 573, 0, 0, 165, 108, 574, 572, 572, 575, 0, 168]), (13, [0, 0, 360, 576, 577, 172, 577, 173, 554, 360, 360, 370, 577, 0]), (0, [0, 0, 578, 267, 268, 269, 270, 0, 579, 580, 273, 274, 109, 275]), (5, [0, 581, 582, 277, 278, 0, 0, 581, 583, 584, 281, 282, 110, 585]), (13, [0, 0, 360, 576, 577, 285, 577, 111, 554, 360, 360, 370, 577, 0]), (8, [178, 0, 0, 586, 587, 178, 588, 589, 0, 590, 112, 591, 589, 592]), (2, [593, 593, 0, 0, 594, 593, 595, 294, 294, 295, 0, 296, 294, 596]), (12, [114, 163, 597, 598, 0, 0, 165, 115, 119, 597, 597, 599, 0, 168]), (13, [0, 0, 361, 600, 601, 172, 601, 173, 174, 361, 361, 371, 601, 0]), (0, [0, 0, 578, 267, 268, 269, 270, 0, 271, 580, 273, 274, 116, 275]), (5, [0, 602, 582, 277, 278, 0, 0, 583, 602, 584, 281, 282, 117, 603]), (13, [0, 0, 361, 600, 601, 285, 601, 118, 286, 361, 361, 371, 601, 0]), (7, [298, 0, 604, 605, 606, 298, 606, 0, 0, 604, 604, 607, 606, 606]), (7, [298, 0, 608, 300, 301, 298, 302, 0, 0, 609, 304, 305, 120, 306]), (13, [0, 0, 361, 600, 601, 308, 601, 606, 121, 361, 361, 371, 601, 0]), (8, [178, 0, 0, 610, 611, 178, 612, 589, 0, 613, 122, 614, 615, 616]), (2, [617, 617, 0, 0, 618, 617, 619, 620, 318, 319, 0, 320, 318, 621]), (12, [622, 163, 623, 330, 0, 0, 165, 531, 555, 331, 124, 332, 0, 168]), (9, [322, 322, 0, 0, 323, 322, 324, 325, 326, 0, 624, 625, 624, 329]), (12, [626, 163, 627, 330, 0, 0, 165, 628, 629, 331, 630, 332, 0, 168]), (12, [631, 163, 632, 330, 0, 0, 165, 633, 634, 331, 635, 332, 0, 168]), (12, [128, 163, 129, 330, 0, 0, 165, 144, 150, 331, 161, 332, 0, 168])]
private def br_4 : List (Nat × List Nat) := [(6, [0, 636, 637, 638, 639, 640, 0, 641, 642, 643, 644, 645, 639, 0]), (8, [178, 0, 0, 646, 647, 178, 648, 178, 0, 649, 183, 650, 130, 442]), (6, [0, 636, 131, 638, 639, 640, 0, 651, 652, 643, 192, 645, 639, 0]), (7, [198, 0, 132, 653, 654, 198, 655, 0, 0, 656, 203, 657, 138, 658]), (5, [0, 243, 243, 659, 660, 0, 0, 133, 661, 662, 241, 663, 134, 243]), (0, [0, 0, 664, 665, 666, 246, 667, 0, 668, 669, 250, 670, 671, 672]), (9, [673, 673, 0, 0, 207, 673, 208, 674, 675, 0, 460, 135, 136, 262]), (3, [676, 676, 214, 0, 0, 676, 677, 678, 679, 676, 214, 0, 214, 263]), (11, [680, 680, 220, 680, 0, 680, 137, 681, 682, 680, 223, 0, 0, 264]), (4, [265, 226, 227, 683, 0, 0, 0, 684, 685, 426, 232, 686, 428, 687]), (5, [0, 243, 243, 659, 660, 0, 0, 139, 688, 662, 241, 663, 140, 243]), (0, [0, 0, 664, 665, 666, 246, 667, 0, 668, 669, 250, 670, 671, 672]), (9, [673, 673, 0, 0, 207, 673, 208, 674, 675, 0, 460, 141, 142, 262]), (3, [676, 676, 214, 0, 0, 676, 677, 678, 679, 676, 214, 0, 214, 263]), (11, [680, 680, 258, 680, 0, 680, 143, 681, 682, 680, 259, 0, 0, 264]), (4, [265, 261, 227, 683, 0, 0, 0, 684, 685, 426, 232, 686, 428, 512]), (0, [0, 0, 266, 689, 690, 269, 691, 0, 271, 692, 273, 693, 145, 275]), (5, [0, 283, 488, 659, 660, 0, 0, 671, 694, 695, 281, 663, 146, 283]), (6, [0, 636, 696, 638, 639, 640, 0, 147, 697, 643, 698, 645, 639, 0]), (8, [178, 0, 0, 586, 651, 178, 699, 589, 0, 590, 148, 591, 589, 149]), (2, [700, 700, 0, 0, 292, 700, 293, 294, 294, 701, 0, 296, 294, 702]), (13, [0, 0, 703, 704, 521, 285, 588, 592, 592, 705, 706, 707, 592, 0]), (7, [298, 0, 299, 708, 709, 298, 710, 0, 0, 711, 304, 712, 151, 306]), (6, [0, 636, 713, 638, 639, 640, 0, 714, 152, 643, 715, 645, 639, 0]), (0, [0, 0, 716, 717, 718, 719, 720, 0, 153, 721, 722, 723, 157, 724]), (5, [0, 725, 726, 659, 660, 0, 0, 727, 688, 728, 729, 663, 154, 725]), (8, [730, 0, 0, 610, 652, 730, 731, 589, 0, 613, 155, 614, 615, 156]), (2, [732, 732, 0, 0, 315, 732, 316, 733, 318, 734, 0, 320, 318, 735]), (13, [0, 0, 736, 737, 540, 308, 612, 592, 616, 738, 739, 740, 616, 0]), (5, [0, 725, 726, 659, 660, 0, 0, 671, 688, 728, 729, 663, 158, 725]), (8, [178, 0, 0, 610, 652, 178, 731, 589, 0, 613, 159, 614, 615, 160]), (2, [732, 732, 0, 0, 315, 732, 316, 733, 318, 734, 0, 320, 318, 735])]
private def br_5 : List (Nat × List Nat) := [(13, [0, 0, 736, 737, 540, 308, 612, 592, 616, 738, 739, 740, 616, 0]), (9, [322, 322, 0, 0, 323, 322, 324, 325, 326, 0, 741, 742, 741, 329])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(1445, 14938), (1461, 6666), (1063, 6152), (1461, 14922), (1063, 6664), (1063, 6144), (1461, 14858), (9332, 7051), (1063, 14424), (1063, 12368), (8288, 8079), (9716, 6667), (9588, 6795), (1063, 14936), (9328, 7055), (1063, 14416), (417, 15966), (441, 5638), (433, 7694), (481, 7694), (953, 5126), (1457, 6156), (2481, 5638), (8609, 7694), (1063, 6232), (1063, 4176), (96, 7694), (1063, 4560), (1063, 4432), (1063, 6744), (1136, 6156), (1063, 6224)]
private def lf_1 : List (Nat × Nat) := [(8288, 7694), (1063, 12752), (1063, 12624), (9328, 6156), (161, 15966), (185, 5638), (177, 7694), (225, 7694), (697, 5126), (1201, 6156), (2225, 5638), (8353, 7774), (547, 15452), (563, 7180), (611, 7180), (675, 15452), (803, 15452), (1571, 14428), (8739, 7180), (555, 13396), (2611, 5132), (2611, 13388), (683, 13396), (811, 13396), (2611, 13324), (2603, 13396), (2221, 12882), (2731, 13396), (2859, 13396), (3245, 12882), (10413, 4690), (1126, 4497)]
private def lf_2 : List (Nat × Nat) := [(2285, 4626), (2667, 5140), (1063, 6168), (1063, 4496), (1063, 4368), (1063, 6680), (2159, 5136), (1063, 6160), (1063, 4112), (2667, 13332), (1062, 12753), (56, 5638), (48, 7694), (1318, 12497), (1574, 12753), (1072, 6156), (2096, 5638), (9254, 4561), (57, 5638), (49, 7694), (33, 15966), (97, 7694), (1190, 12625), (569, 5126), (1073, 6156), (2097, 5638), (1190, 12369), (8225, 7774), (2093, 12882), (3117, 12882), (10285, 4690), (2157, 4626)]
private def lf_3 : List (Nat × Nat) := [(2477, 12882), (3501, 12882), (10669, 4690), (2541, 4626), (8739, 7260), (8747, 5204), (10795, 5204), (2156, 5011), (1077, 7050), (57, 6022), (49, 8078), (33, 16350), (97, 8078), (1333, 6794), (569, 5510), (1073, 7054), (2097, 6022), (8225, 8078), (1062, 12369), (56, 6022), (48, 8078), (1318, 12369), (1574, 12369), (1072, 7054), (2096, 6022), (9254, 4177), (9332, 7050), (8288, 8078), (9588, 6794), (9328, 7054), (1063, 14808), (1063, 15320)]
private def lf_4 : List (Nat × Nat) := [(1063, 14800), (39, 15832), (55, 7560), (103, 7560), (571, 4484), (551, 15832), (571, 6532), (8231, 7560), (161, 16222), (1205, 6922), (185, 5894), (177, 7950), (225, 7950), (697, 5382), (1201, 6926), (2225, 5894), (8353, 7950), (9332, 6922), (8288, 7950), (1063, 12496), (9328, 6926), (1063, 14680), (1063, 15192), (1063, 14672), (39, 15704), (55, 7432), (103, 7432), (167, 15704), (571, 4356), (551, 15704), (571, 6404), (8231, 7432)]
private def lf_5 : List (Nat × Nat) := [(547, 7176), (563, 7176), (611, 7176), (675, 7176), (803, 7176), (445, 5634), (445, 7682), (8739, 7176), (1079, 6152), (1079, 6664), (63, 6144), (570, 13765), (1076, 7051), (56, 14279), (48, 16335), (1460, 6667), (1332, 6795), (568, 13767), (1072, 7055), (2096, 14279), (8762, 5573), (9316, 7051), (8304, 8079), (9700, 6667), (9572, 6795), (9312, 7055), (547, 14424), (8818, 7565), (8802, 7565), (675, 14424), (803, 14424), (9826, 6541)]
private def lf_6 : List (Nat × Nat) := [(8312, 7043), (8312, 4995), (35, 15964), (9828, 6539), (8306, 7565), (8290, 7565), (163, 15964), (291, 15964), (9314, 6541), (9828, 6531), (9828, 4483), (547, 14416), (675, 14416), (803, 14416), (10352, 4995), (35, 14416), (163, 14416), (291, 14416), (10352, 4483), (43, 14416), (47, 14416), (175, 14416), (303, 14416), (559, 14416), (1071, 14416), (10866, 5517), (8298, 5525), (493, 6674), (107, 5140), (1127, 6168), (107, 5524), (107, 5396)]
private def lf_7 : List (Nat × Nat) := [(111, 6672), (111, 5136), (111, 6160), (111, 4112), (111, 14352), (8621, 6674), (8235, 5140), (1127, 14360), (8235, 5524), (8235, 5396), (8239, 6672), (8239, 5136), (8239, 6160), (8239, 4112), (1127, 14352), (8810, 5525), (619, 5140), (619, 5524), (619, 5396), (8747, 5140), (8747, 5524), (8747, 5396), (547, 12368), (675, 12368), (803, 12368), (47, 12368), (175, 12368), (303, 12368), (559, 12368), (1071, 12368), (111, 12304), (1127, 12304)]
private def lf_8 : List (Nat × Nat) := [(2095, 12368), (2223, 12368), (2351, 12368), (2607, 12368), (3119, 12368), (10858, 5525), (2667, 5524), (2667, 5396), (2159, 4624), (1127, 6160), (2159, 4112), (2159, 12304), (10669, 4626), (10795, 5140), (10795, 5524), (10795, 5396), (10287, 4624), (10287, 5136), (10287, 4112), (441, 13894), (433, 15950), (481, 7180), (953, 13382), (2481, 13894), (8609, 7180), (9318, 4497), (1509, 6682), (1127, 4496), (1127, 4368), (1127, 6680), (1127, 4112), (1509, 14874)]
private def lf_9 : List (Nat × Nat) := [(185, 13894), (177, 15950), (225, 7196), (697, 13382), (2225, 13894), (8353, 7196), (547, 7196), (611, 7196), (675, 7196), (803, 7196), (1587, 6156), (8739, 7196), (555, 5140), (683, 5140), (811, 5140), (2603, 5140), (2731, 5140), (2859, 5140), (39, 7192), (103, 7192), (167, 7192), (295, 7192), (551, 7192), (571, 6148), (571, 4100), (8231, 7192), (2095, 5136), (2223, 5136), (2351, 5136), (2607, 5136), (47, 5136), (175, 5136)]
private def lf_10 : List (Nat × Nat) := [(303, 5136), (559, 5136), (57, 14278), (49, 16334), (569, 13766), (2097, 14278), (1076, 7050), (1332, 6794), (421, 14938), (166, 12369), (678, 12369), (8358, 4177), (547, 7564), (563, 7564), (611, 7564), (674, 12369), (930, 12369), (1587, 6540), (8739, 7564), (429, 14930), (174, 12369), (2611, 5516), (686, 12369), (8366, 4177), (8302, 4113), (493, 14866), (2222, 12369), (2734, 12369), (10414, 4177), (9318, 4113), (2541, 12818), (8294, 4113)]
private def lf_11 : List (Nat × Nat) := [(485, 6682), (103, 6168), (103, 6680), (103, 6160), (103, 4112), (485, 14874), (571, 13764), (8304, 8078), (571, 15812), (547, 15836), (563, 15820), (8312, 7042), (8312, 4994), (35, 16348), (59, 14276), (51, 16332), (99, 7564), (1075, 6540), (2099, 14276), (9828, 4482), (8227, 7564), (185, 14150), (177, 16206), (697, 13638), (2225, 14150), (571, 13636), (8304, 7950), (571, 15684), (547, 15708), (563, 15692), (611, 7436), (675, 15708)]
private def lf_12 : List (Nat × Nat) := [(1587, 6412), (8312, 6914), (8312, 4866), (8739, 7436), (35, 16220), (59, 14148), (51, 16204), (99, 7436), (163, 16220), (1075, 6412), (2099, 14148), (9828, 4354), (8227, 7436), (445, 13890), (445, 15938), (1957, 14426), (1957, 12370), (1957, 14418), (35, 7692), (35, 6152), (35, 8076), (35, 7948), (35, 6144), (35, 14424), (35, 12368), (8290, 8077), (163, 7692), (163, 6152), (163, 7948), (163, 6144), (163, 14424), (163, 12368)]
private def lf_13 : List (Nat × Nat) := [(61, 4482), (317, 4226), (1573, 12754), (162, 12369), (60, 4482), (418, 12369), (1572, 12755), (8354, 4177), (1079, 6536), (1575, 12752), (63, 12736), (63, 4480), (1079, 7048), (63, 6528), (63, 12672), (39, 16344), (55, 8072), (103, 8072), (8231, 8072), (291, 7692), (291, 6152), (291, 6144), (291, 14424), (291, 12368), (290, 12369), (8482, 4177), (291, 16092), (291, 14552), (291, 12496), (291, 14544), (189, 4354), (1701, 12626)]
private def lf_14 : List (Nat × Nat) := [(1079, 6408), (1575, 12624), (63, 12608), (1079, 6920), (63, 6400), (63, 4352), (63, 12544), (39, 16216), (55, 7944), (103, 7944), (167, 16216), (8231, 7944), (9330, 6541), (1075, 6156), (63, 5632), (63, 7680), (8826, 7557), (571, 7172), (571, 7556), (571, 7428), (63, 7168), (8826, 5509), (571, 5124), (571, 5508), (571, 5380), (63, 5120), (9637, 6746), (1140, 7051), (9255, 6232), (9255, 4176), (96, 16271), (1524, 6667)]
private def lf_15 : List (Nat × Nat) := [(1396, 6795), (9255, 6744), (1136, 7055), (9255, 6224), (441, 13830), (433, 15886), (481, 15886), (953, 13318), (2481, 13830), (9255, 4560), (9255, 4432), (185, 13830), (177, 15886), (225, 15886), (697, 13318), (2225, 13830), (8353, 7260), (56, 14215), (48, 16271), (826, 13445), (9766, 4561), (2096, 14215), (698, 13317), (57, 13830), (49, 15886), (97, 15886), (9382, 4433), (569, 13318), (2097, 13830), (9382, 4177), (8225, 7260), (547, 7260)]
private def lf_16 : List (Nat × Nat) := [(675, 7260), (803, 7260), (555, 5204), (2611, 5196), (683, 5204), (811, 5204), (2603, 5204), (2731, 5204), (2859, 5204), (9255, 6168), (2159, 4496), (2159, 4368), (9255, 6160), (2285, 12818), (9510, 4305), (57, 14214), (49, 16270), (97, 16270), (569, 13702), (2097, 14214), (9510, 4177), (9766, 4177), (1140, 7050), (1396, 6794), (1136, 7054), (63, 4544), (39, 7640), (551, 7640), (8231, 7640), (571, 13700), (1079, 14728), (1079, 15240)]
private def lf_17 : List (Nat × Nat) := [(63, 13696), (63, 14720), (185, 14086), (177, 16142), (225, 16142), (697, 13574), (2225, 14086), (1140, 6922), (9255, 4304), (1136, 6926), (1077, 6922), (57, 14086), (49, 16142), (33, 16222), (97, 16142), (569, 13574), (1073, 6926), (2097, 14086), (8225, 8030), (9254, 4305), (1076, 6922), (698, 13573), (9766, 4305), (1072, 6926), (289, 15966), (63, 4416), (39, 7512), (167, 7512), (551, 7512), (8231, 7512), (571, 13572), (1079, 14600)]
private def lf_18 : List (Nat × Nat) := [(1079, 15112), (63, 13568), (63, 14592), (445, 13826), (445, 15874)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17, lf_18]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 162 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 162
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

private def g_s1 : Graph := extend g_0 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 12 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 12 2

private def g_s3 : Graph := extend g_s2 8 12

private def g_s4 : Graph := extend g_s3 6 1

private def g_s5 : Graph := extend g_s4 13 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 7 (extend g_s5 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 11 (extend g_s5 7 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 161) (b := 15966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 7 _ sub' cert_1
  · exact good_sound (a := 185) (b := 5638) sub' (by decide)
  · exact good_sound (a := 177) (b := 7694) sub' (by decide)
  · exact good_sound (a := 161) (b := 15966) sub' (by decide)
  · exact good_sound (a := 225) (b := 7694) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 697) (b := 5126) sub' (by decide)
  · exact good_sound (a := 1201) (b := 6156) sub' (by decide)
  · exact good_sound (a := 2225) (b := 5638) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_2
  · exact good_sound (a := 8353) (b := 7774) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 1063) (b := 14424) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12368) sub' (by decide)
  · exact good_sound (a := 8288) (b := 7694) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12368) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12752) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12624) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14936) sub' (by decide)
  · exact good_sound (a := 9328) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14416) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12368) sub' (by decide)
  · exact absurd rfl hne

private def g_s6 : Graph := extend g_s3 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 22 (extend g_s6 7 2) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 7 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 28 (extend g_s7 13 2) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_4
  · exact good_sound (a := 1063) (b := 14424) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12368) sub' (by decide)
  · exact good_sound (a := 8288) (b := 7694) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12368) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12752) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12624) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14936) sub' (by decide)
  · exact good_sound (a := 9328) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14416) sub' (by decide)
  · exact good_sound (a := 1063) (b := 12368) sub' (by decide)
  · exact absurd rfl hne

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 161) (b := 15966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 22 _ sub' cert_3
  · exact good_sound (a := 185) (b := 5638) sub' (by decide)
  · exact good_sound (a := 177) (b := 7694) sub' (by decide)
  · exact good_sound (a := 161) (b := 15966) sub' (by decide)
  · exact good_sound (a := 225) (b := 7694) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 697) (b := 5126) sub' (by decide)
  · exact good_sound (a := 1201) (b := 6156) sub' (by decide)
  · exact good_sound (a := 2225) (b := 5638) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8353) (b := 7774) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 1063) (b := 6232) sub' (by decide)
  · exact good_sound (a := 1063) (b := 4176) sub' (by decide)
  · exact good_sound (a := 96) (b := 7694) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1063) (b := 4560) sub' (by decide)
  · exact good_sound (a := 1063) (b := 4432) sub' (by decide)
  · exact good_sound (a := 1063) (b := 6744) sub' (by decide)
  · exact good_sound (a := 1136) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1063) (b := 6224) sub' (by decide)
  · exact good_sound (a := 1063) (b := 4176) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 441) (b := 5638) sub' (by decide)
  · exact good_sound (a := 433) (b := 7694) sub' (by decide)
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact good_sound (a := 481) (b := 7694) sub' (by decide)
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 953) (b := 5126) sub' (by decide)
  · exact good_sound (a := 1457) (b := 6156) sub' (by decide)
  · exact good_sound (a := 2481) (b := 5638) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 8609) (b := 7694) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 38 (extend g_s1 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 43 (extend g_s1 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 47 (extend g_s1 12 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 1461) (b := 6666) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1063) (b := 6152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1461) (b := 14922) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_5
  · exact sound deg 5 43 _ sub' cert_6
  · exact good_sound (a := 1063) (b := 6664) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_7
  · exact good_sound (a := 1063) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1461) (b := 14858) sub' (by decide)

private def g_s8 : Graph := extend g_0 10 6

private def g_s9 : Graph := extend g_s8 12 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 50 (extend g_s9 5 12) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 570) (b := 13765) sub' (by decide)
  · exact good_sound (a := 1076) (b := 7051) sub' (by decide)
  · exact good_sound (a := 56) (b := 14279) sub' (by decide)
  · exact good_sound (a := 48) (b := 16335) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1460) (b := 6667) sub' (by decide)
  · exact good_sound (a := 1332) (b := 6795) sub' (by decide)
  · exact good_sound (a := 568) (b := 13767) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7055) sub' (by decide)
  · exact good_sound (a := 2096) (b := 14279) sub' (by decide)
  · exact sound deg 6 50 _ sub' cert_8
  · exact good_sound (a := 8762) (b := 5573) sub' (by decide)

private def g_s10 : Graph := extend g_s8 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 69 (extend g_s10 8 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 441) (b := 13894) sub' (by decide)
  · exact good_sound (a := 433) (b := 15950) sub' (by decide)
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact good_sound (a := 481) (b := 7180) sub' (by decide)
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 953) (b := 13382) sub' (by decide)
  · exact good_sound (a := 1457) (b := 6156) sub' (by decide)
  · exact good_sound (a := 2481) (b := 13894) sub' (by decide)
  · exact sound deg 6 69 _ sub' cert_9
  · exact good_sound (a := 8609) (b := 7180) sub' (by decide)

private def g_s11 : Graph := extend g_s8 12 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 82 (extend g_s11 0 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1077) (b := 7050) sub' (by decide)
  · exact good_sound (a := 57) (b := 14278) sub' (by decide)
  · exact good_sound (a := 49) (b := 16334) sub' (by decide)
  · exact good_sound (a := 33) (b := 16350) sub' (by decide)
  · exact good_sound (a := 97) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1333) (b := 6794) sub' (by decide)
  · exact good_sound (a := 569) (b := 13766) sub' (by decide)
  · exact good_sound (a := 1073) (b := 7054) sub' (by decide)
  · exact good_sound (a := 2097) (b := 14278) sub' (by decide)
  · exact sound deg 6 82 _ sub' cert_10
  · exact good_sound (a := 8225) (b := 8078) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 97 (extend g_s8 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 101 (extend g_s8 12 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact good_sound (a := 1461) (b := 6666) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 1079) (b := 6152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1461) (b := 14922) sub' (by decide)
  · exact node_11 deg sub'
  · exact sound deg 4 97 _ sub' cert_11
  · exact good_sound (a := 1079) (b := 6664) sub' (by decide)
  · exact sound deg 2 101 _ sub' cert_12
  · exact good_sound (a := 63) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1461) (b := 14858) sub' (by decide)

private def g_s12 : Graph := extend g_0 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 103 (extend g_s12 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 105 (extend g_s12 1 5) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 1 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 107 (extend g_s13 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 108 (extend g_s13 12 7) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 107 _ sub' cert_15
  · exact good_sound (a := 1461) (b := 6666) sub' (by decide)
  · exact good_sound (a := 163) (b := 7692) sub' (by decide)
  · exact good_sound (a := 163) (b := 6152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1461) (b := 14922) sub' (by decide)
  · exact sound deg 6 108 _ sub' cert_16
  · exact good_sound (a := 163) (b := 7948) sub' (by decide)
  · exact good_sound (a := 163) (b := 7692) sub' (by decide)
  · exact good_sound (a := 163) (b := 7692) sub' (by decide)
  · exact good_sound (a := 163) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1461) (b := 14858) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 113 (extend g_s12 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 123 (extend g_s12 1 10) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 103 _ sub' cert_13
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1957) (b := 14426) sub' (by decide)
  · exact good_sound (a := 1957) (b := 12370) sub' (by decide)
  · exact sound deg 2 105 _ sub' cert_14
  · exact good_sound (a := 1957) (b := 12370) sub' (by decide)
  · exact node_13 deg sub'
  · exact sound deg 6 113 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact sound deg 3 123 _ sub' cert_18
  · exact good_sound (a := 1957) (b := 14418) sub' (by decide)
  · exact good_sound (a := 1957) (b := 12370) sub' (by decide)
  · exact good_sound (a := 1957) (b := 12370) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 125 (extend g_0 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 126 (extend g_0 10 12) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_0 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 128 (extend g_s14 12 0) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 12 2

private def g_s16 : Graph := extend g_s15 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 6 131 (extend g_s16 6 2) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9637) (b := 6746) sub' (by decide)
  · exact sound deg 6 131 _ sub' cert_22
  · exact good_sound (a := 9255) (b := 6232) sub' (by decide)
  · exact good_sound (a := 9255) (b := 4176) sub' (by decide)
  · exact good_sound (a := 96) (b := 16271) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9255) (b := 4560) sub' (by decide)
  · exact good_sound (a := 9255) (b := 4432) sub' (by decide)
  · exact good_sound (a := 9255) (b := 6744) sub' (by decide)
  · exact good_sound (a := 1136) (b := 6156) sub' (by decide)
  · exact good_sound (a := 9255) (b := 6224) sub' (by decide)
  · exact good_sound (a := 9255) (b := 4176) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 441) (b := 13830) sub' (by decide)
  · exact good_sound (a := 433) (b := 15886) sub' (by decide)
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact good_sound (a := 481) (b := 15886) sub' (by decide)
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 953) (b := 13318) sub' (by decide)
  · exact good_sound (a := 1457) (b := 6156) sub' (by decide)
  · exact good_sound (a := 2481) (b := 13830) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 8609) (b := 7180) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 144 (extend g_s14 12 7) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s14 12 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 151 (extend g_s17 7 12) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 161) (b := 16222) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1205) (b := 6922) sub' (by decide)
  · exact good_sound (a := 185) (b := 14086) sub' (by decide)
  · exact good_sound (a := 177) (b := 16142) sub' (by decide)
  · exact good_sound (a := 161) (b := 16222) sub' (by decide)
  · exact good_sound (a := 225) (b := 16142) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 697) (b := 13574) sub' (by decide)
  · exact good_sound (a := 1201) (b := 6926) sub' (by decide)
  · exact good_sound (a := 2225) (b := 14086) sub' (by decide)
  · exact sound deg 6 151 _ sub' cert_24
  · exact good_sound (a := 8353) (b := 7950) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 161 (extend g_s14 12 10) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 128 _ sub' cert_21
  · exact good_sound (a := 1461) (b := 6666) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 1079) (b := 6152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1461) (b := 14922) sub' (by decide)
  · exact sound deg 6 144 _ sub' cert_23
  · exact node_17 deg sub'
  · exact good_sound (a := 1079) (b := 6664) sub' (by decide)
  · exact sound deg 2 161 _ sub' cert_25
  · exact good_sound (a := 63) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1461) (b := 14858) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1445) (b := 14938) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1445) (b := 14938) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1445) (b := 14938) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 1445) (b := 14938) sub' (by decide)
  · exact good_sound (a := 1445) (b := 14938) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 125 _ sub' cert_19
  · exact sound deg 2 126 _ sub' cert_20
  · exact node_14 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30109

theorem PEqualNP.Outside.L_lib_30109 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [0, 6], [0, 13], [1, 8], [1, 2], [2, 3], [3, 4], [4, 12], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30109.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
