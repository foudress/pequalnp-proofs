import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29727

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 10], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [5, 6], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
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
  a.testBit 4 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [154, 0, 0, 155, 1, 156, 47, 157, 158, 0, 159, 160, 87, 161, 107, 116]), (11, [2, 162, 3, 162, 0, 0, 163, 10, 32, 162, 162, 0, 164, 46, 165, 166]), (13, [0, 167, 168, 167, 169, 169, 0, 170, 171, 167, 167, 167, 172, 0, 173, 174]), (1, [175, 0, 0, 0, 175, 175, 175, 176, 4, 177, 8, 9, 178, 179, 180, 181]), (7, [182, 0, 183, 184, 182, 182, 182, 0, 0, 5, 185, 186, 187, 188, 189, 190]), (15, [0, 0, 191, 192, 193, 193, 193, 194, 195, 6, 196, 197, 198, 199, 193, 0]), (2, [200, 7, 0, 0, 0, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211]), (8, [212, 212, 0, 213, 212, 212, 212, 214, 0, 0, 215, 216, 217, 218, 219, 220]), (3, [221, 222, 223, 0, 0, 224, 225, 226, 227, 223, 0, 228, 229, 230, 231, 232]), (10, [233, 234, 235, 235, 0, 236, 237, 238, 239, 235, 0, 0, 240, 241, 242, 243]), (13, [0, 167, 244, 167, 245, 245, 0, 11, 246, 167, 167, 167, 247, 0, 173, 174]), (5, [12, 248, 249, 248, 250, 0, 0, 22, 251, 248, 248, 248, 252, 0, 253, 254]), (0, [0, 0, 255, 13, 256, 256, 257, 0, 258, 14, 20, 21, 259, 260, 261, 262]), (1, [263, 0, 0, 0, 263, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273]), (2, [200, 15, 0, 0, 0, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284]), (8, [285, 16, 0, 286, 285, 285, 287, 285, 0, 0, 288, 289, 290, 291, 292, 293]), (15, [0, 0, 294, 295, 296, 296, 296, 194, 297, 17, 298, 299, 300, 301, 296, 0]), (1, [263, 0, 0, 0, 263, 263, 302, 303, 304, 305, 18, 19, 306, 307, 308, 309]), (3, [221, 310, 311, 0, 0, 312, 313, 314, 315, 311, 0, 316, 317, 318, 319, 320]), (10, [233, 321, 322, 322, 0, 323, 324, 325, 326, 322, 0, 0, 327, 328, 329, 330]), (2, [331, 332, 0, 0, 0, 333, 334, 335, 336, 332, 279, 337, 338, 339, 340, 341]), (2, [342, 343, 0, 0, 0, 344, 345, 346, 347, 343, 279, 280, 348, 349, 350, 351]), (0, [0, 0, 352, 23, 257, 257, 257, 0, 353, 24, 30, 31, 354, 355, 356, 357]), (1, [302, 0, 0, 0, 302, 302, 302, 358, 359, 360, 361, 362, 363, 364, 365, 366]), (2, [200, 25, 0, 0, 0, 274, 367, 203, 204, 205, 368, 369, 370, 371, 372, 373]), (8, [287, 26, 0, 213, 287, 287, 287, 287, 0, 0, 215, 216, 374, 375, 376, 377]), (15, [0, 0, 294, 295, 296, 296, 296, 194, 297, 27, 298, 299, 300, 301, 296, 0]), (1, [302, 0, 0, 0, 302, 302, 302, 303, 304, 177, 28, 29, 363, 378, 379, 380]), (3, [221, 222, 223, 0, 0, 312, 381, 226, 227, 223, 0, 382, 383, 384, 385, 386]), (10, [233, 234, 235, 235, 0, 323, 387, 238, 239, 235, 0, 0, 388, 389, 390, 391]), (2, [331, 392, 0, 0, 0, 333, 393, 394, 395, 392, 368, 396, 397, 398, 399, 400]), (2, [342, 401, 0, 0, 0, 344, 402, 403, 404, 401, 368, 369, 405, 406, 407, 408])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 167, 409, 167, 410, 410, 0, 33, 39, 167, 167, 167, 411, 0, 173, 174]), (1, [412, 0, 0, 0, 412, 412, 412, 413, 34, 177, 37, 38, 414, 415, 416, 417]), (0, [0, 0, 418, 359, 419, 419, 419, 0, 420, 35, 421, 422, 423, 424, 425, 426]), (2, [200, 36, 0, 0, 0, 274, 275, 203, 204, 205, 427, 428, 281, 371, 283, 284]), (8, [287, 304, 0, 213, 287, 287, 287, 287, 0, 0, 215, 216, 374, 375, 376, 377]), (3, [221, 222, 223, 0, 0, 312, 225, 226, 227, 223, 0, 429, 229, 384, 231, 232]), (10, [233, 234, 235, 235, 0, 323, 237, 238, 239, 235, 0, 0, 240, 389, 242, 243]), (1, [412, 0, 0, 0, 412, 412, 412, 413, 40, 177, 44, 45, 414, 415, 416, 417]), (7, [182, 0, 430, 184, 182, 182, 182, 0, 0, 41, 185, 186, 187, 188, 189, 190]), (15, [0, 0, 431, 192, 193, 193, 193, 194, 195, 42, 196, 197, 198, 199, 193, 0]), (2, [200, 43, 0, 0, 0, 432, 202, 203, 204, 205, 427, 428, 208, 433, 210, 211]), (8, [287, 434, 0, 213, 287, 287, 287, 287, 0, 0, 215, 216, 374, 375, 376, 377]), (3, [221, 222, 223, 0, 0, 435, 225, 226, 227, 223, 0, 429, 229, 436, 231, 232]), (10, [233, 234, 235, 235, 0, 437, 237, 238, 239, 235, 0, 0, 240, 438, 242, 243]), (5, [439, 248, 440, 248, 441, 0, 0, 442, 443, 248, 248, 248, 444, 0, 253, 254]), (12, [445, 446, 447, 448, 449, 0, 0, 450, 451, 48, 452, 453, 0, 454, 455, 456]), (13, [0, 457, 458, 459, 460, 460, 0, 49, 60, 167, 461, 462, 463, 0, 464, 465]), (4, [466, 467, 468, 469, 0, 0, 50, 470, 471, 55, 472, 473, 0, 474, 475, 476]), (2, [200, 51, 0, 0, 0, 477, 52, 203, 204, 205, 478, 479, 480, 371, 53, 54]), (0, [0, 0, 481, 482, 483, 483, 483, 0, 484, 485, 392, 401, 486, 487, 488, 489]), (0, [0, 0, 275, 490, 491, 491, 485, 0, 484, 485, 393, 402, 492, 491, 485, 485]), (0, [0, 0, 275, 493, 494, 494, 494, 0, 484, 485, 399, 407, 495, 496, 485, 485]), (0, [0, 0, 275, 497, 498, 498, 498, 0, 484, 485, 400, 408, 499, 500, 501, 485]), (2, [200, 56, 0, 0, 0, 274, 57, 203, 204, 205, 502, 503, 480, 371, 58, 59]), (0, [0, 0, 504, 482, 483, 483, 483, 0, 484, 485, 392, 401, 486, 487, 488, 489]), (0, [0, 0, 275, 490, 491, 491, 485, 0, 484, 485, 393, 402, 492, 491, 485, 485]), (0, [0, 0, 275, 493, 494, 494, 494, 0, 484, 485, 399, 407, 495, 496, 485, 485]), (0, [0, 0, 275, 497, 498, 498, 498, 0, 484, 485, 400, 408, 499, 500, 501, 485]), (4, [466, 467, 468, 469, 0, 0, 61, 470, 471, 68, 472, 473, 0, 474, 475, 476]), (11, [505, 162, 62, 162, 0, 0, 163, 505, 66, 162, 162, 0, 506, 67, 165, 166]), (1, [175, 0, 0, 0, 175, 175, 175, 176, 63, 177, 64, 65, 178, 179, 180, 181]), (7, [182, 0, 183, 184, 182, 182, 182, 0, 0, 507, 185, 186, 187, 188, 189, 190])]
private def br_2 : List (Nat × List Nat) := [(3, [221, 222, 223, 0, 0, 508, 225, 226, 227, 223, 0, 228, 509, 436, 231, 232]), (10, [233, 234, 235, 235, 0, 510, 237, 238, 239, 235, 0, 0, 511, 438, 242, 243]), (15, [0, 0, 431, 512, 193, 193, 193, 513, 514, 515, 516, 517, 198, 199, 193, 0]), (5, [439, 518, 440, 519, 441, 0, 0, 442, 443, 520, 521, 522, 444, 0, 523, 524]), (5, [69, 518, 525, 519, 526, 0, 0, 75, 81, 248, 521, 522, 527, 0, 523, 524]), (11, [505, 528, 70, 528, 0, 0, 528, 505, 74, 528, 528, 0, 529, 439, 528, 528]), (1, [530, 0, 0, 0, 530, 530, 175, 531, 71, 532, 72, 73, 533, 534, 535, 536]), (7, [537, 0, 538, 539, 537, 537, 182, 0, 0, 507, 540, 541, 542, 543, 544, 545]), (3, [221, 546, 311, 0, 0, 435, 546, 314, 315, 311, 0, 547, 548, 549, 546, 546]), (10, [233, 550, 322, 322, 0, 437, 550, 325, 326, 322, 0, 0, 551, 552, 550, 550]), (15, [0, 0, 431, 553, 193, 193, 554, 555, 556, 554, 557, 558, 559, 560, 554, 0]), (11, [561, 162, 76, 162, 0, 0, 561, 505, 80, 162, 162, 0, 506, 442, 165, 166]), (0, [0, 0, 504, 77, 562, 562, 562, 0, 563, 564, 78, 79, 565, 566, 567, 568]), (1, [175, 0, 0, 0, 175, 175, 175, 358, 359, 360, 569, 570, 571, 572, 365, 366]), (2, [331, 392, 0, 0, 0, 333, 573, 394, 395, 392, 206, 574, 575, 576, 399, 400]), (2, [342, 401, 0, 0, 0, 344, 577, 403, 404, 401, 206, 207, 578, 579, 407, 408]), (0, [0, 0, 418, 580, 419, 419, 419, 0, 563, 564, 581, 582, 423, 424, 425, 426]), (11, [583, 162, 82, 162, 0, 0, 583, 583, 86, 162, 162, 0, 506, 443, 165, 166]), (1, [175, 0, 0, 0, 175, 175, 175, 176, 83, 177, 84, 85, 178, 179, 180, 181]), (7, [182, 0, 183, 184, 182, 182, 182, 0, 0, 584, 185, 186, 187, 188, 189, 190]), (3, [221, 222, 223, 0, 0, 435, 585, 226, 227, 223, 0, 228, 509, 436, 231, 232]), (10, [233, 234, 235, 235, 0, 437, 586, 238, 239, 235, 0, 0, 511, 438, 242, 243]), (15, [0, 0, 431, 512, 193, 193, 193, 513, 514, 587, 516, 517, 198, 199, 193, 0]), (4, [588, 589, 590, 591, 0, 0, 592, 593, 594, 88, 595, 596, 0, 597, 598, 599]), (13, [0, 600, 601, 602, 603, 603, 0, 89, 97, 167, 604, 605, 104, 0, 606, 607]), (11, [608, 162, 90, 162, 0, 0, 164, 94, 95, 162, 162, 0, 164, 96, 165, 166]), (0, [0, 0, 504, 91, 562, 562, 562, 0, 609, 610, 92, 93, 565, 566, 567, 568]), (1, [175, 0, 0, 0, 175, 175, 175, 358, 359, 360, 569, 570, 178, 364, 365, 366]), (2, [331, 392, 0, 0, 0, 333, 397, 394, 395, 392, 206, 574, 397, 398, 399, 400]), (2, [342, 401, 0, 0, 0, 344, 405, 403, 404, 401, 206, 207, 405, 406, 407, 408]), (15, [0, 0, 294, 611, 296, 296, 296, 612, 297, 613, 614, 615, 300, 301, 296, 0]), (0, [0, 0, 418, 616, 419, 419, 419, 0, 609, 610, 617, 618, 423, 424, 425, 426])]
private def br_3 : List (Nat × List Nat) := [(5, [619, 620, 621, 622, 623, 0, 0, 624, 625, 248, 626, 627, 444, 0, 628, 629]), (11, [630, 162, 98, 162, 0, 0, 164, 630, 102, 162, 162, 0, 164, 103, 165, 166]), (1, [175, 0, 0, 0, 175, 175, 175, 176, 99, 177, 100, 101, 178, 179, 180, 181]), (7, [182, 0, 183, 184, 182, 182, 182, 0, 0, 631, 185, 186, 187, 188, 189, 190]), (3, [221, 222, 223, 0, 0, 435, 229, 226, 227, 223, 0, 228, 229, 436, 231, 232]), (10, [233, 234, 235, 235, 0, 437, 240, 238, 239, 235, 0, 0, 240, 438, 242, 243]), (15, [0, 0, 431, 632, 193, 193, 193, 612, 633, 613, 634, 635, 198, 199, 193, 0]), (5, [619, 620, 621, 622, 623, 0, 0, 624, 625, 248, 626, 627, 444, 0, 628, 629]), (2, [200, 636, 0, 0, 0, 201, 637, 203, 204, 205, 638, 639, 105, 209, 640, 641]), (11, [172, 162, 642, 162, 0, 0, 643, 247, 411, 162, 162, 0, 164, 106, 165, 166]), (5, [619, 620, 621, 644, 623, 0, 0, 624, 625, 248, 645, 646, 444, 0, 628, 629]), (6, [0, 647, 648, 649, 650, 650, 0, 651, 652, 108, 653, 654, 655, 656, 0, 657]), (12, [445, 658, 447, 659, 449, 0, 0, 450, 451, 109, 660, 661, 0, 454, 662, 663]), (4, [466, 664, 468, 665, 0, 0, 110, 470, 471, 113, 666, 667, 0, 474, 668, 669]), (13, [0, 670, 671, 672, 673, 673, 0, 111, 112, 674, 675, 676, 677, 0, 674, 678]), (15, [0, 0, 679, 680, 681, 682, 515, 683, 684, 685, 686, 687, 688, 689, 685, 0]), (15, [0, 0, 679, 690, 681, 691, 515, 683, 684, 685, 692, 693, 688, 694, 685, 0]), (13, [0, 670, 671, 672, 673, 673, 0, 114, 115, 173, 675, 676, 677, 0, 173, 678]), (15, [0, 0, 695, 696, 697, 698, 515, 683, 684, 685, 699, 700, 688, 689, 685, 0]), (15, [0, 0, 695, 701, 697, 702, 515, 683, 684, 685, 703, 704, 688, 694, 685, 0]), (14, [0, 705, 706, 707, 708, 708, 708, 709, 710, 117, 711, 712, 713, 714, 0, 0]), (6, [0, 715, 716, 717, 718, 718, 0, 719, 720, 118, 721, 722, 723, 724, 0, 136]), (12, [445, 725, 447, 726, 449, 0, 0, 450, 451, 119, 727, 728, 0, 454, 729, 730]), (2, [200, 120, 0, 0, 0, 201, 731, 203, 204, 205, 638, 639, 480, 209, 732, 121]), (15, [0, 0, 695, 295, 733, 733, 733, 734, 735, 736, 298, 299, 737, 738, 685, 0]), (4, [466, 739, 468, 740, 0, 0, 122, 470, 471, 129, 741, 742, 0, 474, 743, 744]), (8, [745, 123, 0, 746, 745, 745, 745, 745, 0, 0, 747, 748, 749, 750, 751, 126]), (13, [0, 752, 753, 754, 755, 755, 0, 124, 125, 756, 757, 758, 641, 0, 674, 756]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760]), (7, [761, 0, 762, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764]), (13, [0, 752, 753, 754, 755, 755, 0, 127, 128, 756, 757, 758, 641, 0, 674, 756]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760])]
private def br_4 : List (Nat × List Nat) := [(7, [761, 0, 770, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764]), (8, [745, 130, 0, 746, 745, 745, 745, 745, 0, 0, 747, 748, 749, 750, 751, 133]), (13, [0, 752, 753, 754, 755, 755, 0, 131, 132, 174, 757, 758, 641, 0, 173, 174]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760]), (7, [761, 0, 762, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764]), (13, [0, 752, 753, 754, 755, 755, 0, 134, 135, 174, 757, 758, 641, 0, 173, 174]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760]), (7, [761, 0, 771, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764]), (12, [445, 725, 447, 726, 449, 0, 0, 450, 451, 137, 727, 728, 0, 454, 729, 730]), (2, [200, 138, 0, 0, 0, 201, 731, 203, 204, 205, 638, 639, 480, 209, 732, 139]), (15, [0, 0, 695, 295, 772, 772, 772, 734, 735, 736, 298, 299, 737, 738, 685, 0]), (4, [466, 739, 468, 740, 0, 0, 140, 470, 471, 147, 741, 742, 0, 474, 743, 744]), (8, [745, 141, 0, 746, 745, 745, 745, 745, 0, 0, 747, 748, 749, 750, 751, 144]), (13, [0, 752, 753, 754, 755, 755, 0, 142, 143, 756, 757, 758, 641, 0, 674, 756]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760]), (7, [761, 0, 762, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764]), (13, [0, 752, 753, 754, 755, 755, 0, 145, 146, 756, 757, 758, 641, 0, 674, 756]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760]), (7, [761, 0, 770, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764]), (8, [745, 148, 0, 746, 745, 745, 745, 745, 0, 0, 747, 748, 749, 750, 751, 151]), (13, [0, 752, 753, 754, 755, 755, 0, 149, 150, 174, 757, 758, 641, 0, 173, 174]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760]), (7, [761, 0, 762, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764]), (13, [0, 752, 753, 754, 755, 755, 0, 152, 153, 174, 757, 758, 641, 0, 173, 174]), (0, [0, 0, 284, 497, 498, 498, 498, 0, 759, 760, 400, 408, 499, 500, 501, 760]), (7, [761, 0, 771, 763, 761, 761, 761, 0, 0, 764, 765, 766, 767, 768, 769, 764])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(49270, 897), (53334, 12201), (53334, 9121), (119, 896), (119, 768), (53334, 12193), (53334, 11169), (49270, 9089), (501, 3594), (8629, 52810), (8629, 56906), (501, 52746), (501, 36362), (4565, 11818), (8244, 3979), (8240, 3983), (8628, 3595), (8500, 3723), (12336, 3983), (4565, 60970), (4565, 44586), (115, 3596), (243, 3596), (501, 514), (4211, 3596), (8307, 3596), (16499, 3596), (32883, 3596), (241, 3854), (245, 770), (249, 770), (1265, 770)]
private def lf_1 : List (Nat × Nat) := [(2289, 770), (4337, 3854), (8433, 3854), (16625, 3854), (33009, 3854), (49268, 770), (49272, 770), (49264, 3854), (53716, 11819), (53588, 11947), (50288, 770), (51312, 770), (53360, 3854), (57456, 3854), (49274, 901), (53338, 9125), (8251, 49732), (123, 900), (123, 772), (123, 516), (123, 3588), (123, 2564), (8251, 53828), (49274, 9093), (123, 49668), (123, 33284), (371, 3596), (505, 518), (499, 3596), (1521, 518), (2545, 518), (4467, 3596)]
private def lf_2 : List (Nat × Nat) := [(8563, 3596), (16755, 3596), (33139, 3596), (50290, 909), (501, 522), (1139, 524), (54354, 9133), (8629, 49738), (1139, 908), (1139, 780), (1139, 2572), (8629, 53834), (50290, 9101), (501, 49674), (501, 33290), (51314, 1933), (501, 1546), (2163, 1548), (55378, 10157), (8629, 50762), (2163, 1932), (2163, 1804), (8629, 54858), (51314, 10125), (501, 50698), (501, 34314), (8244, 3978), (8240, 3982), (8500, 3722), (12336, 3982), (4565, 3626), (52, 3978)]
private def lf_3 : List (Nat × Nat) := [(48, 3982), (308, 3722), (4144, 3982), (4565, 52778), (4565, 36394), (53, 3978), (49, 3982), (113, 3982), (309, 3722), (4145, 3982), (8241, 3982), (16433, 3982), (32817, 3982), (51, 3980), (57, 49730), (57, 898), (57, 770), (57, 514), (57, 3970), (57, 2946), (57, 53826), (57, 58306), (57, 49666), (57, 33282), (4187, 9124), (8378, 49733), (59, 900), (59, 772), (59, 516), (59, 3972), (59, 2948), (8378, 53829)]
private def lf_4 : List (Nat × Nat) := [(59, 9092), (8378, 49669), (8378, 33285), (433, 518), (441, 518), (497, 518), (1457, 518), (2481, 518), (4529, 518), (8625, 518), (16817, 518), (33201, 518), (49268, 3978), (49272, 518), (49264, 3982), (49524, 3722), (50288, 518), (51312, 518), (53360, 3982), (57456, 3982), (115, 3980), (53458, 11821), (53586, 11821), (437, 514), (4147, 3980), (8243, 3980), (16435, 3980), (32819, 3980), (437, 522), (1075, 524), (5203, 9132), (1075, 49740)]
private def lf_5 : List (Nat × Nat) := [(1075, 908), (1075, 780), (1075, 2956), (1075, 53836), (1075, 58316), (1075, 49676), (1075, 33292), (437, 1546), (2099, 1548), (6227, 10156), (2099, 50764), (2099, 1932), (2099, 1804), (2099, 54860), (2099, 59340), (2099, 50700), (2099, 34316), (49274, 3973), (1073, 518), (5201, 9126), (1073, 49734), (1073, 902), (1073, 774), (1073, 2950), (1073, 53830), (1073, 58310), (1073, 49670), (1073, 33286), (49274, 2949), (2097, 518), (6225, 9126), (2097, 49734)]
private def lf_6 : List (Nat × Nat) := [(2097, 902), (2097, 774), (2097, 53830), (2097, 58310), (2097, 49670), (2097, 33286), (117, 3978), (373, 3722), (4209, 3982), (8305, 3982), (16497, 3982), (32881, 3982), (121, 898), (121, 770), (121, 514), (121, 3970), (121, 2946), (4211, 3980), (121, 9090), (121, 49666), (121, 33282), (186, 49733), (123, 3972), (123, 2948), (186, 53829), (123, 9092), (186, 49669), (186, 33285), (4593, 518), (8689, 518), (16881, 518), (33265, 518)]
private def lf_7 : List (Nat × Nat) := [(8307, 3980), (16499, 3980), (32883, 3980), (1202, 49741), (1139, 2956), (1202, 53837), (1139, 9100), (1139, 49676), (1139, 33292), (2226, 50765), (2226, 54861), (2163, 10124), (2163, 50700), (2163, 34316), (1137, 518), (9265, 49734), (1137, 902), (1137, 774), (1137, 2950), (9265, 53830), (1137, 9094), (1137, 49670), (1137, 33286), (2161, 518), (10289, 49734), (2161, 902), (2161, 774), (10289, 53830), (2161, 9094), (2161, 49670), (2161, 33286), (8244, 3850)]
private def lf_8 : List (Nat × Nat) := [(8240, 3854), (12336, 3854), (115, 3852), (243, 3852), (4211, 3852), (8307, 3852), (16499, 3852), (32883, 3852), (117, 3850), (113, 3854), (4437, 11946), (1137, 770), (2161, 770), (4209, 3854), (8305, 3854), (16497, 3854), (32881, 3854), (123, 3844), (123, 2820), (1139, 2828), (245, 3850), (49268, 3850), (4187, 8996), (123, 8964), (53586, 11949), (5203, 9004), (1139, 8972), (6227, 10028), (2163, 9996), (437, 61002), (52, 61387), (48, 61391)]
private def lf_9 : List (Nat × Nat) := [(436, 61003), (308, 61131), (4144, 61391), (4501, 61034), (4118, 50113), (4116, 61419), (4120, 50113), (4112, 61423), (4500, 61035), (4372, 61163), (5136, 50113), (6160, 50113), (12693, 52842), (53270, 961), (36886, 17345), (8246, 50113), (8244, 50113), (8248, 50113), (8240, 50113), (9264, 50113), (10288, 50113), (12336, 50113), (57398, 961), (41014, 17345), (405, 61034), (22, 50113), (20, 61419), (24, 50113), (404, 61035), (276, 61163), (1040, 50113), (2064, 50113)]
private def lf_10 : List (Nat × Nat) := [(8597, 52842), (49174, 961), (32790, 17345), (91, 9124), (91, 12196), (91, 11172), (123, 4612), (85, 12202), (121, 518), (113, 518), (8374, 49985), (8374, 49729), (4209, 518), (8305, 518), (16497, 518), (32881, 518), (8249, 49734), (8241, 49734), (12337, 49734), (121, 49670), (113, 49670), (4209, 49670), (8305, 49670), (121, 33286), (113, 33286), (4209, 33286), (8305, 33286), (16497, 33286), (4187, 12196), (4187, 11172), (4181, 12202), (8500, 52939)]
private def lf_11 : List (Nat × Nat) := [(501, 7690), (8500, 49857), (1107, 9004), (1139, 4620), (2131, 10028), (2163, 5644), (8247, 53064), (8247, 50112), (8247, 49984), (8247, 49728), (8247, 53056), (8247, 52032), (54, 50113), (56, 50113), (469, 3626), (1072, 50113), (2096, 50113), (49206, 961), (32822, 17345), (52, 50113), (48, 50113), (4144, 50113), (437, 52810), (437, 56906), (51, 3596), (179, 3596), (437, 49730), (4147, 3596), (8243, 3596), (16435, 3596), (32819, 3596), (177, 53070)]
private def lf_12 : List (Nat × Nat) := [(181, 49986), (185, 49986), (1201, 49986), (2225, 49986), (4273, 53070), (8369, 53070), (16561, 3854), (32945, 3854), (437, 49738), (1075, 2572), (1075, 4620), (1075, 8972), (437, 50762), (2099, 5644), (2099, 9996), (55, 53064), (55, 49728), (55, 50112), (55, 49984), (55, 53056), (55, 52032), (55, 53824), (55, 58176), (436, 52811), (113, 3598), (182, 49985), (182, 49729), (4209, 3598), (8305, 3598), (16497, 3598), (32881, 3598), (4185, 12194)]
private def lf_13 : List (Nat × Nat) := [(4185, 11170), (121, 4610), (121, 8962), (186, 52805), (1137, 2566), (1137, 4614), (1137, 8966), (186, 51781), (2161, 4614), (2161, 8966), (182, 53065), (182, 53057), (182, 52033), (308, 52939), (308, 49857), (308, 49867), (308, 50891), (308, 49728), (405, 65130), (22, 62433), (20, 65515), (24, 62433), (49238, 13217), (404, 65131), (276, 65259), (1040, 62433), (2064, 62433), (8597, 56938), (49174, 13281), (32790, 29665), (8246, 54209), (8244, 54209)]
private def lf_14 : List (Nat × Nat) := [(8248, 54209), (8240, 54209), (9264, 54209), (10288, 54209), (57398, 5057), (41014, 21441), (8628, 56907), (8374, 54081), (8374, 53825), (8247, 57288), (8247, 54208), (8247, 53824), (8247, 57280), (8247, 56256), (8374, 57161), (8374, 57153), (8374, 56129), (437, 65098), (54, 54209), (52, 65483), (56, 54209), (48, 65487), (436, 65099), (308, 65227), (1072, 54209), (2096, 54209), (49206, 5057), (32822, 21441), (8500, 57035), (8500, 53953), (8247, 57160), (8247, 54080)]
private def lf_15 : List (Nat × Nat) := [(8247, 57152), (8247, 56128), (12336, 518), (12336, 50119), (53338, 12197), (53338, 11173), (12336, 50055), (12336, 33671), (12336, 3598), (12336, 53199), (56, 54215), (1072, 54215), (2096, 54215), (118, 50049), (116, 50049), (120, 50049), (112, 50049), (4564, 60971), (4436, 61099), (1136, 50049), (2160, 50049), (4208, 50049), (8304, 50049), (32886, 17281), (4118, 50049), (4120, 50049), (5136, 50049), (6160, 50049), (20885, 11882), (37269, 11882), (22, 50049), (24, 50049)]
private def lf_16 : List (Nat × Nat) := [(1040, 50049), (2064, 50049), (16789, 11882), (33173, 11882), (8246, 50049), (8244, 50049), (8248, 50049), (8240, 50049), (469, 60970), (9264, 50049), (10288, 50049), (12336, 50049), (41014, 17281), (49236, 12203), (87, 61352), (49232, 12207), (87, 58272), (119, 50048), (119, 49920), (119, 49664), (87, 61344), (87, 60320), (119, 53760), (119, 58240), (87, 61224), (87, 58144), (87, 61216), (87, 60192), (119, 58112), (53332, 12203), (4183, 61352), (53328, 12207)]
private def lf_17 : List (Nat × Nat) := [(4183, 58272), (4183, 61344), (4183, 60320), (4183, 61224), (4183, 58144), (4183, 61216), (4183, 60192), (16502, 33665), (16500, 33665), (16504, 33665), (16496, 33665), (20948, 44587), (20820, 44715), (17520, 33665), (18544, 33665), (20592, 33665), (24688, 33665), (118, 33665), (116, 33665), (120, 33665), (112, 33665), (4564, 44587), (4436, 44715), (1136, 33665), (2160, 33665), (4208, 33665), (8304, 33665), (4118, 33665), (4120, 33665), (5136, 33665), (6160, 33665), (20885, 44650)]
private def lf_18 : List (Nat × Nat) := [(37269, 28266), (8251, 16964), (123, 16900), (49264, 518), (119, 33664), (119, 33536), (119, 33280), (119, 37376), (57456, 518), (22, 33665), (24, 33671), (1040, 33671), (2064, 33671), (16789, 44650), (33173, 28266), (497, 33286), (505, 33286), (1521, 33286), (2545, 33286), (4593, 33286), (8689, 33286), (16881, 33286), (8246, 33665), (8244, 33665), (8248, 33671), (8240, 33671), (469, 44586), (9264, 33671), (10288, 33671), (8374, 33537), (8374, 33281), (241, 33286)]
private def lf_19 : List (Nat × Nat) := [(8506, 33413), (249, 33286), (8500, 33409), (1265, 33286), (2289, 33286), (4337, 33286), (8433, 33286), (16625, 33286), (213, 44842), (4309, 44842), (32880, 518)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17, lf_18, lf_19]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 154 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 154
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

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 11 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 7

private def g_s3 : Graph := extend g_s2 13 7

private def g_s4 : Graph := extend g_s3 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_s4 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 14 (extend g_s4 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 20 (extend g_s4 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 21 (extend g_s4 0 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 53) (b := 3978) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 49) (b := 3982) sub' (by decide)
  · exact good_sound (a := 49) (b := 3982) sub' (by decide)
  · exact good_sound (a := 113) (b := 3982) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 309) (b := 3722) sub' (by decide)
  · exact sound deg 6 14 _ sub' cert_3
  · exact sound deg 2 20 _ sub' cert_4
  · exact sound deg 2 21 _ sub' cert_5
  · exact good_sound (a := 4145) (b := 3982) sub' (by decide)
  · exact good_sound (a := 8241) (b := 3982) sub' (by decide)
  · exact good_sound (a := 16433) (b := 3982) sub' (by decide)
  · exact good_sound (a := 32817) (b := 3982) sub' (by decide)

private def g_s5 : Graph := extend g_s3 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 23 (extend g_s5 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 24 (extend g_s5 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 30 (extend g_s5 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 31 (extend g_s5 0 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 117) (b := 3978) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_6
  · exact good_sound (a := 113) (b := 3982) sub' (by decide)
  · exact good_sound (a := 113) (b := 3982) sub' (by decide)
  · exact good_sound (a := 113) (b := 3982) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 373) (b := 3722) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_7
  · exact sound deg 2 30 _ sub' cert_8
  · exact sound deg 2 31 _ sub' cert_9
  · exact good_sound (a := 4209) (b := 3982) sub' (by decide)
  · exact good_sound (a := 8305) (b := 3982) sub' (by decide)
  · exact good_sound (a := 16497) (b := 3982) sub' (by decide)
  · exact good_sound (a := 32881) (b := 3982) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 4565) (b := 3626) sub' (by decide)
  · exact good_sound (a := 52) (b := 3978) sub' (by decide)
  · exact good_sound (a := 4565) (b := 3626) sub' (by decide)
  · exact good_sound (a := 48) (b := 3982) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 308) (b := 3722) sub' (by decide)
  · exact good_sound (a := 4565) (b := 3626) sub' (by decide)
  · exact good_sound (a := 4565) (b := 3626) sub' (by decide)
  · exact good_sound (a := 4565) (b := 3626) sub' (by decide)
  · exact good_sound (a := 4144) (b := 3982) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4565) (b := 52778) sub' (by decide)
  · exact good_sound (a := 4565) (b := 36394) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 8244) (b := 3978) sub' (by decide)
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 8240) (b := 3982) sub' (by decide)
  · exact good_sound (a := 8240) (b := 3982) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 8500) (b := 3722) sub' (by decide)
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 12336) (b := 3982) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4565) (b := 60970) sub' (by decide)
  · exact good_sound (a := 4565) (b := 44586) sub' (by decide)

private def g_s6 : Graph := extend g_s1 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 33 (extend g_s6 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 39 (extend g_s6 13 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 8244) (b := 3850) sub' (by decide)
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 8240) (b := 3854) sub' (by decide)
  · exact good_sound (a := 8240) (b := 3854) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 33 _ sub' cert_10
  · exact sound deg 6 39 _ sub' cert_11
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 12336) (b := 3854) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4565) (b := 60970) sub' (by decide)
  · exact good_sound (a := 4565) (b := 44586) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 46 (extend g_s1 11 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 501) (b := 3594) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 501) (b := 3594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8629) (b := 52810) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 501) (b := 3594) sub' (by decide)
  · exact good_sound (a := 501) (b := 3594) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8629) (b := 56906) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_12
  · exact good_sound (a := 501) (b := 52746) sub' (by decide)
  · exact good_sound (a := 501) (b := 36362) sub' (by decide)

private def g_s7 : Graph := extend g_0 9 6

private def g_s8 : Graph := extend g_s7 12 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 49 (extend g_s8 13 7) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 13 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 61 (extend g_s9 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 68 (extend g_s9 4 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 61034) sub' (by decide)
  · exact good_sound (a := 22) (b := 50113) sub' (by decide)
  · exact good_sound (a := 20) (b := 61419) sub' (by decide)
  · exact good_sound (a := 24) (b := 50113) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 61 _ sub' cert_14
  · exact good_sound (a := 404) (b := 61035) sub' (by decide)
  · exact good_sound (a := 276) (b := 61163) sub' (by decide)
  · exact sound deg 5 68 _ sub' cert_15
  · exact good_sound (a := 1040) (b := 50113) sub' (by decide)
  · exact good_sound (a := 2064) (b := 50113) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8597) (b := 52842) sub' (by decide)
  · exact good_sound (a := 49174) (b := 961) sub' (by decide)
  · exact good_sound (a := 32790) (b := 17345) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8246) (b := 50113) sub' (by decide)
  · exact good_sound (a := 8244) (b := 50113) sub' (by decide)
  · exact good_sound (a := 8248) (b := 50113) sub' (by decide)
  · exact good_sound (a := 8240) (b := 50113) sub' (by decide)
  · exact good_sound (a := 8240) (b := 50113) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 49 _ sub' cert_13
  · exact node_9 deg sub'
  · exact good_sound (a := 4565) (b := 11818) sub' (by decide)
  · exact good_sound (a := 9264) (b := 50113) sub' (by decide)
  · exact good_sound (a := 10288) (b := 50113) sub' (by decide)
  · exact good_sound (a := 12336) (b := 50113) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 57398) (b := 961) sub' (by decide)
  · exact good_sound (a := 41014) (b := 17345) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 61034) sub' (by decide)
  · exact good_sound (a := 4118) (b := 50113) sub' (by decide)
  · exact good_sound (a := 4116) (b := 61419) sub' (by decide)
  · exact good_sound (a := 4120) (b := 50113) sub' (by decide)
  · exact good_sound (a := 4112) (b := 61423) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4500) (b := 61035) sub' (by decide)
  · exact good_sound (a := 4372) (b := 61163) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 5136) (b := 50113) sub' (by decide)
  · exact good_sound (a := 6160) (b := 50113) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 52842) sub' (by decide)
  · exact good_sound (a := 53270) (b := 961) sub' (by decide)
  · exact good_sound (a := 36886) (b := 17345) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 87 (extend g_0 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 107 (extend g_0 9 14) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_0 9 15

private def g_s11 : Graph := extend g_s10 14 9

private def g_s12 : Graph := extend g_s11 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 119 (extend g_s12 12 9) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 61034) sub' (by decide)
  · exact good_sound (a := 4118) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4116) (b := 61419) sub' (by decide)
  · exact good_sound (a := 4120) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4112) (b := 61423) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4500) (b := 61035) sub' (by decide)
  · exact good_sound (a := 4372) (b := 61163) sub' (by decide)
  · exact sound deg 6 119 _ sub' cert_18
  · exact good_sound (a := 5136) (b := 33665) sub' (by decide)
  · exact good_sound (a := 6160) (b := 33665) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 52842) sub' (by decide)
  · exact good_sound (a := 20885) (b := 44650) sub' (by decide)
  · exact good_sound (a := 37269) (b := 28266) sub' (by decide)

private def g_s13 : Graph := extend g_s11 6 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 137 (extend g_s13 12 9) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 61034) sub' (by decide)
  · exact good_sound (a := 4118) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4116) (b := 61419) sub' (by decide)
  · exact good_sound (a := 4120) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4112) (b := 61423) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4500) (b := 61035) sub' (by decide)
  · exact good_sound (a := 4372) (b := 61163) sub' (by decide)
  · exact sound deg 6 137 _ sub' cert_19
  · exact good_sound (a := 5136) (b := 33665) sub' (by decide)
  · exact good_sound (a := 6160) (b := 33665) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 52842) sub' (by decide)
  · exact good_sound (a := 20885) (b := 44650) sub' (by decide)
  · exact good_sound (a := 37269) (b := 28266) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 118) (b := 33665) sub' (by decide)
  · exact good_sound (a := 116) (b := 33665) sub' (by decide)
  · exact good_sound (a := 120) (b := 33665) sub' (by decide)
  · exact good_sound (a := 112) (b := 33665) sub' (by decide)
  · exact good_sound (a := 112) (b := 33665) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4564) (b := 44587) sub' (by decide)
  · exact good_sound (a := 4436) (b := 44715) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 1136) (b := 33665) sub' (by decide)
  · exact good_sound (a := 2160) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4208) (b := 33665) sub' (by decide)
  · exact good_sound (a := 8304) (b := 33665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_13 deg sub'

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16502) (b := 33665) sub' (by decide)
  · exact good_sound (a := 16500) (b := 33665) sub' (by decide)
  · exact good_sound (a := 16504) (b := 33665) sub' (by decide)
  · exact good_sound (a := 16496) (b := 33665) sub' (by decide)
  · exact good_sound (a := 16496) (b := 33665) sub' (by decide)
  · exact good_sound (a := 16496) (b := 33665) sub' (by decide)
  · exact good_sound (a := 20948) (b := 44587) sub' (by decide)
  · exact good_sound (a := 20820) (b := 44715) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 17520) (b := 33665) sub' (by decide)
  · exact good_sound (a := 18544) (b := 33665) sub' (by decide)
  · exact good_sound (a := 20592) (b := 33665) sub' (by decide)
  · exact good_sound (a := 24688) (b := 33665) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49270) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 53334) (b := 12201) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 53334) (b := 9121) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 119) (b := 896) sub' (by decide)
  · exact good_sound (a := 119) (b := 768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 53334) (b := 12193) sub' (by decide)
  · exact good_sound (a := 53334) (b := 11169) sub' (by decide)
  · exact sound deg 6 87 _ sub' cert_16
  · exact good_sound (a := 49270) (b := 9089) sub' (by decide)
  · exact sound deg 6 107 _ sub' cert_17
  · exact node_10 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29727

theorem PEqualNP.Outside.L_lib_29727 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [5, 6], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29727.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
