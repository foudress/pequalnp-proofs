import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29139

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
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
  a.testBit 4 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [138, 0, 0, 139, 1, 140, 93, 141, 142, 0, 143, 144, 145, 117, 146]), (12, [2, 147, 3, 147, 0, 0, 148, 11, 55, 147, 147, 147, 0, 149, 92]), (14, [0, 150, 151, 150, 152, 152, 0, 153, 154, 150, 150, 150, 150, 155, 0]), (10, [156, 156, 0, 0, 156, 156, 156, 157, 4, 158, 0, 9, 10, 159, 160]), (6, [0, 0, 161, 162, 163, 163, 0, 164, 165, 5, 8, 166, 167, 168, 169]), (2, [170, 6, 0, 0, 0, 171, 172, 173, 174, 175, 7, 176, 177, 178, 179]), (8, [180, 180, 0, 181, 180, 180, 180, 182, 0, 0, 180, 183, 184, 185, 186]), (8, [180, 180, 0, 181, 180, 180, 180, 182, 0, 0, 180, 183, 184, 185, 186]), (1, [187, 0, 0, 188, 189, 189, 189, 190, 191, 192, 0, 193, 194, 195, 196]), (3, [197, 198, 199, 0, 0, 200, 201, 202, 203, 199, 198, 0, 204, 205, 206]), (11, [207, 208, 209, 209, 0, 210, 211, 212, 213, 209, 208, 0, 0, 214, 215]), (14, [0, 150, 216, 150, 217, 217, 0, 12, 218, 150, 150, 150, 150, 219, 0]), (5, [13, 220, 221, 220, 222, 0, 0, 34, 223, 220, 220, 220, 220, 224, 0]), (2, [170, 14, 0, 0, 0, 225, 24, 226, 227, 228, 25, 229, 230, 33, 231]), (0, [0, 0, 232, 233, 234, 234, 235, 0, 236, 15, 237, 238, 239, 240, 241]), (6, [0, 0, 242, 243, 244, 244, 0, 164, 245, 16, 246, 247, 248, 249, 250]), (8, [251, 17, 0, 252, 251, 251, 253, 251, 0, 0, 254, 255, 256, 257, 258]), (7, [259, 0, 18, 260, 259, 259, 261, 0, 0, 21, 262, 263, 264, 265, 266]), (10, [267, 267, 0, 0, 267, 267, 268, 269, 270, 271, 0, 19, 20, 272, 273]), (3, [197, 274, 275, 0, 0, 276, 277, 278, 279, 275, 274, 0, 280, 281, 282]), (11, [207, 283, 284, 284, 0, 285, 286, 287, 288, 284, 283, 0, 0, 289, 290]), (10, [267, 267, 0, 0, 267, 267, 268, 269, 270, 291, 0, 22, 23, 272, 273]), (3, [197, 292, 275, 0, 0, 276, 277, 278, 279, 275, 292, 0, 280, 281, 282]), (11, [207, 293, 284, 284, 0, 285, 286, 287, 288, 284, 293, 0, 0, 289, 290]), (0, [0, 0, 232, 294, 295, 295, 235, 0, 236, 296, 297, 298, 299, 300, 301]), (1, [302, 0, 0, 303, 302, 302, 304, 305, 26, 306, 0, 307, 308, 309, 310]), (0, [0, 0, 232, 311, 234, 234, 235, 0, 236, 27, 312, 313, 314, 240, 241]), (6, [0, 0, 242, 315, 244, 244, 0, 164, 245, 28, 191, 316, 317, 249, 250]), (7, [318, 0, 319, 320, 318, 318, 321, 0, 0, 29, 322, 323, 324, 325, 326]), (8, [327, 327, 0, 328, 327, 327, 329, 330, 0, 0, 30, 331, 332, 333, 334]), (10, [267, 267, 0, 0, 267, 267, 335, 336, 270, 291, 0, 31, 32, 337, 338]), (3, [339, 292, 340, 0, 0, 341, 342, 343, 279, 340, 292, 0, 344, 345, 346])]
private def br_1 : List (Nat × List Nat) := [(11, [347, 293, 348, 348, 0, 349, 350, 351, 288, 348, 293, 0, 0, 352, 353]), (0, [0, 0, 232, 354, 355, 355, 235, 0, 236, 356, 357, 358, 359, 240, 360]), (2, [170, 35, 0, 0, 0, 225, 45, 173, 174, 175, 46, 361, 362, 54, 363]), (0, [0, 0, 364, 365, 235, 235, 235, 0, 366, 36, 367, 368, 369, 370, 371]), (6, [0, 0, 242, 243, 244, 244, 0, 164, 245, 37, 246, 247, 248, 249, 250]), (8, [253, 38, 0, 181, 253, 253, 253, 253, 0, 0, 372, 183, 184, 373, 374]), (7, [261, 0, 39, 375, 376, 376, 261, 0, 0, 42, 377, 378, 379, 380, 381]), (10, [268, 268, 0, 0, 268, 268, 268, 269, 335, 382, 0, 40, 41, 383, 384]), (3, [197, 385, 199, 0, 0, 276, 386, 202, 203, 199, 385, 0, 387, 388, 389]), (11, [207, 390, 209, 209, 0, 285, 391, 212, 213, 209, 390, 0, 0, 392, 393]), (10, [268, 268, 0, 0, 268, 268, 268, 269, 335, 158, 0, 43, 44, 383, 384]), (3, [197, 198, 199, 0, 0, 276, 394, 202, 203, 199, 198, 0, 387, 395, 389]), (11, [207, 208, 209, 209, 0, 285, 396, 212, 213, 209, 208, 0, 0, 397, 393]), (0, [0, 0, 364, 398, 235, 235, 235, 0, 366, 399, 400, 401, 402, 370, 371]), (1, [304, 0, 0, 403, 404, 404, 404, 405, 47, 192, 0, 406, 407, 408, 409]), (0, [0, 0, 364, 410, 235, 235, 235, 0, 366, 48, 411, 412, 413, 370, 371]), (6, [0, 0, 242, 315, 244, 244, 0, 164, 245, 49, 191, 316, 317, 249, 250]), (7, [321, 0, 414, 415, 416, 416, 321, 0, 0, 50, 417, 418, 419, 420, 421]), (8, [329, 329, 0, 422, 329, 329, 329, 423, 0, 0, 51, 424, 425, 426, 427]), (10, [268, 268, 0, 0, 268, 268, 268, 336, 335, 158, 0, 52, 53, 428, 429]), (3, [339, 198, 430, 0, 0, 341, 431, 432, 203, 430, 198, 0, 433, 434, 435]), (11, [347, 208, 436, 436, 0, 349, 437, 438, 213, 436, 208, 0, 0, 439, 440]), (0, [0, 0, 364, 441, 235, 235, 235, 0, 366, 442, 443, 444, 445, 370, 371]), (14, [0, 150, 446, 150, 447, 447, 0, 56, 81, 150, 150, 150, 150, 448, 0]), (5, [57, 220, 449, 220, 450, 0, 0, 65, 73, 220, 220, 220, 220, 451, 0]), (10, [452, 452, 0, 0, 452, 452, 453, 454, 58, 291, 0, 63, 64, 455, 456]), (0, [0, 0, 457, 458, 459, 459, 460, 0, 461, 59, 62, 462, 463, 464, 465]), (2, [170, 60, 0, 0, 0, 225, 296, 226, 227, 228, 61, 466, 467, 356, 231]), (8, [251, 468, 0, 252, 251, 251, 253, 251, 0, 0, 469, 255, 256, 257, 258]), (8, [251, 468, 0, 252, 251, 251, 253, 251, 0, 0, 468, 255, 256, 257, 258]), (1, [470, 0, 0, 471, 470, 470, 472, 473, 312, 306, 0, 474, 475, 476, 477]), (3, [197, 292, 275, 0, 0, 276, 478, 278, 279, 275, 292, 0, 479, 480, 481])]
private def br_2 : List (Nat × List Nat) := [(11, [207, 293, 284, 284, 0, 285, 482, 287, 288, 284, 293, 0, 0, 483, 484]), (10, [453, 453, 0, 0, 453, 453, 453, 485, 66, 158, 0, 71, 72, 486, 487]), (0, [0, 0, 488, 489, 460, 460, 460, 0, 461, 67, 70, 490, 491, 492, 493]), (2, [170, 68, 0, 0, 0, 225, 399, 173, 174, 175, 69, 494, 495, 442, 363]), (8, [253, 468, 0, 181, 253, 253, 253, 253, 0, 0, 496, 183, 184, 373, 374]), (8, [253, 468, 0, 181, 253, 253, 253, 253, 0, 0, 468, 183, 184, 373, 374]), (1, [472, 0, 0, 497, 498, 498, 498, 499, 411, 192, 0, 500, 501, 502, 503]), (3, [197, 198, 199, 0, 0, 276, 504, 202, 203, 199, 198, 0, 505, 506, 389]), (11, [207, 208, 209, 209, 0, 285, 507, 212, 213, 209, 208, 0, 0, 508, 393]), (10, [453, 453, 0, 0, 453, 453, 453, 485, 74, 158, 0, 79, 80, 486, 487]), (0, [0, 0, 488, 489, 460, 460, 460, 0, 461, 75, 78, 490, 491, 492, 493]), (2, [170, 76, 0, 0, 0, 225, 296, 173, 174, 175, 77, 494, 495, 356, 363]), (8, [253, 468, 0, 181, 509, 509, 253, 253, 0, 0, 496, 183, 184, 373, 374]), (8, [253, 468, 0, 181, 509, 509, 253, 253, 0, 0, 468, 183, 184, 373, 374]), (1, [472, 0, 0, 497, 498, 498, 498, 499, 411, 192, 0, 500, 501, 502, 503]), (3, [197, 198, 199, 0, 0, 276, 510, 202, 203, 199, 198, 0, 505, 511, 389]), (11, [207, 208, 209, 209, 0, 285, 512, 212, 213, 209, 208, 0, 0, 513, 393]), (10, [453, 453, 0, 0, 453, 453, 453, 485, 82, 158, 0, 90, 91, 486, 487]), (6, [0, 0, 514, 162, 163, 163, 0, 164, 165, 83, 89, 166, 167, 168, 169]), (2, [170, 84, 0, 0, 0, 515, 172, 173, 174, 175, 86, 494, 495, 178, 516]), (7, [517, 0, 518, 415, 517, 517, 517, 0, 0, 85, 377, 418, 419, 519, 520]), (8, [253, 521, 0, 181, 253, 253, 253, 253, 0, 0, 496, 183, 184, 373, 374]), (1, [522, 0, 0, 523, 524, 524, 524, 525, 87, 192, 0, 526, 527, 528, 529]), (7, [517, 0, 518, 415, 517, 517, 517, 0, 0, 88, 417, 418, 419, 519, 520]), (8, [530, 530, 0, 422, 530, 530, 530, 423, 0, 0, 521, 424, 425, 531, 532]), (1, [472, 0, 0, 533, 498, 498, 498, 499, 191, 192, 0, 534, 535, 502, 503]), (3, [197, 198, 199, 0, 0, 536, 201, 202, 203, 199, 198, 0, 505, 205, 537]), (11, [207, 208, 209, 209, 0, 538, 211, 212, 213, 209, 208, 0, 0, 214, 539]), (5, [540, 220, 541, 220, 542, 0, 0, 543, 544, 220, 220, 220, 220, 545, 0]), (13, [546, 547, 548, 549, 550, 0, 0, 551, 552, 94, 553, 554, 555, 0, 556]), (4, [557, 558, 559, 560, 0, 0, 95, 561, 562, 106, 563, 564, 565, 0, 566]), (14, [0, 567, 568, 569, 570, 570, 0, 96, 101, 571, 572, 573, 574, 575, 0])]
private def br_3 : List (Nat × List Nat) := [(2, [170, 97, 0, 0, 0, 576, 98, 173, 174, 175, 99, 577, 578, 579, 363]), (0, [0, 0, 580, 365, 581, 581, 581, 0, 582, 583, 367, 368, 369, 584, 585]), (0, [0, 0, 296, 398, 586, 586, 583, 0, 582, 583, 400, 401, 402, 587, 586]), (0, [0, 0, 580, 365, 581, 581, 581, 0, 582, 583, 100, 368, 369, 584, 585]), (1, [588, 0, 0, 403, 589, 589, 589, 405, 411, 192, 0, 406, 407, 590, 591]), (2, [170, 102, 0, 0, 0, 592, 103, 173, 174, 175, 104, 593, 594, 579, 516]), (6, [0, 0, 595, 243, 596, 597, 0, 598, 599, 600, 246, 247, 248, 601, 602]), (7, [603, 0, 604, 605, 603, 603, 606, 0, 0, 606, 607, 608, 609, 610, 603]), (1, [588, 0, 0, 403, 589, 589, 589, 405, 105, 192, 0, 406, 407, 590, 591]), (6, [0, 0, 611, 315, 596, 612, 0, 598, 599, 600, 191, 316, 317, 613, 614]), (14, [0, 567, 568, 569, 570, 570, 0, 107, 112, 150, 572, 573, 574, 575, 0]), (2, [170, 108, 0, 0, 0, 225, 109, 173, 174, 175, 110, 615, 616, 579, 363]), (0, [0, 0, 617, 365, 581, 581, 581, 0, 582, 583, 367, 368, 369, 584, 585]), (0, [0, 0, 296, 398, 586, 586, 583, 0, 582, 583, 400, 401, 402, 587, 586]), (0, [0, 0, 617, 365, 581, 581, 581, 0, 582, 583, 111, 368, 369, 584, 585]), (1, [588, 0, 0, 403, 589, 589, 589, 405, 411, 192, 0, 406, 407, 590, 591]), (2, [170, 113, 0, 0, 0, 515, 114, 173, 174, 175, 115, 618, 619, 579, 516]), (6, [0, 0, 620, 243, 597, 597, 0, 598, 599, 600, 246, 247, 248, 601, 602]), (7, [603, 0, 621, 605, 603, 603, 606, 0, 0, 606, 607, 608, 609, 610, 603]), (1, [588, 0, 0, 403, 589, 589, 589, 405, 116, 192, 0, 406, 407, 590, 591]), (6, [0, 0, 611, 315, 612, 612, 0, 598, 599, 600, 191, 316, 317, 613, 614]), (4, [622, 623, 624, 625, 0, 0, 626, 627, 628, 118, 629, 630, 631, 0, 632]), (2, [170, 119, 0, 0, 0, 171, 120, 173, 174, 175, 121, 633, 634, 123, 179]), (6, [0, 0, 620, 243, 597, 597, 0, 635, 636, 637, 246, 247, 248, 601, 602]), (13, [638, 639, 548, 640, 550, 0, 0, 641, 642, 643, 644, 645, 646, 0, 647]), (1, [588, 0, 0, 403, 589, 589, 589, 405, 122, 192, 0, 406, 407, 590, 591]), (6, [0, 0, 611, 315, 612, 612, 0, 635, 636, 637, 191, 316, 317, 613, 614]), (8, [648, 124, 0, 649, 648, 648, 129, 648, 0, 0, 650, 651, 652, 133, 648]), (14, [0, 653, 654, 655, 656, 656, 0, 125, 126, 150, 657, 658, 659, 127, 0]), (0, [0, 0, 356, 441, 660, 660, 661, 0, 662, 661, 443, 444, 445, 661, 660]), (7, [663, 0, 664, 665, 663, 663, 666, 0, 0, 666, 667, 668, 669, 666, 663]), (12, [155, 147, 670, 147, 0, 0, 671, 219, 448, 147, 147, 147, 0, 149, 128])]
private def br_4 : List (Nat × List Nat) := [(5, [672, 673, 674, 675, 676, 0, 0, 677, 678, 220, 679, 680, 681, 545, 0]), (13, [638, 682, 579, 130, 550, 0, 0, 641, 642, 643, 682, 131, 132, 0, 647]), (10, [683, 684, 0, 0, 685, 686, 687, 683, 683, 684, 0, 688, 689, 687, 690]), (3, [691, 692, 692, 0, 0, 693, 205, 691, 691, 692, 692, 0, 694, 205, 695]), (11, [696, 697, 697, 697, 0, 698, 214, 696, 696, 697, 697, 0, 0, 214, 699]), (14, [0, 653, 654, 655, 656, 656, 0, 134, 135, 700, 657, 658, 659, 136, 0]), (0, [0, 0, 356, 441, 660, 660, 661, 0, 662, 661, 443, 444, 445, 661, 660]), (7, [663, 0, 621, 665, 663, 663, 666, 0, 0, 666, 667, 668, 669, 666, 663]), (12, [155, 147, 701, 147, 0, 0, 671, 219, 448, 147, 147, 147, 0, 149, 137]), (5, [672, 673, 674, 675, 676, 0, 0, 677, 678, 702, 679, 680, 681, 545, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(118, 897), (8278, 23465), (8278, 17313), (119, 896), (119, 768), (8278, 24489), (8278, 23457), (8278, 21409), (118, 17281), (501, 7690), (16821, 7754), (16821, 15946), (8661, 24106), (16436, 8075), (16432, 8079), (16820, 7691), (16692, 7819), (24624, 8079), (1139, 6668), (1267, 6668), (501, 1538), (9331, 6668), (17523, 6668), (116, 1794), (120, 1794), (112, 7950), (8660, 24107), (8532, 24235), (2160, 1794), (4208, 1794), (8304, 7950), (16496, 7950)]
private def lf_1 : List (Nat × Nat) := [(1146, 901), (9306, 17317), (17467, 580), (1147, 900), (1147, 772), (1147, 516), (1147, 6660), (1147, 4612), (17467, 8772), (1146, 17285), (1395, 6668), (505, 1542), (1523, 6668), (2545, 1542), (4593, 1542), (9587, 6668), (17779, 6668), (115, 6668), (9300, 23467), (114, 6668), (243, 6668), (1140, 770), (501, 514), (9300, 23459), (9300, 21411), (8307, 6668), (16499, 6668), (3186, 909), (501, 1546), (3187, 524), (11346, 17325), (16821, 1610)]
private def lf_2 : List (Nat × Nat) := [(3187, 908), (3187, 780), (3187, 4620), (16821, 9802), (3186, 17293), (5234, 2957), (501, 3594), (5235, 2572), (13394, 19373), (16821, 3658), (5235, 2956), (5235, 2828), (16821, 11850), (5234, 19341), (16436, 8074), (16432, 8078), (16692, 7818), (24624, 8078), (8661, 7722), (52, 8074), (48, 8078), (308, 7818), (8240, 8078), (9307, 17316), (1083, 900), (1083, 772), (1083, 516), (1083, 7044), (1083, 4996), (1083, 17284), (53, 8074), (57, 1542)]
private def lf_3 : List (Nat × Nat) := [(49, 8078), (113, 8078), (309, 7818), (1081, 518), (2097, 1542), (4145, 1542), (8241, 8078), (16433, 8078), (116, 8074), (120, 1542), (112, 8078), (372, 7818), (1144, 518), (2160, 1542), (4208, 1542), (8304, 8078), (16496, 8078), (433, 1542), (441, 1542), (497, 1542), (1465, 518), (2481, 1542), (4529, 1542), (8625, 1542), (16817, 1542), (177, 1542), (185, 1542), (241, 1542), (1209, 518), (2225, 1542), (4273, 1542), (8369, 1542)]
private def lf_4 : List (Nat × Nat) := [(16561, 1542), (1075, 7052), (1139, 7052), (9426, 23085), (1331, 6796), (181, 1538), (9267, 7052), (17459, 7052), (181, 1546), (3123, 524), (11347, 17324), (3123, 588), (3123, 908), (3123, 780), (3123, 5004), (3123, 8780), (3123, 17356), (181, 3594), (5171, 2572), (13395, 19372), (5171, 2636), (5171, 2956), (5171, 2828), (5171, 10828), (5171, 19404), (437, 1538), (437, 1546), (437, 3594), (57, 1606), (49, 8142), (17594, 581), (1081, 582)]
private def lf_5 : List (Nat × Nat) := [(2097, 1606), (4145, 1606), (8241, 8142), (16433, 8142), (51, 8076), (59, 1540), (115, 8076), (179, 1540), (437, 514), (2099, 1540), (4147, 1540), (8243, 8076), (16435, 8076), (57, 1798), (1077, 770), (2097, 1798), (4145, 1798), (120, 1798), (2160, 1798), (4208, 1798), (177, 1798), (181, 770), (185, 1798), (241, 1798), (1205, 770), (2225, 1798), (4273, 1798), (8369, 1798), (16561, 1798), (307, 7820), (315, 1540), (371, 7820)]
private def lf_6 : List (Nat × Nat) := [(435, 1540), (2355, 1540), (4403, 1540), (8499, 7820), (16691, 7820), (1395, 6796), (9682, 23085), (9523, 6796), (17715, 6796), (3442, 653), (3379, 524), (11603, 17068), (3379, 588), (3379, 652), (3379, 4748), (3379, 8780), (3379, 17100), (5490, 2701), (5427, 2572), (13651, 19116), (5427, 2636), (5427, 2700), (5427, 10828), (5427, 19148), (57, 9798), (49, 16334), (17594, 8773), (1081, 8774), (2097, 9798), (4145, 9798), (16433, 16334), (1147, 7044)]
private def lf_7 : List (Nat × Nat) := [(1147, 4996), (1147, 17284), (117, 8074), (121, 1542), (373, 7818), (1145, 518), (2161, 1542), (4209, 1542), (8305, 8078), (16497, 8078), (1529, 518), (8689, 1542), (16881, 1542), (249, 1542), (176, 1542), (1273, 518), (2289, 1542), (4337, 1542), (8433, 1542), (16625, 1542), (245, 1538), (9331, 7052), (17523, 7052), (245, 1546), (180, 1611), (3187, 5004), (180, 9803), (3187, 17292), (245, 3594), (180, 3659), (180, 11851), (5235, 19340)]
private def lf_8 : List (Nat × Nat) := [(3250, 589), (3250, 8781), (5298, 2637), (5298, 10829), (16441, 1606), (1210, 581), (17465, 582), (18481, 1606), (20529, 1606), (123, 1540), (114, 8076), (243, 1540), (2163, 1540), (4211, 1540), (8307, 8076), (16499, 8076), (121, 1798), (1141, 770), (2161, 1798), (4209, 1798), (245, 770), (249, 1798), (176, 1798), (1269, 770), (2289, 1798), (4337, 1798), (8433, 1798), (16625, 1798), (379, 1540), (499, 1540), (2419, 1540), (4467, 1540)]
private def lf_9 : List (Nat × Nat) := [(8563, 7820), (16755, 7820), (9587, 6796), (17779, 6796), (3443, 524), (3506, 589), (3443, 652), (3443, 4748), (3506, 8781), (3443, 17036), (5491, 2572), (5554, 2637), (5491, 2700), (5554, 10829), (5491, 19084), (16441, 9798), (1210, 8773), (17465, 8774), (18481, 9798), (20529, 9798), (16436, 7946), (16432, 7950), (24624, 7950), (52, 7946), (48, 7950), (8240, 7950), (1075, 6924), (1139, 6924), (1203, 6924), (9267, 6924), (17459, 6924), (53, 7946)]
private def lf_10 : List (Nat × Nat) := [(57, 1794), (49, 7950), (113, 7950), (8533, 24234), (2097, 1794), (4145, 1794), (8241, 7950), (16433, 7950), (1083, 6916), (1083, 4868), (9554, 23085), (1457, 518), (51, 6924), (1077, 6922), (115, 6924), (179, 6924), (1077, 6914), (1077, 4866), (8243, 6924), (16435, 6924), (437, 1610), (3123, 4876), (437, 9802), (3123, 17292), (437, 3658), (437, 11850), (5171, 19340), (1267, 6924), (9331, 6924), (17523, 6924), (117, 7946), (121, 1794)]
private def lf_11 : List (Nat × Nat) := [(2161, 1794), (4209, 1794), (8305, 7950), (16497, 7950), (1147, 6916), (1147, 4868), (1521, 518), (1141, 6922), (114, 6924), (243, 6924), (1141, 6914), (1141, 4866), (8307, 6924), (16499, 6924), (436, 1611), (3187, 4876), (436, 9803), (436, 3659), (436, 11851), (304, 1542), (308, 1739), (308, 9931), (308, 3787), (308, 11979), (116, 7946), (9307, 17188), (1147, 17156), (241, 7950), (245, 7946), (8433, 7950), (16625, 7950), (9554, 23213)]
private def lf_12 : List (Nat × Nat) := [(115, 7948), (123, 1796), (114, 7948), (243, 7948), (2163, 1796), (4211, 1796), (8307, 7948), (16499, 7948), (371, 1540), (8563, 1540), (16755, 1540), (1140, 6922), (1140, 6914), (1140, 4866), (11347, 17196), (3187, 17164), (13395, 19244), (5235, 19212), (437, 24138), (52, 24523), (48, 24527), (436, 24139), (308, 24267), (8240, 24527), (8597, 24170), (8214, 961), (8212, 24555), (8216, 961), (8208, 24559), (8596, 24171), (8468, 24299), (9236, 961)]
private def lf_13 : List (Nat × Nat) := [(10256, 961), (12304, 961), (24981, 7786), (405, 24170), (22, 961), (20, 24555), (24, 961), (404, 24171), (276, 24299), (1044, 961), (2064, 961), (4112, 961), (16789, 7786), (16438, 961), (16436, 961), (16440, 961), (16432, 961), (469, 24106), (17460, 961), (18480, 961), (20528, 961), (24624, 961), (1115, 17316), (1115, 23460), (1115, 21412), (1147, 8708), (85, 24490), (113, 1542), (16566, 833), (16566, 577), (8305, 1542), (16497, 1542)]
private def lf_14 : List (Nat × Nat) := [(16433, 1606), (24625, 1606), (115, 1540), (114, 1540), (8307, 1540), (16499, 1540), (1115, 17188), (1115, 23332), (1115, 21284), (84, 24491), (80, 24495), (112, 1542), (16439, 960), (16439, 832), (16439, 576), (8304, 1542), (16496, 1542), (16561, 1606), (213, 24362), (16569, 1606), (16692, 705), (17593, 582), (18609, 1606), (20657, 1606), (24753, 1606), (116, 770), (112, 1798), (8304, 1798), (16496, 1798), (9307, 23460), (9307, 21412), (8277, 24490)]
private def lf_15 : List (Nat × Nat) := [(9307, 23332), (9307, 21284), (8276, 24491), (8405, 24362), (405, 32362), (22, 25569), (20, 32747), (24, 25569), (86, 25505), (404, 32363), (276, 32491), (1044, 25569), (2064, 25569), (4112, 25569), (16789, 15978), (9306, 23461), (9306, 21413), (16439, 9152), (16439, 9024), (16439, 8768), (118, 9089), (9242, 965), (8216, 1991), (119, 9088), (119, 8960), (119, 8704), (9240, 967), (10256, 1991), (12304, 1991), (118, 25473), (16817, 9798), (16825, 9798)]
private def lf_16 : List (Nat × Nat) := [(17849, 8774), (18865, 9798), (20913, 9798), (16438, 9153), (16436, 9153), (16440, 10183), (16432, 10183), (17460, 9153), (18480, 10183), (20528, 10183), (16433, 9798), (16566, 8769), (16566, 9025), (16561, 9798), (17722, 8901), (16569, 9798), (16692, 8897), (17593, 8774), (18609, 9798), (20657, 9798), (24624, 7694), (24624, 8143), (437, 32330), (54, 9153), (52, 32715), (56, 10183), (48, 32719), (436, 32331), (308, 32459), (1076, 9153), (2096, 10183), (4144, 10183)]
private def lf_17 : List (Nat × Nat) := [(497, 9734), (8216, 1987), (497, 1538), (9298, 23469), (8216, 18403), (16821, 9794), (8216, 24547), (8216, 22499), (8216, 18371), (10256, 1999), (497, 1550), (10256, 18415), (10256, 22511), (10256, 18383), (12304, 4047), (497, 3598), (12304, 20463), (12304, 20431), (8657, 24110), (8689, 7694), (8657, 7726)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 138 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 138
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

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_s1 12 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 12 7

private def g_s3 : Graph := extend g_s2 14 7

private def g_s4 : Graph := extend g_s3 5 0

private def g_s5 : Graph := extend g_s4 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 15 (extend g_s5 0 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 53) (b := 8074) sub' (by decide)
  · exact good_sound (a := 57) (b := 1542) sub' (by decide)
  · exact good_sound (a := 49) (b := 8078) sub' (by decide)
  · exact good_sound (a := 49) (b := 8078) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 309) (b := 7818) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_2
  · exact good_sound (a := 1081) (b := 518) sub' (by decide)
  · exact good_sound (a := 2097) (b := 1542) sub' (by decide)
  · exact good_sound (a := 4145) (b := 1542) sub' (by decide)
  · exact good_sound (a := 8241) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16433) (b := 8078) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 24 (extend g_s4 2 6) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s4 2 10

private def g_s7 : Graph := extend g_s6 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 27 (extend g_s7 0 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 53) (b := 8074) sub' (by decide)
  · exact good_sound (a := 57) (b := 1798) sub' (by decide)
  · exact good_sound (a := 49) (b := 8078) sub' (by decide)
  · exact good_sound (a := 49) (b := 8078) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 309) (b := 7818) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_4
  · exact good_sound (a := 1077) (b := 770) sub' (by decide)
  · exact good_sound (a := 2097) (b := 1798) sub' (by decide)
  · exact good_sound (a := 4145) (b := 1798) sub' (by decide)
  · exact good_sound (a := 8241) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16433) (b := 8078) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 51) (b := 8076) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 1540) sub' (by decide)
  · exact good_sound (a := 51) (b := 8076) sub' (by decide)
  · exact good_sound (a := 51) (b := 8076) sub' (by decide)
  · exact good_sound (a := 115) (b := 8076) sub' (by decide)
  · exact good_sound (a := 179) (b := 1540) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 437) (b := 514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2099) (b := 1540) sub' (by decide)
  · exact good_sound (a := 4147) (b := 1540) sub' (by decide)
  · exact good_sound (a := 8243) (b := 8076) sub' (by decide)
  · exact good_sound (a := 16435) (b := 8076) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 33 (extend g_s4 2 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1146) (b := 901) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9307) (b := 17316) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_3
  · exact good_sound (a := 1083) (b := 900) sub' (by decide)
  · exact good_sound (a := 1083) (b := 772) sub' (by decide)
  · exact good_sound (a := 1083) (b := 516) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 1083) (b := 7044) sub' (by decide)
  · exact good_sound (a := 1083) (b := 4996) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_5
  · exact good_sound (a := 1083) (b := 17284) sub' (by decide)

private def g_s8 : Graph := extend g_s3 5 7

private def g_s9 : Graph := extend g_s8 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 36 (extend g_s9 0 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 117) (b := 8074) sub' (by decide)
  · exact good_sound (a := 121) (b := 1542) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 373) (b := 7818) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_6
  · exact good_sound (a := 1145) (b := 518) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1542) sub' (by decide)
  · exact good_sound (a := 4209) (b := 1542) sub' (by decide)
  · exact good_sound (a := 8305) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16497) (b := 8078) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 45 (extend g_s8 2 6) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s8 2 10

private def g_s11 : Graph := extend g_s10 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 48 (extend g_s11 0 9) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 117) (b := 8074) sub' (by decide)
  · exact good_sound (a := 121) (b := 1798) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact good_sound (a := 113) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 373) (b := 7818) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_8
  · exact good_sound (a := 1141) (b := 770) sub' (by decide)
  · exact good_sound (a := 2161) (b := 1798) sub' (by decide)
  · exact good_sound (a := 4209) (b := 1798) sub' (by decide)
  · exact good_sound (a := 8305) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16497) (b := 8078) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 115) (b := 8076) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 123) (b := 1540) sub' (by decide)
  · exact good_sound (a := 114) (b := 8076) sub' (by decide)
  · exact good_sound (a := 114) (b := 8076) sub' (by decide)
  · exact good_sound (a := 114) (b := 8076) sub' (by decide)
  · exact good_sound (a := 243) (b := 1540) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 501) (b := 514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2163) (b := 1540) sub' (by decide)
  · exact good_sound (a := 4211) (b := 1540) sub' (by decide)
  · exact good_sound (a := 8307) (b := 8076) sub' (by decide)
  · exact good_sound (a := 16499) (b := 8076) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 54 (extend g_s8 2 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1146) (b := 901) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9307) (b := 17316) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_7
  · exact good_sound (a := 1147) (b := 900) sub' (by decide)
  · exact good_sound (a := 1147) (b := 772) sub' (by decide)
  · exact good_sound (a := 1147) (b := 516) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 1147) (b := 7044) sub' (by decide)
  · exact good_sound (a := 1147) (b := 4996) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_9
  · exact good_sound (a := 1147) (b := 17284) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 52) (b := 8074) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 48) (b := 8078) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 308) (b := 7818) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8240) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 16436) (b := 8074) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 16432) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16432) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 16692) (b := 7818) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 24624) (b := 8078) sub' (by decide)
  · exact absurd rfl hne

private def g_s12 : Graph := extend g_s1 12 8

private def g_s13 : Graph := extend g_s12 14 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 57 (extend g_s13 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 65 (extend g_s13 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 73 (extend g_s13 5 8) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 57 _ sub' cert_10
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 52) (b := 7946) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 48) (b := 7950) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 65 _ sub' cert_11
  · exact sound deg 5 73 _ sub' cert_12
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8661) (b := 7722) sub' (by decide)
  · exact good_sound (a := 8240) (b := 7950) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s14 : Graph := extend g_s12 14 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 82 (extend g_s14 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 90 (extend g_s14 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 91 (extend g_s14 10 12) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1139) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1139) (b := 6924) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1139) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1139) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1139) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1267) (b := 6924) sub' (by decide)
  · exact sound deg 6 82 _ sub' cert_13
  · exact good_sound (a := 501) (b := 1538) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 90 _ sub' cert_14
  · exact sound deg 2 91 _ sub' cert_15
  · exact good_sound (a := 9331) (b := 6924) sub' (by decide)
  · exact good_sound (a := 17523) (b := 6924) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 16436) (b := 7946) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 16432) (b := 7950) sub' (by decide)
  · exact good_sound (a := 16432) (b := 7950) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact node_14 deg sub'
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 8661) (b := 24106) sub' (by decide)
  · exact good_sound (a := 24624) (b := 7950) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 92 (extend g_s1 12 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 501) (b := 7690) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 501) (b := 7690) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16821) (b := 7754) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_12 deg sub'
  · exact good_sound (a := 501) (b := 7690) sub' (by decide)
  · exact good_sound (a := 501) (b := 7690) sub' (by decide)
  · exact good_sound (a := 501) (b := 7690) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16821) (b := 15946) sub' (by decide)
  · exact sound deg 2 92 _ sub' cert_16

private def g_s15 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 94 (extend g_s15 13 9) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8597) (b := 24170) sub' (by decide)
  · exact good_sound (a := 8214) (b := 961) sub' (by decide)
  · exact good_sound (a := 8212) (b := 24555) sub' (by decide)
  · exact good_sound (a := 8216) (b := 961) sub' (by decide)
  · exact good_sound (a := 8208) (b := 24559) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8596) (b := 24171) sub' (by decide)
  · exact good_sound (a := 8468) (b := 24299) sub' (by decide)
  · exact sound deg 6 94 _ sub' cert_17
  · exact good_sound (a := 9236) (b := 961) sub' (by decide)
  · exact good_sound (a := 10256) (b := 961) sub' (by decide)
  · exact good_sound (a := 12304) (b := 961) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24981) (b := 7786) sub' (by decide)

private def g_s16 : Graph := extend g_0 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 118 (extend g_s16 4 9) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 32362) sub' (by decide)
  · exact good_sound (a := 22) (b := 25569) sub' (by decide)
  · exact good_sound (a := 20) (b := 32747) sub' (by decide)
  · exact good_sound (a := 24) (b := 25569) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 86) (b := 25505) sub' (by decide)
  · exact good_sound (a := 404) (b := 32363) sub' (by decide)
  · exact good_sound (a := 276) (b := 32491) sub' (by decide)
  · exact sound deg 6 118 _ sub' cert_18
  · exact good_sound (a := 1044) (b := 25569) sub' (by decide)
  · exact good_sound (a := 2064) (b := 25569) sub' (by decide)
  · exact good_sound (a := 4112) (b := 25569) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16789) (b := 15978) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 118) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8278) (b := 23465) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 8278) (b := 17313) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 119) (b := 896) sub' (by decide)
  · exact good_sound (a := 119) (b := 768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8278) (b := 24489) sub' (by decide)
  · exact good_sound (a := 8278) (b := 23457) sub' (by decide)
  · exact good_sound (a := 8278) (b := 21409) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 118) (b := 17281) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29139

theorem PEqualNP.Outside.L_lib_29139 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29139.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
