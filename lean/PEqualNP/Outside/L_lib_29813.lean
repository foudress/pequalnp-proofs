import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29813

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [5, 12], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 13 ∧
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
  a.testBit 0 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [154, 1, 154, 0, 0, 63, 67, 154, 154, 155, 0, 103, 119, 133]), (12, [156, 2, 156, 42, 156, 0, 0, 156, 156, 157, 156, 156, 0, 62]), (13, [0, 158, 3, 159, 160, 161, 0, 9, 20, 162, 41, 163, 164, 0]), (9, [165, 0, 0, 166, 167, 168, 169, 165, 165, 0, 170, 171, 172, 4]), (1, [173, 0, 0, 0, 174, 5, 175, 176, 177, 178, 179, 180, 181, 6]), (3, [182, 182, 183, 0, 0, 0, 184, 185, 186, 187, 183, 188, 189, 183]), (3, [182, 182, 190, 0, 0, 0, 184, 185, 186, 187, 191, 188, 189, 7]), (5, [192, 8, 192, 192, 193, 0, 0, 192, 192, 194, 195, 196, 197, 0]), (6, [0, 0, 198, 199, 200, 201, 0, 202, 203, 204, 205, 206, 207, 208]), (0, [0, 0, 209, 210, 211, 212, 213, 0, 214, 215, 216, 217, 218, 10]), (9, [165, 0, 0, 219, 220, 221, 11, 222, 222, 0, 19, 223, 224, 222]), (6, [0, 0, 12, 225, 226, 227, 0, 202, 202, 202, 15, 228, 229, 202]), (1, [230, 0, 0, 0, 231, 13, 232, 233, 234, 235, 236, 237, 238, 14]), (3, [239, 239, 240, 0, 0, 0, 241, 242, 243, 244, 240, 245, 246, 240]), (5, [247, 247, 192, 247, 193, 0, 0, 248, 249, 250, 195, 196, 197, 0]), (2, [251, 251, 0, 0, 252, 253, 16, 254, 255, 256, 0, 257, 258, 259]), (1, [230, 0, 0, 0, 231, 17, 232, 260, 261, 235, 262, 237, 238, 18]), (3, [239, 239, 263, 0, 0, 0, 241, 264, 265, 266, 240, 267, 268, 240]), (5, [269, 269, 269, 269, 270, 0, 0, 271, 272, 273, 195, 274, 275, 0]), (2, [276, 276, 0, 0, 277, 253, 278, 259, 259, 259, 0, 279, 280, 259]), (7, [281, 0, 282, 283, 284, 285, 286, 0, 0, 21, 287, 288, 289, 22]), (9, [290, 0, 0, 291, 292, 293, 294, 222, 295, 0, 296, 297, 298, 295]), (9, [165, 0, 0, 291, 292, 293, 23, 222, 295, 0, 40, 297, 298, 295]), (0, [0, 0, 299, 300, 301, 302, 303, 0, 24, 304, 305, 306, 307, 32]), (6, [0, 0, 25, 308, 309, 310, 0, 202, 203, 203, 28, 311, 312, 203]), (1, [313, 0, 0, 0, 314, 26, 315, 316, 234, 317, 318, 319, 320, 27]), (3, [321, 321, 322, 0, 0, 0, 323, 324, 243, 325, 322, 326, 327, 322]), (5, [328, 328, 192, 328, 193, 0, 0, 329, 249, 330, 195, 196, 197, 0]), (2, [331, 331, 0, 0, 332, 333, 29, 334, 255, 256, 0, 335, 336, 337]), (1, [313, 0, 0, 0, 314, 30, 315, 316, 261, 317, 338, 319, 320, 31]), (3, [321, 321, 339, 0, 0, 0, 323, 340, 265, 266, 322, 341, 342, 322]), (5, [343, 343, 343, 343, 270, 0, 0, 344, 272, 273, 195, 274, 275, 0])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 33, 308, 309, 310, 0, 202, 203, 203, 36, 311, 312, 203]), (1, [313, 0, 0, 0, 314, 34, 315, 316, 234, 317, 318, 319, 320, 35]), (3, [321, 321, 322, 0, 0, 0, 323, 324, 243, 325, 322, 326, 327, 322]), (5, [328, 328, 192, 328, 193, 0, 0, 329, 249, 330, 195, 196, 197, 0]), (2, [331, 331, 0, 0, 332, 333, 37, 334, 255, 256, 0, 335, 336, 337]), (1, [313, 0, 0, 0, 314, 38, 315, 316, 261, 317, 338, 319, 320, 39]), (3, [321, 321, 339, 0, 0, 0, 323, 340, 265, 266, 322, 341, 342, 322]), (5, [343, 343, 343, 343, 270, 0, 0, 344, 272, 273, 195, 274, 275, 0]), (2, [345, 345, 0, 0, 346, 333, 347, 348, 337, 337, 0, 349, 350, 337]), (1, [351, 0, 0, 0, 352, 353, 354, 355, 356, 357, 358, 359, 360, 358]), (9, [165, 0, 0, 361, 361, 43, 44, 165, 165, 0, 51, 361, 361, 55]), (13, [0, 158, 168, 159, 159, 161, 0, 221, 293, 362, 168, 159, 159, 0]), (6, [0, 0, 45, 199, 199, 201, 0, 202, 203, 204, 48, 199, 199, 208]), (13, [0, 158, 169, 159, 159, 161, 0, 46, 47, 162, 169, 159, 159, 0]), (1, [230, 0, 0, 0, 363, 364, 232, 233, 234, 235, 236, 365, 366, 367]), (1, [313, 0, 0, 0, 368, 369, 315, 316, 234, 317, 318, 370, 371, 367]), (13, [0, 158, 169, 159, 159, 161, 0, 49, 50, 162, 169, 159, 159, 0]), (1, [230, 0, 0, 0, 363, 364, 232, 260, 261, 235, 262, 365, 366, 372]), (1, [313, 0, 0, 0, 368, 369, 315, 316, 261, 317, 338, 370, 371, 372]), (2, [373, 374, 0, 0, 52, 375, 374, 373, 373, 376, 0, 53, 54, 374]), (13, [0, 377, 170, 159, 159, 161, 0, 378, 379, 380, 381, 159, 159, 0]), (13, [0, 158, 170, 159, 159, 161, 0, 382, 383, 384, 385, 159, 159, 0]), (13, [0, 158, 170, 159, 159, 161, 0, 386, 387, 388, 389, 159, 159, 0]), (6, [0, 0, 56, 199, 199, 201, 0, 202, 203, 204, 59, 199, 199, 208]), (13, [0, 158, 57, 159, 159, 161, 0, 222, 295, 390, 58, 159, 159, 0]), (1, [391, 0, 0, 0, 392, 393, 175, 233, 234, 394, 395, 396, 397, 367]), (1, [391, 0, 0, 0, 398, 399, 354, 233, 234, 394, 395, 400, 401, 358]), (13, [0, 158, 60, 159, 159, 161, 0, 222, 295, 390, 61, 159, 159, 0]), (1, [391, 0, 0, 0, 392, 393, 175, 233, 234, 394, 179, 396, 397, 372]), (1, [402, 0, 0, 0, 398, 399, 354, 260, 261, 403, 358, 400, 401, 358]), (13, [0, 158, 404, 159, 160, 161, 0, 405, 406, 407, 408, 163, 164, 0]), (12, [156, 64, 156, 65, 156, 0, 0, 156, 156, 157, 156, 156, 0, 66])]
private def br_2 : List (Nat × List Nat) := [(13, [0, 158, 409, 410, 411, 412, 0, 413, 414, 415, 416, 411, 411, 0]), (13, [0, 158, 409, 417, 418, 412, 0, 413, 414, 415, 416, 418, 418, 0]), (13, [0, 158, 419, 417, 420, 421, 0, 422, 423, 424, 425, 426, 427, 0]), (12, [156, 68, 156, 83, 156, 0, 0, 156, 156, 157, 156, 156, 0, 102]), (6, [0, 0, 428, 429, 69, 430, 0, 431, 432, 433, 434, 72, 79, 435]), (3, [436, 436, 437, 0, 0, 0, 70, 438, 439, 440, 441, 442, 443, 71]), (5, [444, 444, 444, 444, 445, 0, 0, 446, 447, 448, 449, 450, 451, 0]), (5, [444, 444, 444, 444, 445, 0, 0, 446, 447, 448, 449, 450, 451, 0]), (4, [452, 452, 452, 452, 0, 0, 73, 453, 454, 455, 456, 0, 457, 78]), (5, [458, 458, 458, 458, 459, 0, 0, 460, 461, 462, 463, 74, 76, 0]), (3, [464, 464, 465, 0, 0, 0, 450, 466, 467, 468, 469, 75, 470, 450]), (13, [0, 471, 188, 472, 473, 474, 0, 475, 476, 477, 478, 474, 474, 0]), (3, [464, 464, 465, 0, 0, 0, 451, 466, 467, 468, 469, 77, 470, 451]), (11, [479, 480, 481, 482, 483, 0, 484, 485, 486, 487, 488, 0, 0, 484]), (13, [0, 471, 489, 472, 490, 412, 0, 491, 492, 493, 494, 495, 496, 0]), (5, [497, 497, 497, 497, 498, 0, 0, 499, 500, 501, 502, 503, 80, 0]), (3, [504, 504, 505, 0, 0, 0, 451, 506, 507, 508, 509, 81, 82, 451]), (11, [510, 510, 510, 510, 511, 0, 480, 512, 513, 514, 515, 0, 0, 480]), (13, [0, 471, 189, 472, 516, 517, 0, 518, 519, 520, 521, 522, 496, 0]), (6, [0, 0, 428, 84, 88, 430, 0, 431, 432, 433, 434, 91, 98, 435]), (1, [523, 0, 0, 0, 85, 524, 367, 525, 526, 527, 372, 86, 87, 367]), (13, [0, 471, 392, 472, 472, 412, 0, 363, 368, 528, 398, 472, 472, 0]), (13, [0, 471, 396, 472, 472, 412, 0, 365, 370, 529, 400, 472, 472, 0]), (13, [0, 471, 397, 472, 472, 412, 0, 366, 371, 530, 401, 472, 472, 0]), (3, [436, 436, 437, 0, 0, 0, 89, 438, 439, 440, 441, 442, 443, 90]), (5, [444, 444, 444, 444, 445, 0, 0, 446, 447, 448, 449, 450, 451, 0]), (5, [444, 444, 444, 444, 445, 0, 0, 446, 447, 448, 449, 450, 451, 0]), (4, [452, 452, 452, 452, 0, 0, 92, 453, 454, 455, 456, 0, 457, 97]), (5, [458, 458, 458, 458, 459, 0, 0, 460, 461, 462, 463, 93, 95, 0]), (1, [523, 0, 0, 0, 531, 524, 196, 525, 526, 527, 274, 94, 532, 196]), (13, [0, 533, 396, 472, 472, 474, 0, 365, 370, 529, 400, 474, 474, 0]), (3, [464, 464, 465, 0, 0, 0, 451, 466, 467, 468, 469, 96, 470, 451])]
private def br_3 : List (Nat × List Nat) := [(11, [479, 480, 481, 482, 483, 0, 484, 485, 486, 487, 488, 0, 0, 484]), (13, [0, 471, 489, 472, 490, 412, 0, 491, 492, 493, 494, 472, 472, 0]), (5, [497, 497, 497, 497, 498, 0, 0, 499, 500, 501, 502, 503, 99, 0]), (3, [504, 504, 505, 0, 0, 0, 451, 506, 507, 508, 509, 100, 101, 451]), (11, [510, 510, 510, 510, 511, 0, 480, 512, 513, 514, 515, 0, 0, 480]), (13, [0, 471, 189, 472, 516, 517, 0, 518, 519, 520, 521, 522, 472, 0]), (13, [0, 471, 404, 472, 420, 421, 0, 405, 406, 407, 408, 426, 427, 0]), (12, [156, 104, 156, 111, 156, 0, 0, 156, 156, 157, 156, 156, 0, 118]), (4, [534, 105, 534, 106, 0, 0, 107, 534, 534, 535, 534, 0, 108, 109]), (6, [0, 0, 536, 537, 538, 539, 0, 540, 541, 542, 543, 452, 544, 545]), (6, [0, 0, 536, 429, 546, 539, 0, 540, 541, 542, 543, 452, 544, 545]), (13, [0, 547, 548, 549, 550, 551, 0, 552, 553, 554, 555, 474, 556, 0]), (13, [0, 158, 557, 558, 550, 559, 0, 560, 561, 562, 563, 564, 565, 0]), (13, [0, 158, 489, 410, 490, 412, 0, 491, 492, 493, 494, 110, 565, 0]), (3, [566, 566, 567, 0, 0, 0, 568, 569, 570, 571, 572, 573, 522, 573]), (4, [534, 112, 534, 113, 0, 0, 114, 534, 534, 535, 534, 0, 115, 116]), (13, [0, 158, 574, 575, 576, 577, 0, 578, 579, 580, 581, 582, 583, 0]), (13, [0, 158, 574, 417, 584, 577, 0, 578, 579, 580, 581, 582, 583, 0]), (13, [0, 547, 548, 549, 576, 551, 0, 552, 553, 554, 555, 474, 556, 0]), (13, [0, 158, 557, 417, 585, 559, 0, 560, 561, 562, 563, 564, 585, 0]), (13, [0, 158, 489, 417, 490, 412, 0, 491, 492, 493, 494, 117, 585, 0]), (3, [566, 566, 567, 0, 0, 0, 568, 569, 570, 571, 572, 586, 522, 586]), (13, [0, 158, 587, 417, 420, 421, 0, 588, 589, 590, 591, 426, 427, 0]), (12, [592, 120, 592, 126, 156, 0, 0, 592, 592, 157, 592, 156, 0, 132]), (11, [593, 121, 593, 122, 593, 0, 123, 593, 593, 594, 593, 0, 0, 124]), (6, [0, 0, 595, 596, 597, 598, 0, 599, 600, 601, 602, 603, 511, 604]), (6, [0, 0, 595, 596, 596, 598, 0, 599, 600, 601, 602, 596, 511, 604]), (13, [0, 605, 606, 607, 608, 609, 0, 610, 611, 612, 613, 614, 615, 0]), (13, [0, 158, 616, 607, 617, 412, 0, 618, 619, 620, 621, 622, 125, 0]), (3, [623, 623, 624, 0, 0, 0, 625, 626, 627, 628, 629, 573, 630, 630]), (11, [593, 127, 593, 128, 593, 0, 129, 593, 593, 594, 593, 0, 0, 130]), (13, [0, 158, 631, 632, 633, 634, 0, 635, 636, 637, 638, 639, 640, 0])]
private def br_4 : List (Nat × List Nat) := [(13, [0, 158, 631, 417, 641, 634, 0, 635, 636, 637, 638, 641, 640, 0]), (13, [0, 605, 606, 642, 633, 609, 0, 610, 611, 612, 613, 639, 615, 0]), (13, [0, 158, 616, 417, 617, 412, 0, 618, 619, 620, 621, 622, 131, 0]), (3, [623, 623, 624, 0, 0, 0, 625, 626, 627, 628, 629, 586, 643, 643]), (13, [0, 158, 644, 417, 420, 421, 0, 645, 646, 647, 648, 426, 427, 0]), (12, [156, 134, 156, 146, 156, 0, 0, 156, 156, 157, 156, 156, 0, 153]), (13, [0, 158, 649, 410, 135, 412, 0, 650, 651, 652, 653, 144, 145, 0]), (1, [654, 0, 0, 0, 655, 136, 656, 657, 658, 659, 660, 661, 662, 655]), (3, [663, 663, 664, 0, 0, 0, 665, 666, 667, 668, 669, 473, 516, 137]), (2, [670, 670, 0, 0, 138, 671, 672, 673, 674, 675, 0, 676, 677, 141]), (5, [678, 139, 678, 140, 678, 0, 0, 678, 678, 679, 445, 680, 681, 0]), (6, [0, 0, 682, 683, 684, 430, 0, 685, 686, 687, 688, 684, 684, 684]), (6, [0, 0, 198, 689, 444, 430, 0, 247, 328, 690, 205, 444, 444, 444]), (5, [445, 142, 445, 143, 445, 0, 0, 445, 445, 691, 445, 450, 451, 0]), (6, [0, 0, 682, 683, 684, 430, 0, 685, 686, 687, 688, 684, 684, 684]), (6, [0, 0, 198, 429, 444, 430, 0, 247, 328, 690, 205, 444, 444, 444]), (3, [566, 566, 567, 0, 0, 0, 568, 569, 570, 571, 572, 573, 522, 573]), (3, [623, 623, 624, 0, 0, 0, 625, 626, 627, 628, 629, 573, 630, 630]), (13, [0, 158, 649, 417, 147, 412, 0, 650, 651, 652, 653, 151, 152, 0]), (1, [692, 0, 0, 0, 148, 693, 694, 695, 696, 697, 372, 698, 699, 367]), (3, [663, 663, 664, 0, 0, 0, 665, 666, 667, 668, 669, 473, 516, 149]), (5, [700, 150, 700, 700, 445, 0, 0, 700, 700, 701, 702, 450, 451, 0]), (6, [0, 0, 198, 703, 444, 430, 0, 247, 328, 690, 205, 444, 444, 444]), (3, [566, 566, 567, 0, 0, 0, 568, 569, 570, 571, 572, 586, 522, 586]), (3, [623, 623, 624, 0, 0, 0, 625, 626, 627, 628, 629, 586, 643, 643]), (13, [0, 158, 649, 417, 420, 421, 0, 650, 651, 652, 653, 426, 427, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(1413, 14458), (1925, 14458), (7573, 8298), (8085, 8298), (7637, 8234), (1031, 14392), (1031, 14384), (1031, 8224), (7637, 8746), (1031, 14368), (1031, 12320), (897, 15486), (1017, 9222), (1009, 9222), (993, 15390), (961, 15422), (8145, 8236), (3041, 9222), (5057, 11326), (3, 15420), (6163, 9260), (67, 15420), (131, 15420), (771, 15420), (515, 15420), (1027, 14396), (6147, 9276), (4099, 11324), (11, 15412), (99, 9228), (75, 15412), (139, 15412)]
private def lf_1 : List (Nat × Nat) := [(779, 15412), (523, 15412), (6155, 9268), (4107, 11316), (397, 8258), (1421, 8258), (429, 8258), (445, 8258), (957, 8258), (1469, 8258), (2493, 8258), (4541, 8258), (43, 15444), (1031, 14456), (1031, 14448), (1031, 8288), (1031, 9152), (1031, 9024), (1031, 8768), (47, 15440), (1031, 14432), (1031, 12384), (1031, 8256), (7253, 9130), (121, 10118), (113, 10118), (97, 16286), (65, 16318), (7509, 8362), (7765, 8362), (7249, 9134), (2145, 10118)]
private def lf_2 : List (Nat × Nat) := [(4161, 12222), (1031, 15288), (1031, 15280), (1031, 9120), (1031, 9088), (1031, 15264), (1031, 13216), (1031, 15352), (1031, 15344), (1031, 9184), (1031, 15328), (1031, 13280), (3, 16380), (6163, 10220), (67, 16316), (131, 15484), (771, 15484), (515, 15868), (1027, 15356), (6147, 10236), (4099, 12284), (11, 16372), (99, 10124), (75, 16308), (139, 15476), (779, 15476), (523, 15860), (6155, 10228), (4107, 12276), (43, 16340), (171, 15444), (811, 15444)]
private def lf_3 : List (Nat × Nat) := [(555, 15828), (7, 16376), (6167, 10216), (6171, 9124), (135, 15480), (263, 15480), (519, 15480), (6151, 10232), (4103, 12280), (123, 9092), (131, 15480), (771, 15480), (1027, 15292), (15, 16368), (143, 15472), (271, 15472), (527, 15472), (6159, 10224), (4111, 12272), (47, 16336), (445, 9282), (175, 15440), (303, 15440), (559, 15440), (2493, 9282), (4541, 9282), (7, 16312), (6167, 10152), (71, 16312), (6151, 10168), (4103, 12216), (129, 16254)]
private def lf_4 : List (Nat × Nat) := [(7381, 9002), (249, 9990), (241, 9990), (225, 16158), (193, 16190), (7377, 9006), (2273, 9990), (4289, 12094), (641, 15742), (1031, 15160), (1031, 15152), (1031, 8992), (705, 15678), (1031, 8960), (7889, 8492), (1031, 15136), (1031, 13088), (7253, 9002), (121, 9990), (113, 9990), (97, 16158), (65, 16190), (577, 15678), (7249, 9006), (2145, 9990), (4161, 12094), (1031, 15224), (1031, 15216), (1031, 9056), (1031, 15200), (1031, 13152), (3, 16252)]
private def lf_5 : List (Nat × Nat) := [(6163, 10092), (67, 16188), (131, 16252), (515, 15740), (1027, 15228), (6147, 10108), (4099, 12156), (11, 16244), (99, 9996), (75, 16180), (139, 16244), (523, 15732), (6155, 10100), (4107, 12148), (43, 16212), (171, 16212), (555, 15700), (7, 16248), (6167, 10088), (6171, 8996), (135, 16248), (6151, 10104), (4103, 12152), (123, 8964), (1027, 15164), (15, 16240), (143, 16240), (6159, 10096), (4111, 12144), (47, 16208), (175, 16208), (7, 16184)]
private def lf_6 : List (Nat × Nat) := [(6167, 10024), (71, 16184), (135, 16184), (6151, 10040), (4103, 12088), (3, 15416), (6163, 9256), (6621, 9250), (67, 15416), (131, 15416), (771, 15416), (515, 15416), (509, 9218), (6147, 9272), (4099, 11320), (7065, 9286), (1031, 8736), (6227, 10156), (99, 16284), (6211, 10172), (4163, 12220), (6557, 8258), (6227, 10028), (99, 16156), (6211, 10044), (4163, 12092), (6557, 9282), (389, 14458), (8089, 8262), (8089, 8294), (901, 14458), (6613, 8234)]
private def lf_7 : List (Nat × Nat) := [(6231, 10152), (6231, 10024), (6231, 9768), (6231, 9256), (6215, 10168), (6215, 10040), (6215, 9784), (6215, 9272), (4167, 12216), (4167, 12088), (4167, 11832), (4167, 11320), (1031, 8704), (3, 15484), (6227, 9260), (99, 15388), (515, 15484), (1027, 14460), (6211, 9276), (4163, 11324), (6227, 9256), (99, 15384), (6211, 9272), (4163, 11320), (3, 15480), (515, 15480), (107, 15380), (107, 16276), (107, 16148), (107, 15892), (111, 15376), (6171, 9252)]
private def lf_8 : List (Nat × Nat) := [(7191, 8232), (1509, 14362), (6175, 8224), (6171, 10148), (6171, 10020), (6171, 9764), (6175, 9248), (7255, 8232), (1127, 14360), (6235, 9252), (111, 14352), (6239, 8224), (6235, 10148), (6235, 10020), (6235, 9764), (6239, 9248), (127, 14336), (127, 12288), (6171, 9284), (7191, 8296), (6175, 8288), (6171, 10180), (6171, 10052), (6171, 9796), (6175, 9280), (6175, 8256), (11, 14448), (15, 14448), (143, 14448), (271, 14448), (527, 14448), (1039, 14448)]
private def lf_9 : List (Nat × Nat) := [(6159, 8304), (4111, 10352), (47, 14416), (1461, 8266), (175, 14416), (303, 14416), (559, 14416), (1071, 14416), (3509, 8266), (5557, 8266), (31, 14432), (159, 14432), (287, 14432), (543, 14432), (1055, 14432), (4127, 10336), (47, 14400), (63, 14400), (191, 14400), (319, 14400), (575, 14400), (1087, 14400), (11, 14432), (15, 14432), (143, 14432), (271, 14432), (527, 14432), (1039, 14432), (4111, 10336), (1477, 14394), (1095, 14392), (6159, 8240)]
private def lf_10 : List (Nat × Nat) := [(95, 14368), (6155, 10164), (6155, 10036), (6155, 9780), (6159, 9264), (3477, 12394), (5557, 10314), (4155, 11332), (5175, 10312), (4143, 10320), (4159, 10304), (4155, 12228), (4155, 12100), (4155, 11844), (4159, 11328), (107, 9236), (111, 8208), (107, 10132), (107, 10004), (107, 9748), (111, 9232), (1095, 14368), (1095, 12320), (47, 12352), (63, 12352), (191, 12352), (319, 12352), (575, 12352), (1087, 12352), (2111, 12352), (11, 12384), (15, 12384)]
private def lf_11 : List (Nat × Nat) := [(143, 12384), (271, 12384), (527, 12384), (1039, 12384), (2063, 12384), (2079, 12384), (2207, 12384), (2335, 12384), (2591, 12384), (3103, 12384), (4111, 10288), (4111, 8224), (4107, 12212), (4107, 12084), (4107, 11828), (4111, 11312), (4111, 10272), (3, 14456), (6557, 8290), (131, 14456), (771, 14456), (515, 14456), (6227, 9772), (6211, 9788), (4163, 11836), (2477, 8274), (2493, 12354), (477, 14370), (1429, 8298), (1941, 8298), (27, 15460), (1047, 8296)]
private def lf_12 : List (Nat × Nat) := [(7175, 8304), (31, 8288), (27, 16356), (27, 16228), (27, 15972), (31, 15456), (31, 12384), (31, 8256), (7175, 8312), (1493, 8234), (91, 15396), (1111, 8232), (7175, 8240), (95, 8224), (91, 16292), (91, 16164), (91, 15908), (95, 15392), (95, 12320), (4123, 11300), (5143, 8232), (4127, 8224), (4123, 12196), (4123, 12068), (4123, 11812), (4127, 11296), (4127, 10272), (3557, 12314), (11, 14368), (15, 14368), (79, 14368), (143, 14368)]
private def lf_13 : List (Nat × Nat) := [(271, 14368), (527, 14368), (1039, 14368), (1525, 14346), (27, 15396), (1047, 8232), (7239, 8240), (31, 8224), (27, 16292), (27, 16164), (27, 15908), (31, 15392), (31, 14368), (31, 12320), (3175, 8216), (3175, 12312), (1143, 14344), (123, 15364), (123, 16260), (123, 16132), (123, 15876), (127, 15360), (5509, 10362), (3477, 8298), (3989, 8298), (2075, 13412), (5127, 10360), (5127, 10352), (2079, 8288), (2075, 14308), (2075, 14180), (2075, 13924)]
private def lf_14 : List (Nat × Nat) := [(2079, 13408), (5127, 10336), (2079, 8256), (3541, 8234), (2139, 13348), (5127, 10296), (5127, 10288), (2143, 8224), (2139, 14244), (2139, 14116), (2139, 13860), (2143, 13344), (5127, 10272), (2143, 12320), (107, 11284), (111, 10256), (107, 12180), (107, 12052), (107, 11796), (111, 11280), (127, 10240), (11, 12320), (15, 12320), (79, 12320), (143, 12320), (271, 12320), (527, 12320), (1039, 12320), (1525, 12298), (2075, 13348), (3095, 8232), (5191, 10288)]
private def lf_15 : List (Nat × Nat) := [(2079, 8224), (2075, 14244), (2075, 14116), (2075, 13860), (2079, 13344), (5191, 10272), (2079, 12320), (5191, 10296), (3159, 8232), (1143, 12296), (123, 13316), (123, 14212), (123, 14084), (123, 13828), (127, 13312), (123, 9220), (123, 10116), (123, 9988), (123, 9732), (127, 9216), (3, 14384), (493, 14354), (67, 14384), (131, 14384), (771, 14384), (515, 14384), (493, 15378), (6147, 8240), (4099, 10288), (11, 14384), (15, 14384), (79, 14384)]
private def lf_16 : List (Nat × Nat) := [(143, 14384), (271, 14384), (527, 14384), (1039, 14384), (7, 14384), (485, 14362), (71, 14384), (135, 14384), (263, 14384), (519, 14384), (6151, 8240), (4103, 10288), (437, 8266), (949, 8266), (2485, 8266), (4533, 8266), (35, 15452), (35, 14424), (35, 14416), (35, 16348), (35, 16220), (35, 15964), (35, 15448), (6167, 8296), (43, 15956), (1973, 8266), (3, 14392), (99, 14360), (67, 14392), (131, 14392), (771, 14392), (515, 14392)]
private def lf_17 : List (Nat × Nat) := [(6211, 8240), (4163, 10288), (429, 14418), (941, 14418), (1453, 14418), (1079, 8264)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 154 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 154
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

private def g_s2 : Graph := extend g_s1 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 13 2) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 10 (extend g_s3 0 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7253) (b := 9130) sub' (by decide)
  · exact good_sound (a := 121) (b := 10118) sub' (by decide)
  · exact good_sound (a := 113) (b := 10118) sub' (by decide)
  · exact good_sound (a := 97) (b := 16286) sub' (by decide)
  · exact good_sound (a := 65) (b := 16318) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7509) (b := 8362) sub' (by decide)
  · exact good_sound (a := 7765) (b := 8362) sub' (by decide)
  · exact good_sound (a := 7249) (b := 9134) sub' (by decide)
  · exact good_sound (a := 2145) (b := 10118) sub' (by decide)
  · exact good_sound (a := 4161) (b := 12222) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_1

private def g_s4 : Graph := extend g_s2 13 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 21 (extend g_s4 7 9) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 7 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 23 (extend g_s5 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 40 (extend g_s5 9 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1031) (b := 15160) sub' (by decide)
  · exact good_sound (a := 1031) (b := 15152) sub' (by decide)
  · exact good_sound (a := 1031) (b := 8992) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_3
  · exact good_sound (a := 1031) (b := 9088) sub' (by decide)
  · exact good_sound (a := 1031) (b := 8960) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 40 _ sub' cert_4
  · exact good_sound (a := 1031) (b := 15136) sub' (by decide)
  · exact good_sound (a := 1031) (b := 13088) sub' (by decide)
  · exact good_sound (a := 1031) (b := 8960) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7381) (b := 9002) sub' (by decide)
  · exact good_sound (a := 249) (b := 9990) sub' (by decide)
  · exact good_sound (a := 241) (b := 9990) sub' (by decide)
  · exact good_sound (a := 225) (b := 16158) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 21 _ sub' cert_2
  · exact good_sound (a := 7377) (b := 9006) sub' (by decide)
  · exact good_sound (a := 2273) (b := 9990) sub' (by decide)
  · exact good_sound (a := 4289) (b := 12094) sub' (by decide)
  · exact node_5 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 41 (extend g_s2 13 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7637) (b := 8234) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 1031) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1031) (b := 14384) sub' (by decide)
  · exact good_sound (a := 1031) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 7637) (b := 8746) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_5
  · exact good_sound (a := 1031) (b := 14368) sub' (by decide)
  · exact good_sound (a := 1031) (b := 12320) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 42 (extend g_s1 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 62 (extend g_s1 12 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact sound deg 5 42 _ sub' cert_6
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 8085) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 62 _ sub' cert_7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 63 (extend g_0 10 5) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_0 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 68 (extend g_s6 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 83 (extend g_s6 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 102 (extend g_s6 12 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact sound deg 6 68 _ sub' cert_9
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact sound deg 6 83 _ sub' cert_10
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 8085) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 102 _ sub' cert_11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 103 (extend g_0 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 119 (extend g_0 10 12) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_0 10 13

private def g_s8 : Graph := extend g_s7 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 135 (extend g_s8 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 144 (extend g_s8 13 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 145 (extend g_s8 13 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7637) (b := 8234) sub' (by decide)
  · exact good_sound (a := 123) (b := 9220) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8232) sub' (by decide)
  · exact sound deg 6 135 _ sub' cert_14
  · exact good_sound (a := 6175) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 123) (b := 10116) sub' (by decide)
  · exact good_sound (a := 123) (b := 9988) sub' (by decide)
  · exact good_sound (a := 123) (b := 9732) sub' (by decide)
  · exact good_sound (a := 127) (b := 9216) sub' (by decide)
  · exact sound deg 2 144 _ sub' cert_15
  · exact sound deg 2 145 _ sub' cert_16
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 146 (extend g_s7 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 153 (extend g_s7 12 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact sound deg 6 146 _ sub' cert_17
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 8085) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact good_sound (a := 7573) (b := 8298) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 153 _ sub' cert_18

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1413) (b := 14458) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1413) (b := 14458) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 63 _ sub' cert_8
  · exact node_6 deg sub'
  · exact good_sound (a := 1413) (b := 14458) sub' (by decide)
  · exact good_sound (a := 1413) (b := 14458) sub' (by decide)
  · exact good_sound (a := 1925) (b := 14458) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 5 103 _ sub' cert_12
  · exact sound deg 5 119 _ sub' cert_13
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29813

theorem PEqualNP.Outside.L_lib_29813 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [5, 12], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29813.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
