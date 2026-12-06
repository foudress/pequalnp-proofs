import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30103

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 13], [1, 8], [1, 2], [2, 3], [4, 5], [5, 12], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 8 ∧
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
  a.testBit 2 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [164, 0, 0, 165, 1, 166, 38, 167, 0, 168, 169, 103, 125, 155]), (10, [2, 170, 171, 171, 0, 0, 172, 3, 12, 173, 0, 174, 175, 176]), (5, [0, 177, 178, 178, 179, 0, 0, 180, 179, 181, 178, 179, 179, 182]), (5, [0, 177, 178, 178, 183, 0, 0, 4, 183, 181, 178, 183, 183, 182]), (0, [0, 0, 184, 5, 185, 186, 185, 0, 185, 9, 11, 185, 185, 185]), (2, [187, 188, 0, 0, 0, 189, 190, 191, 6, 192, 193, 194, 195, 196]), (9, [7, 197, 0, 0, 198, 199, 200, 201, 197, 0, 202, 203, 204, 205]), (13, [0, 0, 206, 206, 206, 206, 206, 207, 208, 8, 209, 210, 211, 0]), (1, [212, 0, 0, 213, 214, 215, 216, 217, 218, 0, 219, 220, 221, 222]), (1, [10, 0, 0, 223, 224, 225, 226, 227, 228, 0, 229, 230, 231, 232]), (13, [0, 0, 233, 233, 233, 233, 233, 234, 235, 212, 236, 237, 238, 0]), (3, [239, 240, 241, 0, 0, 242, 243, 244, 245, 246, 0, 247, 248, 249]), (5, [0, 177, 178, 178, 250, 0, 0, 13, 21, 181, 178, 251, 252, 182]), (0, [0, 0, 253, 14, 185, 253, 185, 0, 185, 18, 20, 185, 185, 185]), (2, [187, 188, 0, 0, 0, 189, 190, 191, 15, 192, 193, 194, 195, 196]), (9, [16, 197, 0, 0, 198, 199, 200, 201, 197, 0, 254, 203, 204, 205]), (7, [255, 0, 256, 256, 256, 256, 257, 0, 0, 17, 258, 259, 260, 261]), (1, [262, 0, 0, 263, 214, 215, 216, 217, 218, 0, 264, 220, 221, 222]), (1, [19, 0, 0, 265, 224, 225, 226, 227, 228, 0, 266, 230, 231, 232]), (7, [255, 0, 267, 267, 267, 267, 257, 0, 0, 262, 268, 269, 270, 261]), (3, [239, 240, 241, 0, 0, 242, 243, 244, 245, 246, 0, 247, 248, 249]), (3, [271, 272, 273, 0, 0, 22, 274, 275, 30, 276, 0, 277, 278, 279]), (7, [255, 0, 255, 23, 255, 255, 257, 0, 0, 27, 280, 281, 282, 261]), (9, [24, 283, 0, 0, 284, 285, 286, 26, 283, 0, 287, 288, 289, 290]), (13, [0, 0, 206, 206, 206, 206, 206, 291, 292, 25, 209, 210, 211, 0]), (1, [212, 0, 0, 293, 294, 295, 296, 297, 298, 0, 299, 300, 301, 302]), (13, [0, 0, 303, 303, 303, 303, 303, 304, 292, 305, 306, 307, 308, 0]), (1, [28, 0, 0, 263, 309, 310, 311, 29, 312, 0, 313, 314, 315, 316]), (13, [0, 0, 233, 233, 233, 233, 233, 317, 292, 212, 236, 237, 238, 0]), (13, [0, 0, 318, 318, 318, 318, 318, 304, 292, 297, 319, 320, 321, 0]), (7, [255, 0, 255, 31, 255, 255, 257, 0, 0, 35, 322, 281, 282, 261]), (9, [32, 283, 0, 0, 323, 285, 286, 34, 283, 0, 287, 288, 289, 290])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 0, 206, 206, 206, 206, 206, 291, 235, 33, 209, 210, 211, 0]), (1, [212, 0, 0, 293, 324, 295, 296, 297, 298, 0, 299, 300, 301, 302]), (13, [0, 0, 303, 303, 303, 303, 303, 234, 235, 325, 306, 307, 308, 0]), (1, [36, 0, 0, 263, 326, 310, 311, 37, 312, 0, 313, 314, 315, 316]), (13, [0, 0, 233, 233, 233, 233, 233, 317, 235, 212, 236, 237, 238, 0]), (13, [0, 0, 318, 318, 318, 318, 318, 234, 235, 297, 319, 320, 321, 0]), (5, [0, 327, 328, 328, 328, 0, 0, 39, 78, 329, 330, 331, 332, 333]), (12, [40, 334, 335, 335, 335, 0, 0, 41, 42, 336, 337, 335, 0, 338]), (13, [0, 0, 339, 340, 235, 341, 342, 343, 342, 344, 345, 346, 347, 0]), (0, [0, 0, 348, 349, 185, 350, 351, 0, 351, 352, 353, 354, 355, 351]), (11, [43, 356, 357, 357, 357, 0, 44, 55, 56, 358, 359, 0, 0, 360]), (13, [0, 0, 339, 361, 235, 362, 342, 343, 342, 363, 364, 346, 347, 0]), (13, [0, 0, 365, 45, 235, 48, 342, 343, 342, 50, 53, 346, 347, 0]), (10, [46, 366, 367, 367, 0, 0, 368, 369, 368, 370, 0, 371, 372, 373]), (0, [0, 0, 374, 375, 185, 47, 351, 0, 351, 376, 377, 354, 355, 351]), (9, [206, 200, 0, 0, 198, 378, 200, 379, 200, 0, 380, 203, 204, 200]), (10, [381, 382, 383, 383, 0, 0, 49, 384, 385, 386, 0, 387, 388, 389]), (0, [0, 0, 390, 375, 185, 390, 351, 0, 351, 376, 377, 354, 355, 351]), (10, [51, 366, 367, 367, 0, 0, 391, 392, 391, 370, 0, 393, 394, 389]), (0, [0, 0, 374, 376, 185, 52, 351, 0, 351, 376, 377, 354, 355, 351]), (1, [212, 0, 0, 395, 214, 396, 216, 397, 216, 0, 398, 220, 221, 216]), (3, [399, 240, 241, 0, 0, 400, 54, 401, 402, 246, 0, 403, 404, 405]), (0, [0, 0, 406, 407, 185, 406, 351, 0, 351, 408, 409, 354, 355, 351]), (0, [0, 0, 348, 410, 185, 411, 351, 0, 351, 412, 413, 354, 355, 351]), (0, [0, 0, 348, 57, 185, 60, 351, 0, 351, 73, 75, 354, 355, 351]), (9, [58, 200, 0, 0, 198, 199, 200, 379, 200, 0, 414, 203, 204, 200]), (10, [375, 366, 415, 415, 0, 0, 375, 59, 375, 370, 0, 416, 417, 389]), (13, [0, 0, 206, 206, 206, 206, 418, 419, 418, 392, 420, 421, 422, 0]), (10, [61, 382, 383, 383, 0, 0, 390, 423, 390, 386, 0, 424, 425, 426]), (2, [427, 428, 0, 0, 0, 427, 429, 430, 62, 431, 432, 71, 433, 434]), (3, [63, 435, 436, 0, 0, 67, 406, 437, 406, 438, 0, 439, 440, 441]), (9, [64, 442, 0, 0, 443, 66, 442, 444, 442, 0, 445, 446, 447, 442])]
private def br_2 : List (Nat × List Nat) := [(13, [0, 0, 206, 206, 448, 449, 450, 451, 450, 65, 399, 452, 453, 0]), (1, [212, 0, 0, 395, 454, 455, 456, 457, 456, 0, 458, 459, 460, 456]), (13, [0, 0, 461, 461, 448, 449, 450, 451, 450, 462, 399, 452, 453, 0]), (9, [68, 200, 0, 0, 443, 70, 200, 379, 200, 0, 445, 203, 204, 200]), (13, [0, 0, 206, 206, 206, 206, 418, 419, 418, 69, 209, 421, 422, 0]), (1, [212, 0, 0, 395, 454, 455, 216, 397, 216, 0, 398, 220, 221, 216]), (13, [0, 0, 461, 461, 461, 381, 418, 419, 418, 463, 464, 421, 422, 0]), (4, [72, 465, 466, 467, 0, 0, 468, 469, 468, 470, 471, 0, 472, 473]), (13, [0, 0, 474, 475, 476, 477, 478, 479, 478, 480, 481, 482, 483, 0]), (1, [74, 0, 0, 484, 224, 225, 226, 485, 226, 0, 486, 230, 231, 226]), (13, [0, 0, 233, 233, 233, 233, 342, 343, 342, 212, 236, 346, 347, 0]), (3, [76, 240, 241, 0, 0, 242, 409, 244, 409, 246, 0, 487, 488, 249]), (10, [377, 366, 367, 367, 0, 0, 377, 77, 377, 370, 0, 489, 490, 377]), (13, [0, 0, 474, 369, 448, 449, 450, 451, 450, 392, 399, 452, 453, 0]), (7, [491, 0, 491, 79, 491, 83, 491, 0, 0, 93, 96, 491, 491, 492]), (9, [80, 286, 0, 0, 323, 285, 286, 82, 286, 0, 493, 288, 289, 286]), (13, [0, 0, 206, 206, 206, 206, 342, 343, 342, 81, 209, 346, 347, 0]), (1, [212, 0, 0, 494, 324, 295, 296, 297, 296, 0, 495, 300, 301, 296]), (13, [0, 0, 303, 303, 303, 303, 342, 343, 342, 496, 306, 346, 347, 0]), (10, [84, 382, 383, 383, 0, 0, 497, 92, 497, 386, 0, 498, 499, 426]), (3, [85, 435, 436, 0, 0, 88, 500, 91, 500, 438, 0, 501, 502, 441]), (13, [0, 0, 474, 86, 503, 504, 450, 449, 450, 87, 505, 506, 507, 0]), (9, [206, 508, 0, 0, 284, 461, 508, 303, 508, 0, 509, 510, 511, 508]), (1, [212, 0, 0, 395, 294, 455, 512, 297, 512, 0, 513, 514, 515, 512]), (13, [0, 0, 474, 89, 292, 516, 342, 343, 342, 90, 400, 346, 347, 0]), (9, [206, 286, 0, 0, 284, 461, 286, 303, 286, 0, 380, 288, 289, 286]), (1, [212, 0, 0, 395, 294, 455, 296, 297, 296, 0, 398, 300, 301, 296]), (13, [0, 0, 474, 517, 518, 519, 342, 343, 342, 520, 401, 346, 347, 0]), (13, [0, 0, 521, 369, 235, 384, 342, 343, 342, 392, 522, 346, 347, 0]), (1, [94, 0, 0, 523, 326, 310, 311, 95, 311, 0, 524, 314, 315, 311]), (13, [0, 0, 233, 233, 233, 233, 342, 343, 342, 212, 236, 346, 347, 0]), (13, [0, 0, 318, 318, 318, 318, 342, 343, 342, 297, 319, 346, 347, 0])]
private def br_3 : List (Nat × List Nat) := [(3, [97, 240, 241, 0, 0, 280, 525, 102, 525, 246, 0, 526, 527, 249]), (12, [98, 528, 529, 529, 529, 0, 0, 530, 99, 531, 337, 529, 0, 532]), (13, [0, 0, 533, 534, 503, 504, 450, 399, 450, 535, 505, 506, 507, 0]), (13, [0, 0, 533, 100, 503, 504, 450, 399, 450, 101, 505, 506, 507, 0]), (9, [206, 536, 0, 0, 323, 537, 536, 303, 536, 0, 538, 539, 540, 536]), (1, [212, 0, 0, 541, 324, 542, 543, 297, 543, 0, 544, 545, 546, 543]), (13, [0, 0, 547, 517, 518, 519, 342, 343, 342, 520, 401, 346, 347, 0]), (4, [104, 548, 549, 550, 0, 0, 551, 105, 106, 552, 553, 0, 554, 555]), (5, [0, 556, 557, 557, 557, 0, 0, 558, 559, 560, 561, 559, 559, 562]), (13, [0, 0, 339, 563, 234, 564, 346, 565, 346, 566, 567, 346, 346, 0]), (5, [0, 556, 557, 557, 557, 0, 0, 107, 111, 560, 568, 117, 122, 562]), (10, [569, 570, 571, 571, 0, 0, 572, 108, 109, 573, 0, 110, 574, 575]), (13, [0, 0, 521, 576, 235, 577, 346, 565, 346, 578, 579, 346, 346, 0]), (0, [0, 0, 424, 416, 185, 424, 354, 0, 354, 580, 489, 354, 354, 354]), (0, [0, 0, 424, 416, 185, 424, 354, 0, 354, 580, 489, 354, 354, 354]), (10, [581, 570, 571, 571, 0, 0, 582, 583, 112, 573, 0, 113, 584, 575]), (13, [0, 0, 385, 371, 235, 385, 346, 565, 346, 393, 585, 346, 346, 0]), (13, [0, 0, 339, 371, 235, 114, 346, 565, 346, 393, 585, 346, 346, 0]), (2, [586, 587, 0, 0, 0, 588, 589, 590, 115, 591, 592, 593, 594, 595]), (12, [596, 387, 597, 598, 599, 0, 0, 600, 601, 602, 603, 601, 0, 116]), (6, [0, 604, 605, 605, 605, 605, 0, 606, 607, 608, 609, 607, 607, 0]), (2, [610, 587, 0, 0, 0, 611, 589, 612, 118, 591, 613, 611, 614, 595]), (10, [581, 570, 571, 571, 0, 0, 582, 583, 251, 573, 0, 119, 584, 575]), (13, [0, 0, 339, 371, 235, 120, 346, 565, 346, 393, 585, 346, 346, 0]), (12, [596, 387, 597, 598, 599, 0, 0, 600, 601, 602, 603, 601, 0, 121]), (6, [0, 604, 605, 605, 605, 605, 0, 606, 607, 608, 609, 607, 607, 0]), (2, [610, 587, 0, 0, 0, 615, 589, 612, 123, 591, 616, 614, 615, 595]), (10, [581, 570, 571, 571, 0, 0, 582, 583, 252, 573, 0, 124, 617, 575]), (11, [618, 619, 620, 619, 621, 0, 622, 623, 624, 619, 625, 0, 0, 626]), (11, [126, 627, 628, 628, 628, 0, 629, 127, 128, 630, 631, 0, 0, 632]), (5, [0, 633, 634, 634, 634, 0, 0, 635, 636, 637, 638, 639, 636, 640]), (13, [0, 0, 339, 641, 234, 642, 347, 643, 347, 644, 645, 565, 347, 0])]
private def br_4 : List (Nat × List Nat) := [(5, [0, 633, 634, 634, 634, 0, 0, 129, 137, 637, 638, 639, 151, 640]), (0, [0, 0, 348, 130, 185, 133, 355, 0, 355, 134, 136, 354, 355, 355]), (9, [131, 204, 0, 0, 198, 199, 204, 646, 204, 0, 414, 203, 204, 204]), (10, [647, 648, 649, 649, 0, 0, 650, 132, 417, 651, 0, 416, 417, 652]), (13, [0, 0, 206, 206, 206, 206, 422, 653, 422, 654, 655, 421, 422, 0]), (10, [656, 648, 657, 657, 0, 0, 658, 659, 425, 651, 0, 424, 425, 660]), (1, [135, 0, 0, 484, 224, 225, 231, 661, 231, 0, 486, 230, 231, 231]), (13, [0, 0, 233, 233, 233, 233, 347, 643, 347, 212, 236, 346, 347, 0]), (3, [662, 240, 241, 0, 0, 242, 663, 244, 664, 246, 0, 487, 664, 249]), (4, [665, 666, 667, 668, 0, 0, 669, 670, 138, 671, 672, 0, 145, 673]), (10, [674, 648, 657, 657, 0, 0, 675, 676, 139, 651, 0, 140, 141, 660]), (13, [0, 0, 385, 372, 235, 385, 347, 643, 347, 394, 677, 346, 347, 0]), (13, [0, 0, 678, 371, 235, 678, 347, 643, 347, 393, 585, 346, 347, 0]), (13, [0, 0, 339, 372, 235, 142, 347, 643, 347, 394, 677, 346, 347, 0]), (2, [679, 680, 0, 0, 0, 681, 682, 683, 143, 684, 685, 593, 686, 687]), (12, [688, 388, 597, 689, 599, 0, 0, 690, 691, 692, 693, 601, 0, 144]), (6, [0, 694, 695, 695, 695, 695, 0, 696, 697, 698, 699, 607, 697, 0]), (10, [674, 648, 657, 657, 0, 0, 675, 676, 146, 651, 0, 147, 148, 660]), (13, [0, 0, 385, 372, 235, 385, 347, 643, 347, 394, 677, 346, 347, 0]), (13, [0, 0, 678, 371, 235, 678, 347, 643, 347, 393, 585, 346, 347, 0]), (13, [0, 0, 339, 372, 235, 149, 347, 643, 347, 394, 677, 346, 347, 0]), (12, [688, 388, 700, 689, 599, 0, 0, 690, 691, 692, 693, 601, 0, 150]), (6, [0, 694, 695, 695, 695, 695, 0, 696, 697, 698, 699, 607, 697, 0]), (10, [674, 648, 657, 657, 0, 0, 675, 676, 252, 651, 0, 619, 152, 660]), (13, [0, 0, 339, 372, 235, 153, 347, 643, 347, 394, 677, 346, 347, 0]), (12, [688, 388, 597, 689, 599, 0, 0, 690, 691, 692, 693, 601, 0, 154]), (6, [0, 694, 695, 695, 695, 695, 0, 696, 697, 698, 699, 607, 697, 0]), (6, [0, 701, 702, 702, 702, 702, 0, 156, 160, 703, 704, 705, 706, 0]), (5, [0, 707, 708, 708, 708, 0, 0, 157, 158, 709, 710, 711, 712, 159]), (0, [0, 0, 713, 714, 185, 715, 351, 0, 716, 717, 718, 354, 355, 716]), (0, [0, 0, 719, 714, 719, 715, 719, 0, 716, 717, 718, 719, 719, 716]), (0, [0, 0, 719, 714, 719, 715, 719, 0, 716, 717, 718, 719, 719, 716])]
private def br_5 : List (Nat × List Nat) := [(5, [0, 707, 708, 708, 708, 0, 0, 161, 162, 709, 710, 711, 712, 163]), (13, [0, 0, 339, 720, 235, 721, 342, 722, 723, 724, 725, 346, 347, 0]), (13, [0, 0, 339, 726, 235, 727, 342, 722, 723, 728, 729, 346, 347, 0]), (13, [0, 0, 339, 726, 235, 727, 342, 722, 723, 728, 729, 346, 347, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(8318, 385), (14422, 1449), (14430, 417), (63, 384), (14422, 1961), (14430, 1441), (1038, 14833), (1036, 14833), (9294, 6577), (1548, 14833), (15438, 433), (13390, 2481), (9230, 6641), (1070, 14801), (1068, 14801), (1039, 6448), (1039, 6576), (1580, 14801), (9262, 6609), (1166, 6448), (53, 1930), (1198, 14673), (1166, 14705), (7, 6576), (6, 15865), (166, 15705), (71, 6576), (134, 15737), (516, 15865), (1190, 14681), (6215, 432), (4167, 2480)]
private def lf_1 : List (Nat × Nat) := [(8198, 7673), (61, 770), (1069, 15186), (6237, 930), (61, 9026), (61, 898), (61, 1922), (61, 15170), (61, 13122), (61, 8962), (8316, 899), (1069, 14800), (1069, 14672), (9340, 899), (10364, 899), (12412, 899), (8828, 387), (8820, 1418), (1069, 14674), (6237, 418), (61, 8514), (61, 386), (61, 258), (61, 1410), (61, 14658), (61, 12610), (61, 8450), (565, 1418), (1581, 14674), (6749, 418), (573, 8514), (573, 386)]
private def lf_2 : List (Nat × Nat) := [(573, 258), (573, 1410), (573, 14658), (573, 12610), (573, 8450), (8316, 387), (1071, 14800), (1071, 14672), (9340, 387), (10364, 387), (12412, 387), (15, 6576), (14, 15857), (12, 15857), (174, 15697), (79, 6576), (142, 15729), (1077, 778), (524, 15857), (6223, 432), (4175, 2480), (8206, 7665), (52, 1802), (2100, 1802), (4148, 1802), (53, 1802), (61, 1794), (181, 1802), (188, 771), (245, 1802), (1212, 771), (2236, 771)]
private def lf_3 : List (Nat × Nat) := [(4284, 771), (8373, 1802), (700, 259), (693, 1290), (61, 1282), (565, 1290), (573, 1282), (188, 259), (1212, 259), (2236, 259), (4284, 259), (15, 6448), (14, 14833), (12, 14833), (79, 6448), (142, 6448), (524, 14833), (6223, 304), (4175, 2352), (8206, 6641), (7381, 810), (2229, 1802), (4277, 1802), (189, 770), (173, 15186), (6365, 802), (189, 9026), (189, 1794), (189, 15170), (189, 13122), (189, 8962), (8444, 771)]
private def lf_4 : List (Nat × Nat) := [(47, 14672), (8820, 1290), (173, 14674), (6365, 290), (189, 8514), (8828, 386), (189, 258), (189, 1282), (189, 14658), (189, 12610), (189, 8450), (8316, 898), (47, 14800), (47, 15312), (9340, 898), (10364, 898), (12412, 898), (685, 14674), (6877, 290), (701, 8514), (701, 258), (701, 1282), (701, 14658), (701, 12610), (701, 8450), (8956, 259), (8316, 386), (9340, 386), (10364, 386), (12412, 386), (1205, 778), (1197, 15186)]
private def lf_5 : List (Nat × Nat) := [(1197, 14674), (1071, 15312), (1709, 14674), (62, 8641), (60, 8641), (572, 8641), (1084, 8641), (2108, 8641), (4156, 8641), (8254, 449), (6174, 8641), (6172, 8641), (6684, 8641), (7196, 8641), (14366, 449), (14420, 1963), (6167, 9704), (6175, 8672), (63, 8512), (63, 8640), (6167, 10216), (6175, 9696), (63, 14656), (63, 12608), (6229, 1962), (6294, 9577), (6302, 8545), (190, 8513), (6294, 10089), (6302, 9569), (190, 14657), (190, 12609)]
private def lf_6 : List (Nat × Nat) := [(2078, 8641), (2076, 8641), (2588, 8641), (3100, 8641), (10270, 449), (2071, 9704), (2079, 8672), (2071, 10216), (2079, 9696), (10324, 1963), (1038, 8641), (1036, 8641), (55, 9544), (55, 9672), (1548, 8641), (55, 15688), (55, 13640), (9228, 449), (2133, 1962), (182, 9545), (182, 10057), (190, 9537), (10332, 931), (61, 9154), (8316, 1923), (1039, 8672), (1038, 8673), (1036, 8673), (1166, 8544), (8308, 1802), (1548, 8673), (8308, 7946)]
private def lf_7 : List (Nat × Nat) := [(8308, 5898), (9230, 449), (53, 10058), (55, 10056), (55, 10184), (55, 16200), (55, 14152), (8820, 1419), (10844, 419), (61, 8642), (8828, 1411), (15, 15856), (47, 15696), (142, 15728), (9332, 778), (9332, 6922), (4143, 11600), (8206, 449), (53, 9034), (182, 8521), (182, 9033), (1077, 9034), (2198, 9577), (2206, 8545), (2198, 10089), (2206, 9569), (6237, 1954), (1036, 9155), (182, 15689), (182, 13641), (61, 8512), (61, 8640)]
private def lf_8 : List (Nat × Nat) := [(61, 9664), (61, 14656), (61, 12608), (1166, 8545), (53, 16202), (53, 14154), (9230, 481), (37, 16218), (6, 8673), (101, 7962), (134, 8545), (516, 8673), (1061, 15194), (4133, 12122), (8198, 481), (14, 8673), (12, 8673), (142, 8545), (524, 8673), (53, 15178), (53, 13130), (8206, 481), (45, 9026), (45, 15186), (45, 9154), (45, 16210), (45, 15170), (45, 13122), (15, 14832), (15, 8672), (15, 8512), (15, 8640)]
private def lf_9 : List (Nat × Nat) := [(15, 14816), (15, 12768), (45, 14674), (14940, 419), (45, 8514), (45, 8642), (45, 15698), (45, 14658), (45, 12610), (14428, 931), (15, 9184), (1039, 9184), (15452, 931), (30, 8673), (20, 10219), (28, 8673), (2085, 10074), (158, 8545), (540, 8673), (1052, 8673), (2085, 14170), (8222, 481), (8308, 1931), (23, 9704), (1039, 14832), (31, 8672), (31, 8512), (31, 8640), (23, 10216), (31, 9696), (31, 14816), (31, 12768)]
private def lf_10 : List (Nat × Nat) := [(6741, 1450), (573, 8642), (6749, 1442), (1077, 15178), (4270, 11601), (190, 15681), (190, 13633), (6357, 1834), (14549, 1834), (6365, 1826), (14932, 1451), (6365, 1314), (63, 9152), (181, 10058), (181, 16202), (181, 14154), (181, 9034), (181, 15178), (181, 13130), (15, 14704), (15, 8544), (15, 15728), (15, 14688), (15, 12640), (173, 9026), (173, 16210), (173, 15170), (173, 13122), (173, 8514), (173, 15698), (173, 14658), (173, 12610)]
private def lf_11 : List (Nat × Nat) := [(1039, 8544), (55, 8648), (142, 14704), (142, 8544), (55, 9160), (8308, 1930), (63, 9664), (6869, 1322), (6877, 1314), (1205, 9034), (1205, 15178), (1205, 13130), (6174, 9697), (6172, 9697), (7316, 9035), (6684, 9697), (14366, 1505), (8308, 907), (6167, 9576), (6167, 10088), (1197, 9026), (7389, 802), (14428, 1955), (1197, 15170), (1197, 13122), (8820, 395), (7389, 290), (1197, 8514), (14940, 1443), (1197, 14658), (1197, 12610), (8308, 906)]
private def lf_12 : List (Nat × Nat) := [(30, 14817), (20, 16363), (28, 14817), (8286, 6561), (540, 14817), (1052, 14817), (12382, 2465), (8222, 6625), (62, 14785), (60, 14785), (31, 6560), (31, 6432), (572, 14785), (31, 7456), (8254, 6593), (150, 15720), (158, 14688), (63, 14784), (150, 16232), (158, 15712), (1084, 14785), (1039, 6560), (1038, 14817), (1036, 14817), (1103, 6560), (1548, 14817), (5199, 2464), (9230, 6625), (55, 15816), (1166, 14688), (55, 16328), (63, 15808)]
private def lf_13 : List (Nat × Nat) := [(182, 16201), (1039, 6432), (1103, 6432), (1166, 6432), (5199, 2336), (63, 15680), (7, 14688), (6, 14817), (8292, 1818), (71, 6432), (134, 14688), (516, 14817), (9316, 794), (10340, 1818), (12388, 1818), (8198, 6625), (8316, 6529), (6164, 10219), (55, 7432), (1071, 6416), (63, 6528), (63, 6400), (55, 7944), (63, 7424), (126, 14721), (124, 14721), (63, 6592), (63, 6464), (636, 14721), (63, 7488), (7, 6432), (2084, 1818)]
private def lf_14 : List (Nat × Nat) := [(134, 6432), (3108, 794), (6180, 1818), (4132, 1818), (5156, 794), (13390, 2465), (4156, 2433), (4148, 3850), (2068, 14315), (5164, 2320), (4156, 10689), (4156, 2432), (4156, 2304), (4156, 3328), (4156, 10625), (2078, 12769), (2076, 12769), (10334, 4513), (2588, 12769), (3100, 12769), (10270, 4577), (62, 12737), (60, 12737), (2079, 4512), (2079, 4384), (572, 12737), (1084, 12737), (2108, 12737), (8254, 4545), (2198, 13672), (2206, 12640), (63, 12736)]
private def lf_15 : List (Nat × Nat) := [(2198, 14184), (2206, 13664), (61, 13250), (1037, 4512), (1038, 12769), (1036, 13283), (1101, 4512), (1548, 12769), (9229, 4512), (61, 12736), (55, 14280), (61, 13760), (1039, 4512), (1036, 12769), (1103, 4512), (1166, 12641), (9230, 4577), (573, 12738), (15, 4512), (79, 4512), (1077, 13130), (31, 4384), (30, 12769), (20, 14315), (28, 12769), (95, 4384), (158, 4384), (540, 12769), (1052, 12769), (8222, 4577), (1039, 4384), (1103, 4384)]
private def lf_16 : List (Nat × Nat) := [(1166, 4384), (63, 13632), (8308, 3850), (7, 12640), (6, 12769), (8292, 3866), (71, 4384), (134, 12640), (516, 12769), (9316, 2842), (12388, 3866), (8198, 4577), (8316, 4481), (55, 5384), (63, 4480), (63, 4352), (55, 5896), (63, 5376), (126, 12673), (124, 12673), (63, 4544), (63, 4416), (636, 12673), (63, 5440), (4116, 10219), (126, 8577), (124, 8577), (636, 8577), (1148, 8577), (2172, 8577), (4220, 8577), (62, 8577)]
private def lf_17 : List (Nat × Nat) := [(60, 8577), (572, 8577), (1084, 8577), (2108, 8577), (4156, 8577), (6229, 10154), (6358, 9513), (6366, 8481), (254, 8449), (6358, 10025), (6366, 9505), (6229, 10026), (6231, 9640), (6239, 8608), (63, 8576), (63, 8448), (6231, 10152), (6239, 9632), (6231, 9512), (6239, 8480), (6231, 10024), (6239, 9504)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 164 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 164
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

private def g_s1 : Graph := extend g_0 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 10 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s2 5 7) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1070) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1068) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1068) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1166) (b := 6448) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 1166) (b := 6448) sub' (by decide)
  · exact good_sound (a := 1580) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1068) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1166) (b := 6448) sub' (by decide)
  · exact good_sound (a := 1166) (b := 6448) sub' (by decide)
  · exact good_sound (a := 9262) (b := 6609) sub' (by decide)

private def g_s3 : Graph := extend g_s1 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 13 (extend g_s3 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 21 (extend g_s3 5 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1070) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1068) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1068) (b := 14801) sub' (by decide)
  · exact good_sound (a := 52) (b := 1802) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 13 _ sub' cert_2
  · exact sound deg 6 21 _ sub' cert_3
  · exact good_sound (a := 1580) (b := 14801) sub' (by decide)
  · exact good_sound (a := 1068) (b := 14801) sub' (by decide)
  · exact good_sound (a := 2100) (b := 1802) sub' (by decide)
  · exact good_sound (a := 4148) (b := 1802) sub' (by decide)
  · exact good_sound (a := 9262) (b := 6609) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 1038) (b := 14833) sub' (by decide)
  · exact good_sound (a := 1036) (b := 14833) sub' (by decide)
  · exact good_sound (a := 1036) (b := 14833) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9294) (b := 6577) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 1548) (b := 14833) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15438) (b := 433) sub' (by decide)
  · exact good_sound (a := 13390) (b := 2481) sub' (by decide)
  · exact good_sound (a := 9230) (b := 6641) sub' (by decide)

private def g_s4 : Graph := extend g_0 8 6

private def g_s5 : Graph := extend g_s4 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 40 (extend g_s5 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 41 (extend g_s5 12 7) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 12 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 43 (extend g_s6 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 44 (extend g_s6 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 55 (extend g_s6 11 7) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 57 (extend g_s7 0 3) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 0 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 61 (extend g_s8 10 0) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 61 _ sub' cert_10
  · exact good_sound (a := 1038) (b := 8673) sub' (by decide)
  · exact good_sound (a := 1036) (b := 8673) sub' (by decide)
  · exact good_sound (a := 1036) (b := 8673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 53) (b := 10058) sub' (by decide)
  · exact good_sound (a := 1166) (b := 8545) sub' (by decide)
  · exact good_sound (a := 53) (b := 10058) sub' (by decide)
  · exact good_sound (a := 1548) (b := 8673) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 53) (b := 16202) sub' (by decide)
  · exact good_sound (a := 53) (b := 14154) sub' (by decide)
  · exact good_sound (a := 9230) (b := 481) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 73 (extend g_s7 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 75 (extend g_s7 0 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6229) (b := 1962) sub' (by decide)
  · exact sound deg 4 57 _ sub' cert_9
  · exact good_sound (a := 1198) (b := 14673) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 190) (b := 8513) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 190) (b := 8513) sub' (by decide)
  · exact sound deg 3 73 _ sub' cert_11
  · exact sound deg 4 75 _ sub' cert_12
  · exact good_sound (a := 190) (b := 14657) sub' (by decide)
  · exact good_sound (a := 190) (b := 12609) sub' (by decide)
  · exact good_sound (a := 190) (b := 8513) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 43 _ sub' cert_6
  · exact good_sound (a := 2078) (b := 8641) sub' (by decide)
  · exact good_sound (a := 2076) (b := 8641) sub' (by decide)
  · exact good_sound (a := 2076) (b := 8641) sub' (by decide)
  · exact good_sound (a := 2076) (b := 8641) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 44 _ sub' cert_7
  · exact sound deg 2 55 _ sub' cert_8
  · exact node_7 deg sub'
  · exact good_sound (a := 2588) (b := 8641) sub' (by decide)
  · exact good_sound (a := 3100) (b := 8641) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10270) (b := 449) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 40 _ sub' cert_4
  · exact good_sound (a := 6174) (b := 8641) sub' (by decide)
  · exact good_sound (a := 6172) (b := 8641) sub' (by decide)
  · exact good_sound (a := 6172) (b := 8641) sub' (by decide)
  · exact good_sound (a := 6172) (b := 8641) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 41 _ sub' cert_5
  · exact node_6 deg sub'
  · exact good_sound (a := 6684) (b := 8641) sub' (by decide)
  · exact good_sound (a := 7196) (b := 8641) sub' (by decide)
  · exact good_sound (a := 6172) (b := 8641) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14366) (b := 449) sub' (by decide)

private def g_s9 : Graph := extend g_s4 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 79 (extend g_s9 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 83 (extend g_s9 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 93 (extend g_s9 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 96 (extend g_s9 7 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6357) (b := 1834) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6357) (b := 1834) sub' (by decide)
  · exact sound deg 4 79 _ sub' cert_13
  · exact good_sound (a := 6357) (b := 1834) sub' (by decide)
  · exact sound deg 5 83 _ sub' cert_14
  · exact good_sound (a := 6357) (b := 1834) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 93 _ sub' cert_15
  · exact sound deg 5 96 _ sub' cert_16
  · exact good_sound (a := 6357) (b := 1834) sub' (by decide)
  · exact good_sound (a := 6357) (b := 1834) sub' (by decide)
  · exact good_sound (a := 14549) (b := 1834) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 8641) sub' (by decide)
  · exact good_sound (a := 60) (b := 8641) sub' (by decide)
  · exact good_sound (a := 60) (b := 8641) sub' (by decide)
  · exact good_sound (a := 60) (b := 8641) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 572) (b := 8641) sub' (by decide)
  · exact good_sound (a := 1084) (b := 8641) sub' (by decide)
  · exact good_sound (a := 2108) (b := 8641) sub' (by decide)
  · exact good_sound (a := 4156) (b := 8641) sub' (by decide)
  · exact good_sound (a := 8254) (b := 449) sub' (by decide)

private def g_s10 : Graph := extend g_0 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 104 (extend g_s10 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 105 (extend g_s10 4 7) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 4 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 107 (extend g_s11 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 111 (extend g_s11 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 117 (extend g_s11 5 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 4 122 (extend g_s11 5 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 14785) sub' (by decide)
  · exact good_sound (a := 60) (b := 14785) sub' (by decide)
  · exact good_sound (a := 60) (b := 14785) sub' (by decide)
  · exact good_sound (a := 60) (b := 14785) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 107 _ sub' cert_19
  · exact sound deg 6 111 _ sub' cert_20
  · exact good_sound (a := 572) (b := 14785) sub' (by decide)
  · exact good_sound (a := 1084) (b := 14785) sub' (by decide)
  · exact sound deg 6 117 _ sub' cert_21
  · exact sound deg 4 122 _ sub' cert_22
  · exact good_sound (a := 8254) (b := 6593) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 104 _ sub' cert_17
  · exact good_sound (a := 30) (b := 14817) sub' (by decide)
  · exact good_sound (a := 20) (b := 16363) sub' (by decide)
  · exact good_sound (a := 28) (b := 14817) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8286) (b := 6561) sub' (by decide)
  · exact sound deg 2 105 _ sub' cert_18
  · exact node_11 deg sub'
  · exact good_sound (a := 540) (b := 14817) sub' (by decide)
  · exact good_sound (a := 1052) (b := 14817) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12382) (b := 2465) sub' (by decide)
  · exact good_sound (a := 8222) (b := 6625) sub' (by decide)

private def g_s12 : Graph := extend g_0 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 126 (extend g_s12 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 127 (extend g_s12 11 7) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 5 129 (extend g_s13 5 7) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 138 (extend g_s14 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 5 145 (extend g_s14 4 12) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 4384) sub' (by decide)
  · exact good_sound (a := 30) (b := 12769) sub' (by decide)
  · exact good_sound (a := 20) (b := 14315) sub' (by decide)
  · exact good_sound (a := 28) (b := 12769) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 95) (b := 4384) sub' (by decide)
  · exact good_sound (a := 158) (b := 4384) sub' (by decide)
  · exact sound deg 6 138 _ sub' cert_26
  · exact good_sound (a := 540) (b := 12769) sub' (by decide)
  · exact good_sound (a := 1052) (b := 12769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 145 _ sub' cert_27
  · exact good_sound (a := 8222) (b := 4577) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 5 151 (extend g_s13 5 12) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 12737) sub' (by decide)
  · exact good_sound (a := 60) (b := 12737) sub' (by decide)
  · exact good_sound (a := 60) (b := 12737) sub' (by decide)
  · exact good_sound (a := 60) (b := 12737) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 129 _ sub' cert_25
  · exact node_14 deg sub'
  · exact good_sound (a := 572) (b := 12737) sub' (by decide)
  · exact good_sound (a := 1084) (b := 12737) sub' (by decide)
  · exact good_sound (a := 2108) (b := 12737) sub' (by decide)
  · exact sound deg 5 151 _ sub' cert_28
  · exact good_sound (a := 8254) (b := 4545) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 126 _ sub' cert_23
  · exact good_sound (a := 2078) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2076) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2076) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2076) (b := 12769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10334) (b := 4513) sub' (by decide)
  · exact sound deg 2 127 _ sub' cert_24
  · exact node_13 deg sub'
  · exact good_sound (a := 2588) (b := 12769) sub' (by decide)
  · exact good_sound (a := 3100) (b := 12769) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10270) (b := 4577) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 4 155 (extend g_0 8 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8318) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14422) (b := 1449) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 14430) (b := 417) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 63) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14422) (b := 1961) sub' (by decide)
  · exact good_sound (a := 14430) (b := 1441) sub' (by decide)
  · exact node_10 deg sub'
  · exact node_12 deg sub'
  · exact sound deg 4 155 _ sub' cert_29

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30103

theorem PEqualNP.Outside.L_lib_30103 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 13], [1, 8], [1, 2], [2, 3], [4, 5], [5, 12], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30103.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
