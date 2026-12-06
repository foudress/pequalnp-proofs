import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30088

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 11 ∧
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
  a.testBit 6 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [1, 150, 34, 150, 0, 0, 150, 55, 82, 151, 150, 119, 150, 0, 125]), (4, [152, 2, 153, 5, 0, 0, 0, 154, 155, 156, 7, 157, 28, 30, 158]), (9, [159, 0, 0, 160, 3, 161, 159, 159, 159, 0, 162, 4, 163, 164, 165]), (14, [0, 166, 167, 168, 169, 169, 0, 170, 171, 172, 173, 169, 168, 168, 0]), (2, [174, 175, 0, 0, 176, 177, 174, 174, 174, 178, 179, 0, 180, 181, 182]), (2, [183, 183, 0, 0, 6, 184, 183, 185, 186, 187, 188, 0, 189, 190, 191]), (14, [0, 192, 167, 193, 169, 193, 0, 194, 195, 196, 197, 193, 193, 193, 0]), (1, [198, 0, 0, 199, 200, 201, 202, 203, 204, 205, 0, 8, 206, 207, 208]), (2, [209, 209, 0, 0, 9, 210, 209, 211, 212, 213, 10, 0, 214, 215, 216]), (14, [0, 192, 167, 193, 169, 193, 0, 194, 195, 196, 197, 193, 193, 193, 0]), (6, [0, 0, 217, 218, 219, 220, 0, 221, 222, 223, 217, 11, 224, 225, 226]), (9, [227, 0, 0, 228, 179, 229, 227, 227, 227, 0, 12, 179, 230, 231, 232]), (14, [0, 233, 167, 234, 234, 234, 0, 194, 195, 196, 13, 234, 234, 234, 0]), (5, [14, 235, 236, 237, 237, 0, 0, 238, 239, 240, 21, 237, 237, 237, 0]), (8, [241, 15, 0, 242, 243, 244, 241, 241, 0, 0, 18, 245, 246, 247, 248]), (10, [249, 250, 0, 0, 251, 251, 252, 253, 254, 255, 0, 251, 16, 17, 251]), (3, [256, 256, 256, 0, 0, 257, 256, 258, 259, 260, 261, 262, 0, 263, 264]), (12, [265, 265, 265, 266, 0, 267, 265, 268, 269, 270, 271, 266, 0, 0, 272]), (10, [249, 250, 0, 0, 251, 251, 252, 253, 254, 255, 0, 251, 19, 20, 251]), (3, [256, 256, 256, 0, 0, 257, 256, 258, 259, 260, 261, 262, 0, 263, 264]), (12, [265, 265, 265, 266, 0, 267, 265, 268, 269, 270, 271, 266, 0, 0, 272]), (8, [241, 22, 0, 242, 243, 244, 241, 241, 0, 0, 25, 245, 246, 247, 273]), (10, [249, 250, 0, 0, 251, 251, 252, 253, 254, 255, 0, 251, 23, 24, 251]), (3, [256, 256, 256, 0, 0, 257, 256, 258, 259, 260, 261, 262, 0, 263, 274]), (12, [265, 265, 265, 266, 0, 267, 265, 268, 269, 270, 271, 266, 0, 0, 275]), (10, [249, 250, 0, 0, 251, 251, 252, 253, 254, 255, 0, 251, 26, 27, 251]), (3, [256, 256, 256, 0, 0, 257, 256, 258, 259, 260, 261, 262, 0, 263, 274]), (12, [265, 265, 265, 266, 0, 267, 265, 268, 269, 270, 271, 266, 0, 0, 275]), (3, [276, 276, 276, 0, 0, 277, 276, 278, 279, 280, 281, 29, 0, 282, 283]), (2, [183, 183, 0, 0, 284, 184, 183, 185, 186, 187, 188, 0, 285, 190, 191]), (12, [286, 286, 286, 286, 0, 287, 286, 288, 289, 290, 291, 31, 0, 0, 292]), (2, [183, 183, 0, 0, 293, 184, 183, 185, 186, 187, 188, 0, 32, 294, 191])]
private def br_1 : List (Nat × List Nat) := [(3, [295, 295, 295, 0, 0, 296, 295, 297, 298, 299, 300, 285, 0, 33, 301]), (14, [0, 302, 303, 304, 305, 305, 0, 306, 307, 308, 309, 305, 310, 304, 0]), (10, [311, 311, 0, 0, 312, 313, 311, 314, 315, 316, 0, 35, 53, 54, 317]), (11, [318, 319, 320, 0, 0, 321, 36, 322, 323, 324, 325, 0, 326, 327, 328]), (6, [0, 0, 329, 329, 219, 330, 0, 331, 332, 333, 37, 44, 329, 329, 334]), (1, [335, 0, 0, 38, 336, 337, 338, 339, 340, 341, 0, 342, 42, 43, 343]), (4, [344, 345, 346, 39, 0, 0, 0, 347, 348, 349, 350, 157, 40, 41, 351]), (2, [183, 183, 0, 0, 352, 184, 183, 185, 186, 187, 188, 0, 189, 190, 191]), (2, [183, 183, 0, 0, 352, 184, 183, 185, 186, 187, 188, 0, 353, 190, 191]), (2, [183, 183, 0, 0, 352, 184, 183, 185, 186, 187, 188, 0, 353, 354, 191]), (3, [355, 261, 356, 0, 0, 357, 261, 358, 359, 360, 361, 362, 0, 363, 364]), (12, [365, 271, 366, 367, 0, 368, 271, 369, 370, 371, 372, 367, 0, 0, 373]), (4, [152, 345, 374, 45, 0, 0, 0, 375, 376, 377, 350, 157, 47, 49, 158]), (2, [183, 183, 0, 0, 46, 184, 183, 185, 186, 187, 188, 0, 189, 190, 191]), (9, [378, 0, 0, 176, 379, 380, 378, 378, 378, 0, 381, 176, 382, 383, 384]), (3, [276, 276, 276, 0, 0, 277, 276, 278, 279, 280, 281, 48, 0, 282, 283]), (2, [183, 183, 0, 0, 284, 184, 183, 185, 186, 187, 188, 0, 285, 190, 191]), (12, [286, 286, 286, 286, 0, 287, 286, 288, 289, 290, 291, 50, 0, 0, 292]), (2, [183, 183, 0, 0, 293, 184, 183, 185, 186, 187, 188, 0, 51, 294, 191]), (3, [295, 295, 295, 0, 0, 296, 295, 297, 298, 299, 300, 285, 0, 52, 301]), (9, [378, 0, 0, 385, 379, 380, 378, 378, 378, 0, 386, 387, 388, 389, 384]), (3, [390, 261, 391, 0, 0, 392, 261, 393, 394, 395, 261, 396, 0, 397, 398]), (12, [399, 271, 400, 401, 0, 402, 271, 403, 404, 405, 271, 401, 0, 0, 406]), (11, [318, 56, 320, 0, 0, 321, 57, 322, 323, 324, 79, 0, 407, 408, 328]), (0, [0, 0, 409, 410, 411, 412, 413, 0, 414, 415, 416, 417, 418, 419, 420]), (0, [0, 0, 409, 58, 411, 412, 413, 0, 414, 415, 72, 417, 74, 77, 420]), (10, [421, 421, 0, 0, 422, 423, 421, 424, 425, 426, 0, 59, 427, 428, 429]), (1, [430, 0, 0, 60, 431, 432, 338, 433, 434, 435, 0, 67, 436, 437, 438]), (6, [0, 0, 331, 331, 219, 439, 0, 331, 331, 440, 61, 63, 331, 331, 441]), (2, [62, 442, 0, 0, 443, 444, 442, 445, 446, 447, 448, 0, 449, 450, 451]), (4, [344, 452, 346, 183, 0, 0, 0, 347, 348, 349, 209, 183, 183, 183, 351]), (2, [64, 442, 0, 0, 443, 65, 442, 445, 446, 447, 448, 0, 449, 450, 66])]
private def br_2 : List (Nat × List Nat) := [(4, [344, 452, 346, 183, 0, 0, 0, 347, 348, 349, 209, 183, 183, 183, 351]), (4, [453, 452, 346, 184, 0, 0, 0, 347, 348, 349, 210, 184, 184, 184, 454]), (4, [455, 452, 346, 191, 0, 0, 0, 347, 348, 349, 216, 191, 191, 191, 351]), (6, [0, 0, 331, 331, 219, 439, 0, 331, 331, 440, 456, 68, 331, 331, 441]), (2, [69, 442, 0, 0, 443, 70, 442, 445, 446, 447, 448, 0, 449, 450, 71]), (4, [152, 452, 374, 183, 0, 0, 0, 375, 376, 377, 209, 183, 183, 183, 158]), (4, [453, 452, 374, 184, 0, 0, 0, 375, 376, 377, 210, 184, 184, 184, 454]), (4, [455, 452, 374, 191, 0, 0, 0, 375, 376, 377, 216, 191, 191, 191, 158]), (1, [430, 0, 0, 457, 431, 432, 202, 458, 459, 435, 0, 73, 460, 461, 438]), (2, [462, 463, 0, 0, 464, 465, 462, 466, 467, 468, 462, 0, 469, 470, 471]), (4, [152, 472, 374, 473, 0, 0, 0, 375, 376, 377, 474, 475, 75, 76, 158]), (3, [276, 276, 276, 0, 0, 277, 276, 278, 279, 280, 281, 476, 0, 477, 283]), (3, [295, 295, 295, 0, 0, 296, 295, 297, 298, 299, 300, 476, 0, 478, 301]), (4, [152, 479, 374, 480, 0, 0, 0, 375, 376, 377, 481, 475, 480, 78, 158]), (12, [286, 286, 286, 286, 0, 287, 286, 288, 289, 290, 291, 482, 0, 0, 292]), (0, [0, 0, 409, 483, 411, 412, 413, 0, 414, 415, 80, 417, 484, 485, 420]), (1, [486, 0, 0, 487, 488, 489, 202, 490, 491, 492, 0, 81, 493, 494, 495]), (2, [462, 463, 0, 0, 464, 465, 462, 466, 467, 468, 462, 0, 469, 470, 471]), (11, [318, 83, 320, 0, 0, 321, 85, 322, 323, 324, 113, 0, 496, 497, 328]), (7, [498, 0, 499, 500, 501, 502, 498, 0, 0, 84, 503, 504, 505, 506, 507]), (9, [508, 0, 0, 509, 510, 511, 508, 508, 512, 0, 513, 514, 515, 516, 517]), (10, [518, 518, 0, 0, 519, 520, 518, 521, 86, 522, 0, 90, 111, 112, 523]), (4, [152, 87, 374, 524, 0, 0, 0, 375, 376, 377, 89, 475, 524, 524, 158]), (7, [525, 0, 526, 527, 501, 528, 525, 0, 0, 88, 529, 504, 530, 531, 532]), (8, [533, 534, 0, 535, 534, 536, 533, 533, 0, 0, 537, 534, 538, 539, 540]), (9, [227, 0, 0, 228, 541, 229, 227, 542, 541, 0, 541, 541, 230, 231, 232]), (6, [0, 0, 332, 332, 219, 543, 0, 331, 332, 544, 91, 100, 332, 332, 545]), (4, [152, 345, 374, 92, 0, 0, 0, 375, 376, 377, 546, 475, 94, 96, 158]), (1, [547, 0, 0, 93, 548, 549, 338, 550, 551, 552, 0, 553, 554, 555, 556]), (2, [183, 183, 0, 0, 352, 184, 183, 185, 186, 187, 188, 0, 557, 558, 191]), (3, [276, 276, 276, 0, 0, 277, 276, 278, 279, 280, 281, 95, 0, 477, 283]), (2, [183, 183, 0, 0, 284, 184, 183, 185, 186, 187, 188, 0, 285, 559, 191])]
private def br_3 : List (Nat × List Nat) := [(12, [286, 286, 286, 286, 0, 287, 286, 288, 289, 290, 291, 97, 0, 0, 292]), (2, [183, 183, 0, 0, 293, 184, 183, 185, 186, 187, 188, 0, 98, 560, 191]), (1, [547, 0, 0, 561, 548, 549, 338, 550, 551, 552, 0, 553, 99, 367, 556]), (3, [295, 295, 295, 0, 0, 296, 295, 297, 298, 299, 300, 285, 0, 562, 301]), (4, [152, 345, 374, 101, 0, 0, 0, 375, 376, 377, 546, 475, 104, 106, 158]), (2, [183, 183, 0, 0, 102, 184, 183, 185, 186, 187, 188, 0, 557, 558, 191]), (7, [525, 0, 563, 564, 501, 528, 525, 0, 0, 103, 565, 564, 566, 567, 532]), (9, [568, 0, 0, 569, 570, 571, 568, 572, 569, 0, 573, 569, 569, 569, 574]), (3, [276, 276, 276, 0, 0, 277, 276, 278, 279, 280, 281, 105, 0, 477, 283]), (2, [183, 183, 0, 0, 284, 184, 183, 185, 186, 187, 188, 0, 285, 559, 191]), (12, [286, 286, 286, 286, 0, 287, 286, 288, 289, 290, 291, 107, 0, 0, 292]), (2, [183, 183, 0, 0, 293, 184, 183, 185, 186, 187, 188, 0, 108, 560, 191]), (3, [295, 295, 295, 0, 0, 296, 295, 297, 298, 299, 300, 285, 0, 109, 301]), (7, [525, 0, 575, 576, 501, 528, 525, 0, 0, 110, 577, 504, 578, 579, 532]), (8, [580, 581, 0, 582, 583, 584, 580, 585, 0, 0, 586, 582, 587, 582, 588]), (3, [390, 261, 391, 0, 0, 392, 261, 393, 394, 395, 261, 396, 0, 589, 398]), (12, [399, 271, 400, 401, 0, 402, 271, 403, 404, 405, 271, 401, 0, 0, 406]), (1, [590, 0, 0, 487, 591, 592, 202, 593, 491, 594, 0, 114, 493, 494, 595]), (6, [0, 0, 596, 597, 219, 543, 0, 598, 596, 599, 553, 115, 600, 601, 545]), (7, [498, 0, 499, 602, 501, 502, 498, 0, 0, 116, 118, 504, 603, 604, 507]), (8, [605, 587, 0, 606, 607, 608, 605, 605, 0, 0, 587, 117, 609, 610, 611]), (10, [518, 518, 0, 0, 519, 520, 518, 612, 613, 522, 0, 325, 614, 615, 523]), (2, [616, 617, 0, 0, 618, 619, 616, 616, 620, 621, 616, 0, 622, 623, 624]), (2, [625, 625, 0, 0, 626, 627, 625, 628, 629, 630, 631, 0, 120, 123, 632]), (4, [152, 633, 374, 557, 0, 0, 0, 375, 376, 377, 634, 475, 121, 122, 158]), (3, [276, 276, 276, 0, 0, 277, 276, 278, 279, 280, 281, 285, 0, 477, 283]), (3, [295, 295, 295, 0, 0, 296, 295, 297, 298, 299, 300, 285, 0, 635, 301]), (4, [152, 636, 374, 558, 0, 0, 0, 375, 376, 377, 637, 475, 558, 124, 158]), (12, [286, 286, 286, 286, 0, 287, 286, 288, 289, 290, 291, 560, 0, 0, 292]), (4, [152, 126, 374, 129, 0, 0, 0, 375, 376, 377, 131, 475, 144, 146, 158]), (9, [159, 0, 0, 638, 127, 161, 159, 159, 159, 0, 639, 128, 640, 641, 165]), (5, [642, 643, 644, 645, 646, 0, 0, 647, 648, 649, 650, 646, 645, 645, 0])]
private def br_4 : List (Nat × List Nat) := [(2, [174, 175, 0, 0, 176, 177, 174, 174, 174, 178, 179, 0, 633, 636, 182]), (2, [183, 183, 0, 0, 130, 184, 183, 185, 186, 187, 188, 0, 557, 558, 191]), (5, [651, 652, 644, 653, 646, 0, 0, 654, 655, 656, 657, 653, 653, 653, 0]), (1, [198, 0, 0, 658, 200, 201, 202, 203, 204, 205, 0, 132, 659, 660, 208]), (2, [209, 209, 0, 0, 133, 210, 209, 211, 212, 213, 134, 0, 634, 637, 216]), (5, [651, 652, 644, 653, 646, 0, 0, 654, 655, 656, 657, 653, 653, 653, 0]), (5, [651, 235, 644, 237, 237, 0, 0, 654, 655, 656, 135, 237, 237, 237, 0]), (6, [0, 0, 217, 218, 219, 661, 0, 221, 222, 223, 217, 136, 224, 225, 662]), (9, [663, 0, 0, 664, 650, 229, 663, 663, 663, 0, 137, 179, 665, 666, 667]), (8, [668, 138, 0, 669, 670, 244, 668, 668, 0, 0, 141, 245, 671, 672, 273]), (10, [249, 673, 0, 0, 546, 674, 252, 542, 541, 675, 0, 546, 139, 140, 676]), (3, [677, 677, 677, 0, 0, 257, 677, 678, 679, 680, 261, 262, 0, 681, 274]), (12, [682, 682, 682, 266, 0, 267, 682, 683, 684, 685, 271, 266, 0, 0, 275]), (10, [249, 673, 0, 0, 546, 674, 252, 542, 541, 675, 0, 546, 142, 143, 676]), (3, [677, 677, 677, 0, 0, 257, 677, 678, 679, 680, 261, 262, 0, 681, 274]), (12, [682, 682, 682, 266, 0, 267, 682, 683, 684, 685, 271, 266, 0, 0, 275]), (3, [276, 276, 276, 0, 0, 277, 276, 278, 279, 280, 281, 145, 0, 477, 283]), (2, [183, 183, 0, 0, 284, 184, 183, 185, 186, 187, 188, 0, 285, 559, 191]), (12, [286, 286, 286, 286, 0, 287, 286, 288, 289, 290, 291, 147, 0, 0, 292]), (2, [183, 183, 0, 0, 293, 184, 183, 185, 186, 187, 188, 0, 148, 560, 191]), (3, [295, 295, 295, 0, 0, 296, 295, 297, 298, 299, 300, 285, 0, 149, 301]), (5, [651, 686, 644, 687, 646, 0, 0, 654, 655, 656, 688, 646, 689, 687, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(13386, 19381), (13898, 18869), (13418, 2965), (13387, 2068), (13387, 2964), (13387, 2836), (13387, 2580), (12367, 2064), (13418, 19349), (961, 15390), (13257, 3094), (993, 15390), (14281, 2070), (13249, 3102), (9153, 7198), (17345, 15390), (977, 31790), (13387, 18484), (977, 30760), (12367, 18480), (12367, 19376), (12367, 19248), (12367, 18992), (977, 31788), (453, 15386), (70, 31673), (86, 31657), (485, 15386), (965, 15386), (1094, 31673), (12741, 3098), (8645, 7194)]
private def lf_1 : List (Nat × Nat) := [(16837, 15386), (71, 14360), (103, 14360), (199, 14360), (327, 14360), (583, 14360), (1095, 14360), (12359, 2072), (8263, 6168), (16455, 14360), (469, 31786), (87, 30760), (13387, 19380), (13387, 19252), (13387, 18996), (87, 31784), (67, 15388), (12363, 3092), (82, 31661), (99, 15388), (66, 32701), (195, 15388), (835, 15388), (579, 15388), (12355, 3100), (8259, 7196), (16451, 15388), (71, 15384), (103, 15384), (199, 15384), (327, 15384), (583, 15384)]
private def lf_2 : List (Nat × Nat) := [(12359, 3096), (8263, 7192), (16455, 15384), (1092, 31675), (12392, 3092), (80, 32687), (96, 16287), (1476, 30779), (1348, 30907), (1604, 30907), (12384, 3100), (8288, 7196), (16448, 16287), (961, 15388), (13257, 3092), (993, 15388), (13249, 3100), (9153, 7196), (17345, 15388), (1477, 30778), (1095, 30776), (1477, 14394), (13387, 2100), (1095, 14392), (13387, 2996), (13387, 2868), (13387, 2612), (449, 31804), (12745, 19508), (465, 31788), (481, 15388), (1094, 31161)]
private def lf_3 : List (Nat × Nat) := [(12737, 19516), (8641, 23612), (16833, 15388), (12398, 3985), (12749, 19506), (12367, 19504), (1090, 31677), (12367, 20400), (12367, 20272), (12367, 20016), (79, 31792), (111, 15376), (207, 31792), (335, 31792), (591, 31792), (1098, 19381), (1095, 2056), (8271, 23600), (16463, 15376), (4175, 27696), (1095, 6152), (4207, 11280), (4303, 27696), (4431, 27696), (4687, 27696), (5194, 19381), (20559, 11280), (16833, 15420), (16463, 15408), (20559, 11312), (79, 14352), (111, 14352)]
private def lf_4 : List (Nat × Nat) := [(207, 14352), (335, 14352), (591, 14352), (1103, 14352), (8271, 6160), (16463, 14352), (87, 2056), (4183, 2056), (4175, 10256), (4207, 10256), (4303, 10256), (4431, 10256), (4687, 10256), (5199, 10256), (20559, 10256), (87, 6152), (8263, 6152), (79, 10256), (111, 10256), (207, 10256), (335, 10256), (591, 10256), (1103, 10256), (16463, 10256), (4565, 27690), (9291, 22580), (4183, 26664), (8271, 18480), (9291, 23476), (9291, 23348), (9291, 23092), (4183, 27688)]
private def lf_5 : List (Nat × Nat) := [(8271, 22576), (1091, 14348), (1107, 14348), (1123, 14348), (1219, 14348), (1859, 14348), (1603, 14348), (17475, 14348), (1114, 2949), (477, 3074), (1115, 2052), (1114, 19365), (1115, 2948), (1115, 2820), (1115, 2564), (95, 3072), (1115, 14340), (1115, 10244), (1114, 19333), (12364, 20403), (96, 14348), (12748, 19507), (12620, 19635), (12876, 19635), (16448, 14348), (67, 14348), (83, 14348), (99, 14348), (66, 31677), (195, 14348), (835, 14348), (579, 14348)]
private def lf_6 : List (Nat × Nat) := [(13388, 19379), (16451, 14348), (12394, 2965), (12749, 3090), (12395, 2068), (12395, 2964), (12395, 2836), (12395, 2580), (12367, 3088), (12394, 19349), (1108, 31659), (13380, 19387), (9284, 23483), (4178, 2957), (4179, 2060), (4178, 19373), (4179, 2956), (4179, 2828), (4179, 2572), (4179, 3084), (4179, 2056), (4179, 10252), (4178, 19341), (8274, 7053), (8275, 6156), (8275, 6152), (8274, 23469), (8275, 7052), (8275, 6924), (8275, 6668), (8275, 7180), (8274, 23437)]
private def lf_7 : List (Nat × Nat) := [(13419, 2068), (13419, 2964), (13419, 2836), (13419, 2580), (961, 14364), (977, 14348), (993, 14364), (86, 32681), (13281, 2072), (9185, 6168), (17345, 14364), (4182, 27561), (8270, 20401), (8270, 19377), (5073, 10252), (9169, 6152), (5202, 2957), (5203, 2060), (5202, 19373), (5203, 2956), (5203, 2828), (5203, 2572), (5203, 2056), (5203, 10252), (5202, 19341), (9298, 7053), (9299, 6156), (9299, 6152), (9298, 23469), (9299, 7052), (9299, 6924), (9299, 6668)]
private def lf_8 : List (Nat × Nat) := [(9298, 23437), (1115, 15236), (1115, 11140), (13514, 18485), (89, 3078), (81, 16270), (97, 16270), (65, 16270), (13514, 19253), (13514, 18997), (1113, 2054), (12494, 18481), (4177, 3078), (8273, 3078), (16449, 16270), (1091, 15244), (1107, 15244), (1123, 15244), (1218, 30777), (1858, 30777), (1603, 14732), (13506, 18489), (9410, 22585), (17475, 15244), (67, 15244), (83, 15244), (99, 15244), (194, 30777), (834, 30777), (579, 14732), (12482, 18489), (8386, 22585)]
private def lf_9 : List (Nat × Nat) := [(16451, 15244), (96, 16270), (13260, 19507), (16448, 16270), (70, 30777), (86, 30761), (1124, 15242), (198, 30777), (326, 30777), (582, 30777), (1094, 30777), (12486, 18489), (8390, 22585), (17476, 15242), (12393, 3094), (102, 14361), (102, 30745), (16454, 14361), (13772, 18483), (12490, 19509), (194, 31805), (834, 31805), (12482, 19517), (8386, 23613), (1093, 15242), (70, 31801), (1109, 15242), (1125, 15242), (198, 31801), (1349, 14474), (1605, 14474), (12486, 19513)]
private def lf_10 : List (Nat × Nat) := [(8390, 23609), (17477, 15242), (12385, 3102), (12385, 2072), (12385, 3100), (12399, 2064), (4177, 2056), (8303, 6160), (4177, 12174), (8289, 7198), (8289, 6168), (8289, 7196), (8273, 6152), (89, 3076), (4177, 3076), (8273, 3076), (67, 16268), (91, 3076), (83, 16268), (99, 16268), (195, 3076), (835, 3076), (579, 15756), (4179, 3076), (8275, 3076), (16451, 16268), (1115, 15108), (1115, 11012), (193, 16142), (14154, 18613), (217, 3078), (209, 16142)]
private def lf_11 : List (Nat × Nat) := [(225, 16142), (1241, 2054), (12622, 18609), (4305, 3078), (8401, 3078), (16577, 16142), (705, 15630), (985, 3078), (977, 3078), (993, 3078), (961, 3078), (2009, 2054), (12622, 19121), (5073, 3078), (9153, 3078), (17345, 3078), (1091, 15116), (1107, 15116), (1123, 15116), (1219, 15116), (1603, 14604), (17475, 15116), (1859, 14360), (193, 16158), (12525, 3858), (12521, 3862), (225, 16158), (13545, 2070), (12513, 3870), (8417, 7966), (16577, 16158), (449, 15390)]
private def lf_12 : List (Nat × Nat) := [(13037, 3346), (12745, 3094), (481, 15390), (1473, 14366), (12737, 3102), (8641, 7198), (16833, 15390), (12399, 3856), (12399, 3984), (96, 16142), (13132, 19635), (16448, 16142), (12399, 3088), (67, 15132), (83, 15116), (99, 15132), (195, 15132), (835, 14360), (579, 14620), (13644, 18611), (12387, 2072), (8291, 6168), (16451, 15132), (12391, 2072), (8295, 6168), (8279, 2056), (8279, 6152), (13636, 18619), (4179, 11020), (213, 16138), (86, 30889), (86, 31913)]
private def lf_13 : List (Nat × Nat) := [(12513, 2072), (8417, 6168), (705, 14620), (87, 15112), (721, 14604), (993, 14360), (87, 15240), (87, 16136), (17345, 14360), (4309, 12042), (4182, 26793), (12622, 19633), (4305, 12046), (8401, 6152), (449, 14360), (4821, 11530), (4183, 10504), (465, 6152), (481, 14360), (4183, 10632), (4183, 11528), (13642, 19125), (16833, 14360), (5203, 11020), (67, 16140), (83, 16140), (99, 16140), (195, 16140), (579, 15628), (16451, 16140), (12620, 18611), (88, 3076)]
private def lf_14 : List (Nat × Nat) := [(12748, 18483), (13132, 18611), (4176, 3076), (8272, 3076), (217, 3076), (4305, 3076), (8401, 3076), (449, 3076), (473, 3076), (465, 3076), (481, 3076), (4561, 3076), (8641, 3076), (16833, 3076), (95, 3456), (95, 3328), (95, 15616), (95, 11520), (1221, 15114), (70, 31929), (1237, 15114), (1253, 15114), (326, 31929), (582, 31929), (12614, 19641), (8518, 23737), (17605, 15114), (71, 14344), (87, 14344), (103, 14344), (199, 14344), (327, 14344)]
private def lf_15 : List (Nat × Nat) := [(583, 14344), (1095, 14344), (16455, 14344), (12773, 3098), (12391, 3096), (4183, 10248), (8677, 7194), (8295, 7192), (13289, 3094), (14313, 2070), (13281, 3102), (9185, 7198), (28750, 2993), (977, 15406), (29771, 2100), (977, 14376), (28751, 2096), (28751, 2992), (28751, 2864), (28751, 2608), (977, 15404), (29770, 2997), (469, 15402), (87, 14376), (29771, 2996), (29771, 2868), (29771, 2612), (87, 15400), (12395, 3092), (12387, 3100), (8291, 7196), (96, 32671)]
private def lf_16 : List (Nat × Nat) := [(16448, 15420), (961, 15420), (13289, 3092), (13281, 3100), (9185, 7196), (17345, 15420), (449, 15420), (12777, 3092), (465, 15404), (12769, 3100), (8673, 7196), (12781, 3090), (28751, 3120), (12399, 3600), (12398, 20369), (79, 15408), (207, 15408), (335, 15408), (591, 15408), (8303, 7184), (4175, 11312), (4303, 11312), (4431, 11312), (4687, 11312), (4565, 11306), (4183, 10280), (4183, 11304), (24655, 6192)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 150 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 150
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

private def g_s1 : Graph := extend g_0 13 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 4 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 10

private def g_s3 : Graph := extend g_s2 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_s3 2 4) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 2 10

private def g_s5 : Graph := extend g_s4 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 12 (extend g_s5 9 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 961) (b := 15388) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13257) (b := 3092) sub' (by decide)
  · exact good_sound (a := 1094) (b := 31673) sub' (by decide)
  · exact good_sound (a := 993) (b := 15388) sub' (by decide)
  · exact good_sound (a := 961) (b := 15388) sub' (by decide)
  · exact good_sound (a := 961) (b := 15388) sub' (by decide)
  · exact good_sound (a := 961) (b := 15388) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 12 _ sub' cert_3
  · exact good_sound (a := 1094) (b := 31673) sub' (by decide)
  · exact good_sound (a := 13249) (b := 3100) sub' (by decide)
  · exact good_sound (a := 9153) (b := 7196) sub' (by decide)
  · exact good_sound (a := 17345) (b := 15388) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1092) (b := 31675) sub' (by decide)
  · exact good_sound (a := 12392) (b := 3092) sub' (by decide)
  · exact good_sound (a := 80) (b := 32687) sub' (by decide)
  · exact good_sound (a := 96) (b := 16287) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1476) (b := 30779) sub' (by decide)
  · exact good_sound (a := 1348) (b := 30907) sub' (by decide)
  · exact good_sound (a := 1604) (b := 30907) sub' (by decide)
  · exact good_sound (a := 1092) (b := 31675) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 12384) (b := 3100) sub' (by decide)
  · exact good_sound (a := 8288) (b := 7196) sub' (by decide)
  · exact good_sound (a := 16448) (b := 16287) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 71) (b := 15384) sub' (by decide)
  · exact good_sound (a := 71) (b := 15384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 103) (b := 15384) sub' (by decide)
  · exact good_sound (a := 71) (b := 15384) sub' (by decide)
  · exact good_sound (a := 199) (b := 15384) sub' (by decide)
  · exact good_sound (a := 327) (b := 15384) sub' (by decide)
  · exact good_sound (a := 583) (b := 15384) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12359) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8263) (b := 7192) sub' (by decide)
  · exact good_sound (a := 16455) (b := 15384) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 15388) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12363) (b := 3092) sub' (by decide)
  · exact good_sound (a := 82) (b := 31661) sub' (by decide)
  · exact good_sound (a := 99) (b := 15388) sub' (by decide)
  · exact good_sound (a := 66) (b := 32701) sub' (by decide)
  · exact good_sound (a := 195) (b := 15388) sub' (by decide)
  · exact good_sound (a := 835) (b := 15388) sub' (by decide)
  · exact good_sound (a := 579) (b := 15388) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 12355) (b := 3100) sub' (by decide)
  · exact good_sound (a := 8259) (b := 7196) sub' (by decide)
  · exact good_sound (a := 16451) (b := 15388) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 28 (extend g_s1 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 30 (extend g_s1 4 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13418) (b := 2965) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 13387) (b := 2068) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13387) (b := 2964) sub' (by decide)
  · exact good_sound (a := 13387) (b := 2836) sub' (by decide)
  · exact good_sound (a := 13387) (b := 2580) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 12367) (b := 2064) sub' (by decide)
  · exact sound deg 3 28 _ sub' cert_4
  · exact sound deg 5 30 _ sub' cert_5
  · exact good_sound (a := 13418) (b := 19349) sub' (by decide)

private def g_s6 : Graph := extend g_0 13 2

private def g_s7 : Graph := extend g_s6 10 11

private def g_s8 : Graph := extend g_s7 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 37 (extend g_s8 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 44 (extend g_s8 6 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12364) (b := 20403) sub' (by decide)
  · exact good_sound (a := 12364) (b := 20403) sub' (by decide)
  · exact good_sound (a := 80) (b := 32687) sub' (by decide)
  · exact good_sound (a := 96) (b := 14348) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12748) (b := 19507) sub' (by decide)
  · exact good_sound (a := 12620) (b := 19635) sub' (by decide)
  · exact good_sound (a := 12876) (b := 19635) sub' (by decide)
  · exact sound deg 4 37 _ sub' cert_6
  · exact sound deg 6 44 _ sub' cert_7
  · exact good_sound (a := 12364) (b := 20403) sub' (by decide)
  · exact good_sound (a := 12364) (b := 20403) sub' (by decide)
  · exact good_sound (a := 16448) (b := 14348) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1114) (b := 2949) sub' (by decide)
  · exact good_sound (a := 477) (b := 3074) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2052) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1114) (b := 19365) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 1115) (b := 2948) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2820) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2564) sub' (by decide)
  · exact good_sound (a := 95) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1115) (b := 14340) sub' (by decide)
  · exact good_sound (a := 1115) (b := 10244) sub' (by decide)
  · exact good_sound (a := 1114) (b := 19333) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 53 (extend g_s6 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 54 (extend g_s6 10 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1091) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1091) (b := 14348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1107) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1123) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1091) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1219) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1859) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1603) (b := 14348) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact sound deg 2 53 _ sub' cert_8
  · exact sound deg 2 54 _ sub' cert_9
  · exact good_sound (a := 17475) (b := 14348) sub' (by decide)

private def g_s9 : Graph := extend g_0 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 56 (extend g_s9 11 1) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 58 (extend g_s10 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 72 (extend g_s10 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 74 (extend g_s10 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 77 (extend g_s10 0 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13514) (b := 18485) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_11
  · exact good_sound (a := 81) (b := 16270) sub' (by decide)
  · exact good_sound (a := 97) (b := 16270) sub' (by decide)
  · exact good_sound (a := 65) (b := 16270) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13514) (b := 19253) sub' (by decide)
  · exact good_sound (a := 13514) (b := 18997) sub' (by decide)
  · exact sound deg 3 72 _ sub' cert_12
  · exact good_sound (a := 12494) (b := 18481) sub' (by decide)
  · exact sound deg 3 74 _ sub' cert_13
  · exact sound deg 3 77 _ sub' cert_14
  · exact good_sound (a := 16449) (b := 16270) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 79 (extend g_s9 11 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1114) (b := 2949) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_10
  · exact good_sound (a := 1115) (b := 2052) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1114) (b := 19365) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 1115) (b := 2948) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2820) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2564) sub' (by decide)
  · exact sound deg 4 79 _ sub' cert_15
  · exact absurd rfl hne
  · exact good_sound (a := 1115) (b := 15236) sub' (by decide)
  · exact good_sound (a := 1115) (b := 11140) sub' (by decide)
  · exact good_sound (a := 1114) (b := 19333) sub' (by decide)

private def g_s11 : Graph := extend g_0 13 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 83 (extend g_s11 11 1) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 86 (extend g_s12 10 8) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 91 (extend g_s13 6 10) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 101 (extend g_s14 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 104 (extend g_s14 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 106 (extend g_s14 4 13) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13418) (b := 2965) sub' (by decide)
  · exact good_sound (a := 12749) (b := 3090) sub' (by decide)
  · exact good_sound (a := 13419) (b := 2068) sub' (by decide)
  · exact sound deg 4 101 _ sub' cert_19
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13419) (b := 2964) sub' (by decide)
  · exact good_sound (a := 13419) (b := 2836) sub' (by decide)
  · exact good_sound (a := 13419) (b := 2580) sub' (by decide)
  · exact good_sound (a := 12399) (b := 3088) sub' (by decide)
  · exact good_sound (a := 12399) (b := 2064) sub' (by decide)
  · exact sound deg 3 104 _ sub' cert_20
  · exact sound deg 6 106 _ sub' cert_21
  · exact good_sound (a := 13418) (b := 19349) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12620) (b := 19635) sub' (by decide)
  · exact good_sound (a := 12620) (b := 19635) sub' (by decide)
  · exact good_sound (a := 80) (b := 32687) sub' (by decide)
  · exact good_sound (a := 96) (b := 16142) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12748) (b := 19507) sub' (by decide)
  · exact good_sound (a := 12620) (b := 19635) sub' (by decide)
  · exact good_sound (a := 13132) (b := 19635) sub' (by decide)
  · exact sound deg 6 91 _ sub' cert_18
  · exact node_14 deg sub'
  · exact good_sound (a := 12620) (b := 19635) sub' (by decide)
  · exact good_sound (a := 12620) (b := 19635) sub' (by decide)
  · exact good_sound (a := 16448) (b := 16142) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 111 (extend g_s12 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 112 (extend g_s12 10 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1091) (b := 15116) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15116) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1107) (b := 15116) sub' (by decide)
  · exact good_sound (a := 1123) (b := 15116) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15116) sub' (by decide)
  · exact good_sound (a := 1219) (b := 15116) sub' (by decide)
  · exact sound deg 4 86 _ sub' cert_17
  · exact good_sound (a := 1603) (b := 14604) sub' (by decide)
  · exact absurd rfl hne
  · exact node_13 deg sub'
  · exact sound deg 2 111 _ sub' cert_22
  · exact sound deg 2 112 _ sub' cert_23
  · exact good_sound (a := 17475) (b := 15116) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 113 (extend g_s11 11 10) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1114) (b := 2949) sub' (by decide)
  · exact sound deg 3 83 _ sub' cert_16
  · exact good_sound (a := 1115) (b := 2052) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1114) (b := 19365) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 1115) (b := 2948) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2820) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2564) sub' (by decide)
  · exact sound deg 6 113 _ sub' cert_24
  · exact absurd rfl hne
  · exact good_sound (a := 1115) (b := 15108) sub' (by decide)
  · exact good_sound (a := 1115) (b := 11012) sub' (by decide)
  · exact good_sound (a := 1114) (b := 19333) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 4 119 (extend g_0 13 11) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_0 13 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 126 (extend g_s15 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 3 129 (extend g_s15 4 3) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s15 4 10

private def g_s17 : Graph := extend g_s16 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 133 (extend g_s17 2 4) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 6 135 (extend g_s18 5 10) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 29770) (b := 2997) sub' (by decide)
  · exact good_sound (a := 1477) (b := 14394) sub' (by decide)
  · exact good_sound (a := 29771) (b := 2100) sub' (by decide)
  · exact good_sound (a := 1095) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1095) (b := 14392) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 29771) (b := 2996) sub' (by decide)
  · exact good_sound (a := 29771) (b := 2868) sub' (by decide)
  · exact good_sound (a := 29771) (b := 2612) sub' (by decide)
  · exact sound deg 6 135 _ sub' cert_29
  · exact good_sound (a := 1095) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1095) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1095) (b := 14392) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 71) (b := 15384) sub' (by decide)
  · exact good_sound (a := 71) (b := 15384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 133 _ sub' cert_28
  · exact good_sound (a := 103) (b := 15384) sub' (by decide)
  · exact good_sound (a := 71) (b := 15384) sub' (by decide)
  · exact good_sound (a := 199) (b := 15384) sub' (by decide)
  · exact good_sound (a := 327) (b := 15384) sub' (by decide)
  · exact good_sound (a := 583) (b := 15384) sub' (by decide)
  · exact node_18 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12391) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8295) (b := 7192) sub' (by decide)
  · exact good_sound (a := 16455) (b := 15384) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 15388) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12395) (b := 3092) sub' (by decide)
  · exact good_sound (a := 82) (b := 31661) sub' (by decide)
  · exact good_sound (a := 99) (b := 15388) sub' (by decide)
  · exact good_sound (a := 66) (b := 32701) sub' (by decide)
  · exact good_sound (a := 195) (b := 15388) sub' (by decide)
  · exact good_sound (a := 835) (b := 15388) sub' (by decide)
  · exact good_sound (a := 579) (b := 15388) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_17 deg sub'
  · exact good_sound (a := 12387) (b := 3100) sub' (by decide)
  · exact good_sound (a := 8291) (b := 7196) sub' (by decide)
  · exact good_sound (a := 16451) (b := 15388) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 144 (extend g_s15 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 5 146 (extend g_s15 4 13) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13418) (b := 2965) sub' (by decide)
  · exact sound deg 3 126 _ sub' cert_26
  · exact good_sound (a := 13419) (b := 2068) sub' (by decide)
  · exact sound deg 3 129 _ sub' cert_27
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13419) (b := 2964) sub' (by decide)
  · exact good_sound (a := 13419) (b := 2836) sub' (by decide)
  · exact good_sound (a := 13419) (b := 2580) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 12399) (b := 2064) sub' (by decide)
  · exact sound deg 3 144 _ sub' cert_30
  · exact sound deg 5 146 _ sub' cert_31
  · exact good_sound (a := 13418) (b := 19349) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 13386) (b := 19381) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 13386) (b := 19381) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13386) (b := 19381) sub' (by decide)
  · exact node_9 deg sub'
  · exact node_11 deg sub'
  · exact good_sound (a := 13898) (b := 18869) sub' (by decide)
  · exact good_sound (a := 13386) (b := 19381) sub' (by decide)
  · exact sound deg 4 119 _ sub' cert_25
  · exact good_sound (a := 13386) (b := 19381) sub' (by decide)
  · exact absurd rfl hne
  · exact node_15 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30088

theorem PEqualNP.Outside.L_lib_30088 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30088.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
