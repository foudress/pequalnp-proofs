import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30113

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [5, 6], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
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
  a.testBit 0 && b.testBit 5 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [162, 1, 0, 0, 0, 8, 61, 162, 162, 107, 116, 127, 163, 164]), (6, [0, 0, 2, 165, 166, 167, 0, 6, 7, 168, 169, 170, 167, 167]), (3, [171, 171, 3, 0, 0, 0, 4, 172, 173, 171, 171, 5, 174, 175]), (10, [176, 176, 0, 0, 177, 178, 178, 179, 180, 176, 0, 181, 182, 183]), (13, [0, 184, 185, 186, 187, 188, 0, 189, 190, 191, 192, 193, 188, 0]), (11, [194, 194, 195, 194, 195, 0, 0, 196, 197, 194, 194, 0, 198, 199]), (8, [200, 0, 0, 201, 202, 203, 203, 203, 0, 204, 205, 206, 203, 203]), (8, [200, 0, 0, 207, 208, 209, 209, 203, 0, 210, 211, 212, 209, 209]), (13, [0, 184, 213, 214, 9, 215, 0, 216, 217, 218, 219, 60, 215, 0]), (12, [10, 220, 221, 222, 46, 223, 0, 224, 225, 226, 227, 59, 0, 0]), (3, [228, 228, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 11, 23]), (5, [12, 235, 236, 237, 238, 0, 0, 239, 240, 241, 242, 243, 0, 244]), (10, [245, 245, 0, 0, 246, 247, 248, 249, 250, 245, 0, 251, 13, 252]), (8, [200, 0, 0, 253, 14, 16, 254, 200, 0, 255, 256, 257, 258, 259]), (11, [260, 15, 260, 260, 260, 0, 0, 260, 260, 261, 262, 0, 263, 264]), (6, [0, 0, 265, 266, 267, 268, 0, 269, 270, 271, 272, 273, 274, 275]), (9, [276, 276, 0, 17, 277, 278, 279, 280, 281, 0, 0, 282, 20, 283]), (6, [0, 0, 284, 285, 267, 268, 0, 286, 287, 18, 288, 273, 19, 275]), (1, [289, 0, 0, 290, 291, 292, 293, 294, 295, 0, 296, 297, 298, 299]), (11, [274, 274, 274, 274, 274, 0, 0, 300, 301, 302, 303, 0, 263, 304]), (6, [0, 0, 305, 306, 267, 268, 0, 286, 287, 21, 307, 273, 22, 275]), (1, [289, 0, 0, 290, 291, 292, 293, 294, 295, 0, 296, 297, 298, 299]), (11, [274, 274, 274, 274, 274, 0, 0, 300, 301, 302, 303, 0, 263, 304]), (5, [24, 235, 308, 237, 309, 0, 0, 310, 311, 241, 242, 312, 0, 35]), (10, [245, 245, 0, 0, 313, 314, 248, 249, 250, 245, 0, 251, 314, 25]), (8, [200, 0, 0, 315, 26, 28, 254, 200, 0, 316, 317, 257, 318, 259]), (11, [260, 27, 260, 260, 260, 0, 0, 260, 260, 261, 262, 0, 319, 320]), (6, [0, 0, 183, 266, 321, 322, 0, 323, 324, 271, 272, 325, 322, 274]), (9, [276, 276, 0, 29, 326, 327, 279, 280, 281, 0, 0, 282, 327, 32]), (6, [0, 0, 328, 329, 321, 322, 0, 330, 331, 30, 332, 325, 322, 31]), (1, [289, 0, 0, 333, 334, 335, 293, 294, 295, 0, 336, 297, 337, 299]), (11, [274, 274, 274, 274, 274, 0, 0, 300, 301, 302, 303, 0, 338, 320])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 339, 340, 321, 322, 0, 330, 331, 33, 341, 325, 322, 34]), (1, [289, 0, 0, 333, 334, 335, 293, 294, 295, 0, 336, 297, 337, 299]), (11, [274, 274, 274, 274, 274, 0, 0, 300, 301, 302, 303, 0, 338, 320]), (10, [245, 245, 0, 0, 313, 314, 248, 249, 250, 245, 0, 251, 342, 36]), (8, [200, 0, 0, 315, 37, 39, 254, 200, 0, 316, 317, 257, 318, 259]), (11, [260, 38, 260, 260, 260, 0, 0, 260, 260, 261, 262, 0, 319, 320]), (6, [0, 0, 183, 266, 321, 322, 0, 323, 324, 271, 272, 325, 322, 274]), (9, [276, 276, 0, 40, 326, 327, 279, 280, 281, 0, 0, 282, 343, 43]), (6, [0, 0, 328, 329, 321, 322, 0, 330, 331, 41, 332, 325, 322, 42]), (1, [289, 0, 0, 333, 334, 335, 293, 294, 295, 0, 336, 297, 337, 299]), (11, [274, 274, 274, 274, 274, 0, 0, 300, 301, 302, 303, 0, 338, 320]), (6, [0, 0, 339, 340, 321, 322, 0, 330, 331, 44, 341, 325, 322, 45]), (1, [289, 0, 0, 333, 334, 335, 293, 294, 295, 0, 336, 297, 337, 299]), (11, [274, 274, 274, 274, 274, 0, 0, 300, 301, 302, 303, 0, 338, 320]), (3, [228, 228, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 47, 344]), (5, [48, 235, 345, 237, 346, 0, 0, 347, 348, 241, 242, 349, 0, 350]), (10, [245, 245, 0, 0, 351, 352, 248, 249, 250, 245, 0, 251, 49, 353]), (8, [200, 0, 0, 354, 50, 52, 254, 200, 0, 355, 356, 257, 357, 259]), (11, [260, 51, 260, 260, 260, 0, 0, 260, 260, 261, 262, 0, 263, 264]), (6, [0, 0, 358, 266, 359, 274, 0, 360, 361, 271, 272, 362, 274, 274]), (9, [276, 276, 0, 53, 363, 364, 279, 280, 281, 0, 0, 282, 56, 365]), (11, [260, 54, 260, 260, 260, 0, 0, 260, 260, 55, 366, 0, 263, 264]), (6, [0, 0, 367, 266, 359, 274, 0, 368, 369, 271, 272, 362, 274, 274]), (1, [370, 0, 0, 371, 372, 373, 374, 375, 376, 0, 377, 297, 373, 378]), (11, [260, 57, 260, 260, 260, 0, 0, 260, 260, 58, 379, 0, 263, 264]), (6, [0, 0, 358, 266, 359, 274, 0, 368, 369, 271, 272, 362, 274, 274]), (1, [370, 0, 0, 371, 372, 373, 374, 375, 376, 0, 377, 297, 373, 378]), (4, [380, 380, 380, 381, 0, 0, 382, 383, 384, 385, 386, 0, 387, 388]), (4, [389, 389, 389, 390, 0, 0, 391, 392, 393, 394, 395, 0, 387, 396]), (11, [195, 62, 195, 69, 195, 0, 0, 195, 195, 83, 93, 0, 397, 320]), (6, [0, 0, 358, 266, 63, 274, 0, 398, 399, 400, 401, 65, 274, 274]), (3, [402, 402, 402, 0, 0, 0, 64, 403, 404, 405, 406, 407, 359, 321])]
private def br_2 : List (Nat × List Nat) := [(13, [0, 408, 185, 409, 410, 411, 0, 189, 190, 412, 413, 414, 411, 0]), (4, [415, 415, 415, 416, 0, 0, 66, 417, 418, 419, 420, 0, 421, 422]), (3, [423, 423, 423, 0, 0, 0, 67, 424, 425, 426, 427, 68, 362, 325]), (13, [0, 408, 185, 409, 410, 411, 0, 189, 190, 412, 413, 414, 411, 0]), (13, [0, 408, 428, 409, 410, 411, 0, 429, 430, 412, 413, 414, 411, 0]), (8, [200, 0, 0, 431, 431, 70, 72, 200, 0, 261, 262, 431, 357, 259]), (13, [0, 408, 71, 409, 409, 411, 0, 432, 433, 412, 413, 409, 411, 0]), (10, [434, 434, 0, 0, 435, 260, 436, 437, 438, 434, 0, 439, 260, 260]), (13, [0, 440, 441, 409, 409, 411, 0, 73, 80, 412, 413, 409, 411, 0]), (0, [0, 0, 442, 443, 443, 74, 444, 0, 445, 446, 447, 448, 449, 450]), (7, [451, 0, 75, 452, 452, 453, 77, 0, 0, 454, 455, 452, 453, 453]), (10, [456, 456, 0, 0, 457, 458, 459, 76, 460, 456, 0, 461, 458, 458]), (6, [0, 0, 179, 462, 462, 368, 0, 368, 368, 463, 464, 462, 368, 368]), (10, [456, 456, 0, 0, 457, 260, 459, 78, 79, 456, 0, 461, 260, 260]), (6, [0, 0, 179, 462, 462, 368, 0, 368, 368, 463, 464, 462, 368, 368]), (6, [0, 0, 465, 466, 466, 368, 0, 368, 368, 463, 464, 466, 368, 368]), (7, [467, 0, 468, 469, 469, 81, 470, 0, 0, 471, 472, 473, 474, 475]), (10, [476, 476, 0, 0, 477, 260, 478, 479, 82, 476, 0, 480, 260, 260]), (6, [0, 0, 180, 481, 481, 369, 0, 368, 369, 482, 483, 481, 369, 369]), (8, [200, 0, 0, 261, 261, 84, 86, 200, 0, 261, 261, 261, 357, 259]), (13, [0, 408, 85, 412, 412, 411, 0, 432, 433, 412, 412, 412, 411, 0]), (1, [370, 0, 0, 371, 484, 373, 374, 375, 376, 0, 485, 486, 373, 373]), (13, [0, 440, 487, 412, 412, 411, 0, 87, 91, 412, 412, 412, 411, 0]), (0, [0, 0, 442, 446, 488, 88, 444, 0, 445, 446, 446, 448, 449, 450]), (1, [489, 0, 0, 371, 490, 373, 491, 89, 90, 0, 485, 492, 373, 373]), (6, [0, 0, 294, 294, 294, 493, 0, 494, 495, 294, 294, 294, 493, 493]), (6, [0, 0, 295, 295, 295, 496, 0, 494, 494, 295, 295, 295, 496, 496]), (1, [497, 0, 0, 371, 498, 373, 499, 500, 92, 0, 485, 501, 373, 373]), (6, [0, 0, 295, 295, 295, 496, 0, 494, 502, 295, 295, 295, 496, 496]), (8, [200, 0, 0, 262, 262, 94, 96, 200, 0, 261, 262, 262, 357, 259]), (13, [0, 408, 95, 413, 413, 411, 0, 432, 433, 412, 413, 413, 411, 0]), (9, [503, 503, 0, 366, 504, 379, 505, 506, 507, 0, 0, 508, 379, 379])]
private def br_3 : List (Nat × List Nat) := [(13, [0, 440, 509, 413, 413, 411, 0, 97, 104, 412, 413, 413, 411, 0]), (0, [0, 0, 442, 447, 488, 98, 444, 0, 445, 446, 447, 448, 449, 450]), (7, [451, 0, 99, 455, 455, 453, 101, 0, 0, 454, 455, 455, 453, 453]), (9, [510, 510, 0, 511, 512, 513, 514, 100, 515, 0, 0, 516, 513, 513]), (6, [0, 0, 517, 518, 517, 519, 0, 519, 519, 520, 517, 517, 519, 519]), (9, [510, 510, 0, 366, 512, 379, 514, 102, 103, 0, 0, 516, 379, 379]), (6, [0, 0, 517, 518, 517, 519, 0, 519, 519, 520, 517, 517, 519, 519]), (6, [0, 0, 521, 518, 521, 519, 0, 519, 519, 520, 521, 521, 519, 519]), (7, [467, 0, 468, 472, 522, 105, 470, 0, 0, 471, 472, 473, 474, 475]), (9, [523, 523, 0, 366, 524, 379, 525, 526, 106, 0, 0, 527, 379, 379]), (6, [0, 0, 528, 529, 528, 530, 0, 519, 530, 531, 528, 528, 530, 530]), (1, [108, 0, 0, 532, 533, 534, 534, 109, 112, 0, 535, 536, 534, 534]), (6, [0, 0, 289, 537, 538, 539, 0, 540, 541, 289, 289, 542, 539, 539]), (6, [0, 0, 294, 543, 544, 493, 0, 110, 495, 294, 294, 545, 493, 493]), (8, [200, 0, 0, 546, 547, 548, 548, 548, 0, 111, 549, 550, 548, 548]), (13, [0, 184, 375, 551, 552, 553, 0, 554, 500, 375, 375, 555, 553, 0]), (6, [0, 0, 295, 556, 557, 496, 0, 113, 114, 295, 295, 558, 496, 496]), (7, [467, 0, 559, 560, 561, 562, 562, 0, 0, 559, 559, 563, 562, 562]), (8, [200, 0, 0, 564, 565, 566, 566, 548, 0, 115, 567, 568, 566, 566]), (13, [0, 184, 376, 569, 570, 571, 0, 554, 572, 376, 376, 573, 571, 0]), (9, [117, 574, 0, 575, 576, 574, 574, 118, 121, 0, 0, 577, 574, 574]), (13, [0, 184, 503, 578, 276, 579, 0, 510, 523, 218, 503, 580, 579, 0]), (13, [0, 184, 506, 581, 582, 583, 0, 119, 526, 218, 219, 584, 583, 0]), (8, [200, 0, 0, 585, 586, 587, 120, 587, 0, 588, 589, 590, 587, 587]), (6, [0, 0, 517, 591, 592, 593, 0, 593, 593, 594, 517, 595, 593, 593]), (13, [0, 184, 507, 581, 582, 583, 0, 122, 125, 218, 219, 584, 583, 0]), (7, [467, 0, 515, 596, 597, 598, 123, 0, 0, 599, 600, 601, 598, 598]), (8, [200, 0, 0, 585, 586, 587, 124, 587, 0, 588, 589, 590, 587, 587]), (6, [0, 0, 521, 591, 592, 593, 0, 593, 593, 594, 521, 595, 593, 593]), (8, [200, 0, 0, 602, 603, 604, 126, 587, 0, 605, 606, 607, 604, 604]), (6, [0, 0, 528, 608, 609, 610, 0, 593, 610, 611, 528, 612, 610, 610]), (11, [613, 128, 613, 137, 195, 0, 0, 613, 613, 142, 153, 0, 397, 320])]
private def br_4 : List (Nat × List Nat) := [(6, [0, 0, 129, 614, 615, 616, 0, 131, 133, 617, 618, 135, 616, 616]), (4, [619, 619, 620, 619, 0, 0, 130, 621, 622, 619, 619, 0, 623, 624]), (13, [0, 625, 626, 627, 628, 629, 0, 630, 631, 632, 633, 391, 629, 0]), (4, [634, 634, 620, 634, 0, 0, 132, 620, 620, 634, 634, 0, 635, 636]), (13, [0, 625, 626, 627, 628, 629, 0, 630, 631, 632, 633, 391, 629, 0]), (4, [637, 637, 620, 637, 0, 0, 134, 638, 620, 637, 637, 0, 639, 640]), (13, [0, 625, 626, 627, 628, 629, 0, 630, 631, 632, 633, 391, 629, 0]), (4, [415, 415, 415, 416, 0, 0, 136, 417, 418, 419, 420, 0, 421, 422]), (13, [0, 625, 626, 627, 628, 629, 0, 630, 631, 632, 633, 391, 629, 0]), (13, [0, 184, 138, 214, 641, 642, 0, 139, 140, 218, 219, 141, 642, 0]), (4, [643, 643, 620, 643, 0, 0, 626, 644, 645, 643, 643, 0, 387, 396]), (4, [646, 646, 620, 646, 0, 0, 630, 620, 620, 646, 646, 0, 387, 396]), (4, [647, 647, 620, 647, 0, 0, 631, 648, 620, 647, 647, 0, 387, 396]), (4, [649, 649, 649, 390, 0, 0, 391, 392, 393, 394, 395, 0, 387, 396]), (1, [143, 0, 0, 371, 650, 373, 373, 144, 147, 0, 485, 151, 373, 373]), (6, [0, 0, 289, 289, 289, 539, 0, 540, 541, 289, 289, 289, 539, 539]), (6, [0, 0, 294, 294, 294, 493, 0, 145, 495, 294, 294, 294, 493, 493]), (4, [634, 634, 620, 634, 0, 0, 146, 620, 620, 634, 634, 0, 635, 636]), (13, [0, 625, 375, 375, 375, 553, 0, 630, 500, 375, 375, 375, 553, 0]), (6, [0, 0, 295, 295, 295, 496, 0, 148, 149, 295, 295, 295, 496, 496]), (7, [467, 0, 559, 559, 559, 562, 562, 0, 0, 559, 559, 559, 562, 562]), (4, [637, 637, 620, 637, 0, 0, 150, 638, 620, 637, 637, 0, 639, 640]), (13, [0, 625, 376, 376, 376, 571, 0, 630, 631, 376, 376, 376, 571, 0]), (13, [0, 184, 486, 214, 641, 215, 0, 492, 501, 218, 219, 152, 215, 0]), (4, [651, 651, 651, 390, 0, 0, 391, 392, 393, 394, 395, 0, 652, 653]), (9, [154, 379, 0, 366, 654, 379, 379, 155, 157, 0, 0, 160, 379, 379]), (13, [0, 184, 503, 503, 503, 579, 0, 510, 523, 218, 503, 503, 579, 0]), (13, [0, 184, 506, 214, 641, 215, 0, 156, 526, 218, 219, 506, 215, 0]), (4, [646, 646, 620, 646, 0, 0, 630, 620, 620, 646, 646, 0, 387, 396]), (13, [0, 184, 507, 214, 641, 215, 0, 158, 159, 218, 219, 507, 215, 0]), (4, [646, 646, 620, 646, 0, 0, 630, 620, 620, 646, 646, 0, 387, 396]), (4, [647, 647, 620, 647, 0, 0, 631, 648, 620, 647, 647, 0, 387, 396])]
private def br_5 : List (Nat × List Nat) := [(13, [0, 184, 508, 214, 641, 215, 0, 516, 527, 218, 219, 161, 215, 0]), (4, [655, 655, 655, 390, 0, 0, 391, 392, 393, 394, 395, 0, 656, 657])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(389, 15994), (12677, 3706), (8581, 7802), (7, 14456), (7, 14448), (7, 12384), (7, 15992), (7, 15480), (7, 14432), (1547, 14452), (1675, 14452), (1803, 14452), (13835, 2164), (9739, 6260), (1539, 14460), (397, 15986), (397, 13922), (1667, 14460), (1795, 14460), (397, 15970), (13827, 2172), (9731, 6268), (2517, 13866), (1611, 14388), (7, 14392), (7, 14384), (7, 12320), (1611, 14772), (1611, 14644), (7, 15928), (7, 15416), (7, 14368)]
private def lf_1 : List (Nat × Nat) := [(3595, 12404), (2453, 13930), (3723, 12404), (3851, 12404), (15883, 116), (11787, 4212), (385, 15998), (7, 14840), (7, 14832), (7, 12768), (7, 16376), (7, 15864), (7, 14816), (7, 14712), (7, 14704), (7, 12640), (7, 16248), (7, 15736), (7, 14688), (3675, 12324), (2135, 12328), (2143, 12320), (3675, 12708), (3675, 12580), (2135, 13864), (2135, 13352), (2517, 5674), (3675, 4132), (2135, 4136), (2143, 4128), (3675, 4516), (3675, 4388)]
private def lf_2 : List (Nat × Nat) := [(2135, 5672), (2135, 5160), (15, 14384), (79, 14384), (143, 14384), (271, 14384), (527, 14384), (1039, 14384), (2127, 12336), (2517, 1578), (5643, 2100), (2135, 40), (4111, 2096), (5643, 2484), (5643, 2356), (2135, 1576), (2135, 1064), (4111, 2080), (4111, 10288), (1539, 14384), (4493, 3698), (4493, 1634), (1603, 14384), (1667, 14384), (1795, 14384), (3651, 12336), (4493, 11890), (4489, 3702), (449, 14384), (6017, 2174), (5505, 2686), (2497, 12336)]
private def lf_3 : List (Nat × Nat) := [(4481, 3710), (8577, 7806), (2461, 13922), (3993, 12390), (3481, 12902), (6549, 1642), (10653, 5730), (5635, 2172), (2071, 12392), (4111, 2160), (4111, 96), (4111, 2544), (4111, 2416), (2079, 13920), (2079, 13408), (4111, 2144), (2079, 12384), (4111, 10352), (515, 14384), (4493, 2674), (4493, 610), (579, 14384), (643, 14384), (771, 14384), (2627, 12336), (4493, 10866), (4619, 2164), (5635, 2168), (4111, 480), (4111, 352), (4619, 3188), (3, 15996)]
private def lf_4 : List (Nat × Nat) := [(4107, 3700), (4493, 2162), (4493, 98), (67, 14384), (131, 15996), (259, 15996), (5123, 2684), (2115, 12336), (4099, 3708), (8195, 7804), (2207, 12384), (2335, 12384), (2591, 12384), (3103, 12384), (10271, 4192), (4611, 2172), (4611, 2168), (4611, 3196), (9739, 2100), (8207, 2096), (9739, 2484), (9739, 2356), (8207, 2080), (8589, 7794), (8589, 5730), (8585, 7798), (10113, 6270), (9601, 6782), (4481, 11902), (6557, 9826), (10645, 5738), (8207, 6256)]
private def lf_5 : List (Nat × Nat) := [(8207, 4192), (8207, 6640), (8207, 6512), (8207, 6240), (8589, 6770), (8589, 4706), (8715, 6260), (9731, 6264), (8207, 4576), (8207, 4448), (8715, 7284), (8203, 7796), (8589, 6258), (8589, 4194), (9219, 6780), (4099, 11900), (6175, 8288), (8707, 6268), (8707, 6264), (8707, 7292), (5635, 10288), (4611, 10288), (8207, 6192), (3675, 36), (4175, 2096), (3675, 420), (3675, 292), (4175, 2080), (4175, 10288), (12685, 3698), (12685, 1634), (9731, 6192)]
private def lf_6 : List (Nat × Nat) := [(12681, 3702), (14217, 2166), (13705, 2678), (12673, 3710), (3611, 12388), (12303, 2160), (12303, 2544), (12303, 2416), (12303, 2144), (12685, 2674), (12685, 610), (8707, 6192), (3477, 12906), (2587, 12388), (2079, 12768), (2079, 12640), (3, 15932), (2965, 12394), (12685, 2162), (2973, 12386), (67, 15932), (131, 15932), (259, 15932), (2973, 13410), (8195, 7740), (3485, 12898), (23, 6176), (31, 6176), (95, 6176), (159, 6176), (287, 6176), (543, 6176)]
private def lf_7 : List (Nat × Nat) := [(1055, 6176), (12693, 1642), (8223, 6176), (23, 14368), (31, 14368), (95, 14368), (159, 14368), (287, 14368), (543, 14368), (1055, 14368), (8597, 5738), (14741, 1642), (3611, 12772), (3611, 12644), (2071, 13928), (2071, 13416), (15, 14448), (143, 14448), (271, 14448), (527, 14448), (1039, 14448), (2063, 12400), (453, 15930), (71, 14392), (71, 14384), (71, 12320), (71, 15928), (71, 15416), (71, 14368), (23, 14432), (31, 14432), (159, 14432)]
private def lf_8 : List (Nat × Nat) := [(287, 14432), (543, 14432), (1055, 14432), (12319, 2144), (8223, 6240), (15, 14432), (143, 14432), (271, 14432), (527, 14432), (1039, 14432), (3595, 12340), (3595, 12724), (3595, 12596), (2457, 13926), (71, 12704), (71, 12576), (1539, 14396), (3667, 12332), (1603, 14396), (1667, 14396), (1795, 14396), (3651, 12348), (449, 15934), (449, 14396), (69, 16314), (2073, 14310), (65, 16318), (321, 16062), (3609, 12774), (3097, 13286), (2113, 14270), (12289, 3710)]
private def lf_9 : List (Nat × Nat) := [(8193, 7806), (129, 15998), (71, 14520), (71, 12448), (71, 16056), (71, 15544), (1539, 14780), (3667, 12716), (2205, 13922), (1603, 14780), (1795, 14524), (3651, 12732), (1667, 14456), (2079, 14304), (2079, 13792), (1795, 14588), (1795, 14584), (129, 16254), (197, 16186), (2201, 14182), (193, 16190), (3737, 12646), (3225, 13158), (2241, 14142), (12417, 3710), (8321, 7806), (1539, 14652), (3667, 12588), (1603, 14652), (1667, 14652), (3651, 12604), (1795, 14456)]
private def lf_10 : List (Nat × Nat) := [(2079, 14176), (2079, 13664), (2131, 12332), (2965, 13418), (2115, 12348), (449, 15932), (2129, 14254), (3, 16316), (2131, 12716), (67, 16316), (2115, 12732), (131, 12384), (2591, 12768), (131, 16252), (259, 12384), (3, 16188), (2131, 12588), (67, 16188), (131, 16188), (2115, 12604), (2591, 12640), (515, 15420), (2643, 12332), (579, 15420), (643, 15420), (771, 15420), (2627, 12348), (449, 15420), (515, 15804), (3221, 12906), (2643, 12716), (3229, 12898)]
private def lf_11 : List (Nat × Nat) := [(579, 15804), (771, 15548), (2627, 12732), (643, 15484), (3095, 12776), (3103, 12768), (3103, 13280), (771, 15612), (2257, 14126), (515, 15676), (2643, 12588), (579, 15676), (643, 15676), (2627, 12604), (771, 15484), (3095, 12648), (3103, 12640), (3103, 13152), (901, 14458), (901, 14450), (901, 12386), (901, 15482), (901, 14434), (3, 14456), (3, 14448), (3, 12384), (3, 16380), (3, 16252), (3, 14432), (131, 14456), (131, 14448), (131, 14432)]
private def lf_12 : List (Nat × Nat) := [(519, 14840), (519, 14832), (519, 12768), (519, 15864), (519, 14816), (131, 14392), (131, 14384), (131, 12320), (2135, 14248), (131, 14368), (259, 14456), (259, 14448), (259, 14432), (259, 16124), (259, 14584), (259, 14576), (259, 12512), (259, 14560), (519, 14712), (519, 14704), (519, 12640), (519, 15736), (519, 14688), (259, 14392), (259, 14384), (259, 12320), (2135, 14120), (259, 14368), (1413, 12898), (1413, 14970), (1413, 14962), (1413, 14946)]
private def lf_13 : List (Nat × Nat) := [(515, 14392), (515, 12320), (515, 14368), (1031, 14392), (1031, 14384), (1031, 12320), (1031, 14368), (1031, 14776), (1031, 14768), (1031, 12704), (1031, 13216), (2135, 13736), (1031, 14752), (1031, 14840), (1031, 14832), (1031, 12768), (1031, 13280), (1031, 14816), (1031, 14520), (1031, 14512), (1031, 12448), (2135, 13992), (2135, 13480), (1031, 14496), (1031, 14648), (1031, 14640), (1031, 12576), (1031, 13088), (2135, 13608), (1031, 14624), (1031, 14712), (1031, 14704)]
private def lf_14 : List (Nat × Nat) := [(1031, 12640), (1031, 13152), (1031, 14688), (2437, 13946), (2055, 12408), (2055, 12400), (2055, 12384), (2055, 13944), (2055, 13432), (1563, 14436), (405, 13930), (1691, 14436), (1819, 14436), (13851, 2148), (9755, 6244), (469, 13866), (1627, 14372), (2055, 12344), (2055, 12336), (2055, 12320), (1627, 14756), (1627, 14628), (2055, 13880), (2055, 13368), (1563, 14820), (13851, 2532), (9755, 6628), (1563, 14692), (1691, 14692), (13851, 2404), (9755, 6500), (2119, 12336)]
private def lf_15 : List (Nat × Nat) := [(2079, 12320), (1563, 14372), (1691, 14372), (1819, 14372), (1563, 14756), (1563, 14628), (1691, 14628), (23, 14376), (2949, 12402), (23, 15912), (12701, 2146), (8605, 6242), (3461, 12914), (23, 15400), (12701, 2658), (8605, 6754)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 1 (extend g_0 2 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 5

private def g_s2 : Graph := extend g_s1 13 4

private def g_s3 : Graph := extend g_s2 12 0

private def g_s4 : Graph := extend g_s3 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 12 (extend g_s4 5 0) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 12 _ sub' cert_1
  · exact good_sound (a := 2517) (b := 1578) sub' (by decide)
  · exact good_sound (a := 5643) (b := 2100) sub' (by decide)
  · exact good_sound (a := 2135) (b := 40) sub' (by decide)
  · exact good_sound (a := 4111) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5643) (b := 2484) sub' (by decide)
  · exact good_sound (a := 5643) (b := 2356) sub' (by decide)
  · exact good_sound (a := 2135) (b := 1576) sub' (by decide)
  · exact good_sound (a := 2135) (b := 1064) sub' (by decide)
  · exact good_sound (a := 4111) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4111) (b := 10288) sub' (by decide)

private def g_s5 : Graph := extend g_s3 3 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 24 (extend g_s5 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 35 (extend g_s5 5 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 24 _ sub' cert_2
  · exact good_sound (a := 2517) (b := 1578) sub' (by decide)
  · exact good_sound (a := 9739) (b := 2100) sub' (by decide)
  · exact good_sound (a := 2135) (b := 40) sub' (by decide)
  · exact good_sound (a := 8207) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 9739) (b := 2484) sub' (by decide)
  · exact good_sound (a := 9739) (b := 2356) sub' (by decide)
  · exact good_sound (a := 2135) (b := 1576) sub' (by decide)
  · exact good_sound (a := 2135) (b := 1064) sub' (by decide)
  · exact good_sound (a := 8207) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 35 _ sub' cert_3

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 79) (b := 14384) sub' (by decide)
  · exact good_sound (a := 143) (b := 14384) sub' (by decide)
  · exact good_sound (a := 271) (b := 14384) sub' (by decide)
  · exact good_sound (a := 527) (b := 14384) sub' (by decide)
  · exact good_sound (a := 1039) (b := 14384) sub' (by decide)
  · exact good_sound (a := 2127) (b := 12336) sub' (by decide)
  · exact node_4 deg sub'
  · exact node_5 deg sub'

private def g_s6 : Graph := extend g_s2 12 4

private def g_s7 : Graph := extend g_s6 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 48 (extend g_s7 5 0) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 48 _ sub' cert_4
  · exact good_sound (a := 2517) (b := 1578) sub' (by decide)
  · exact good_sound (a := 3675) (b := 36) sub' (by decide)
  · exact good_sound (a := 2135) (b := 40) sub' (by decide)
  · exact good_sound (a := 4175) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3675) (b := 420) sub' (by decide)
  · exact good_sound (a := 3675) (b := 292) sub' (by decide)
  · exact good_sound (a := 2135) (b := 1576) sub' (by decide)
  · exact good_sound (a := 2135) (b := 1064) sub' (by decide)
  · exact good_sound (a := 4175) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4175) (b := 10288) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 79) (b := 14384) sub' (by decide)
  · exact good_sound (a := 143) (b := 14384) sub' (by decide)
  · exact good_sound (a := 271) (b := 14384) sub' (by decide)
  · exact good_sound (a := 527) (b := 14384) sub' (by decide)
  · exact good_sound (a := 1039) (b := 14384) sub' (by decide)
  · exact good_sound (a := 2127) (b := 12336) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8207) (b := 6192) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 59 (extend g_s2 12 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 2517) (b := 5674) sub' (by decide)
  · exact good_sound (a := 3675) (b := 4132) sub' (by decide)
  · exact good_sound (a := 2135) (b := 4136) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2143) (b := 4128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3675) (b := 4516) sub' (by decide)
  · exact good_sound (a := 3675) (b := 4388) sub' (by decide)
  · exact good_sound (a := 2135) (b := 5672) sub' (by decide)
  · exact good_sound (a := 2135) (b := 5160) sub' (by decide)
  · exact sound deg 2 59 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 60 (extend g_s1 13 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2517) (b := 13866) sub' (by decide)
  · exact good_sound (a := 3675) (b := 12324) sub' (by decide)
  · exact good_sound (a := 2135) (b := 12328) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2143) (b := 12320) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3675) (b := 12708) sub' (by decide)
  · exact good_sound (a := 3675) (b := 12580) sub' (by decide)
  · exact good_sound (a := 2135) (b := 13864) sub' (by decide)
  · exact good_sound (a := 2135) (b := 13352) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_6
  · exact good_sound (a := 2143) (b := 12320) sub' (by decide)
  · exact absurd rfl hne

private def g_s8 : Graph := extend g_0 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 62 (extend g_s8 11 1) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 70 (extend g_s9 8 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 72 (extend g_s9 8 6) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2457) (b := 13926) sub' (by decide)
  · exact good_sound (a := 2457) (b := 13926) sub' (by decide)
  · exact sound deg 3 70 _ sub' cert_8
  · exact sound deg 6 72 _ sub' cert_9
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3993) (b := 12390) sub' (by decide)
  · exact good_sound (a := 3481) (b := 12902) sub' (by decide)
  · exact good_sound (a := 2457) (b := 13926) sub' (by decide)
  · exact good_sound (a := 12673) (b := 3710) sub' (by decide)
  · exact good_sound (a := 8577) (b := 7806) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 83 (extend g_s8 11 9) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s8 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 94 (extend g_s10 8 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 96 (extend g_s10 8 6) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3481) (b := 12902) sub' (by decide)
  · exact good_sound (a := 3481) (b := 12902) sub' (by decide)
  · exact sound deg 3 94 _ sub' cert_11
  · exact sound deg 6 96 _ sub' cert_12
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3993) (b := 12390) sub' (by decide)
  · exact good_sound (a := 3481) (b := 12902) sub' (by decide)
  · exact good_sound (a := 3481) (b := 12902) sub' (by decide)
  · exact good_sound (a := 12673) (b := 3710) sub' (by decide)
  · exact good_sound (a := 8577) (b := 7806) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2453) (b := 13930) sub' (by decide)
  · exact sound deg 5 62 _ sub' cert_7
  · exact good_sound (a := 2453) (b := 13930) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2453) (b := 13930) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2453) (b := 13930) sub' (by decide)
  · exact good_sound (a := 2453) (b := 13930) sub' (by decide)
  · exact sound deg 6 83 _ sub' cert_10
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 14741) (b := 1642) sub' (by decide)
  · exact good_sound (a := 10645) (b := 5738) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 107 (extend g_0 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 116 (extend g_0 2 10) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_0 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 128 (extend g_s11 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 137 (extend g_s11 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 142 (extend g_s11 11 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 153 (extend g_s11 11 10) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 13946) sub' (by decide)
  · exact sound deg 4 128 _ sub' cert_15
  · exact good_sound (a := 2437) (b := 13946) sub' (by decide)
  · exact sound deg 3 137 _ sub' cert_16
  · exact good_sound (a := 2453) (b := 13930) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2437) (b := 13946) sub' (by decide)
  · exact good_sound (a := 2437) (b := 13946) sub' (by decide)
  · exact sound deg 5 142 _ sub' cert_17
  · exact sound deg 4 153 _ sub' cert_18
  · exact absurd rfl hne
  · exact good_sound (a := 14741) (b := 1642) sub' (by decide)
  · exact good_sound (a := 10645) (b := 5738) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 15994) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact node_8 deg sub'
  · exact good_sound (a := 389) (b := 15994) sub' (by decide)
  · exact good_sound (a := 389) (b := 15994) sub' (by decide)
  · exact sound deg 5 107 _ sub' cert_13
  · exact sound deg 6 116 _ sub' cert_14
  · exact node_11 deg sub'
  · exact good_sound (a := 12677) (b := 3706) sub' (by decide)
  · exact good_sound (a := 8581) (b := 7802) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30113

theorem PEqualNP.Outside.L_lib_30113 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [5, 6], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30113.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
