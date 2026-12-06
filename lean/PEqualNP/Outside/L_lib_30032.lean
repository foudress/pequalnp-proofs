import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30032

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 12], [6, 13], [3, 9], [4, 10], [5, 11], [1, 6], [0, 14], [3, 8], [2, 3], [3, 4], [4, 5], [1, 5], [2, 7], [0, 6], [0, 15], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 12 ∧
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
  a.testBit 1 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 148, 149, 1, 150, 19, 0, 70, 151, 152, 90, 153, 116, 0, 154, 155]), (9, [156, 2, 157, 0, 0, 158, 159, 157, 157, 0, 160, 3, 157, 4, 161, 162]), (11, [163, 0, 164, 165, 165, 0, 166, 165, 165, 164, 165, 0, 165, 167, 168, 169]), (4, [170, 171, 172, 173, 0, 0, 174, 173, 173, 172, 173, 0, 173, 175, 176, 177]), (11, [178, 0, 164, 179, 179, 0, 166, 179, 179, 164, 179, 0, 179, 5, 168, 169]), (8, [180, 6, 0, 0, 181, 182, 183, 184, 0, 185, 186, 187, 184, 188, 189, 190]), (0, [0, 191, 0, 7, 192, 193, 191, 194, 195, 196, 197, 198, 0, 199, 200, 201]), (1, [202, 0, 203, 204, 205, 206, 0, 207, 208, 209, 210, 211, 8, 0, 212, 213]), (4, [214, 9, 215, 216, 0, 0, 217, 216, 216, 215, 216, 0, 216, 14, 218, 219]), (2, [220, 220, 0, 0, 10, 221, 220, 222, 223, 0, 224, 225, 222, 12, 226, 227]), (15, [0, 228, 0, 229, 230, 231, 228, 232, 233, 234, 235, 236, 237, 11, 228, 0]), (5, [238, 0, 239, 240, 241, 0, 0, 240, 240, 242, 240, 243, 240, 244, 245, 246]), (15, [0, 228, 0, 229, 230, 231, 228, 232, 233, 247, 235, 236, 248, 13, 228, 0]), (5, [238, 0, 239, 249, 249, 0, 0, 249, 249, 250, 249, 249, 249, 251, 252, 253]), (2, [220, 220, 0, 0, 15, 221, 220, 254, 223, 0, 224, 255, 254, 17, 226, 227]), (15, [0, 228, 0, 256, 257, 231, 228, 232, 233, 234, 258, 259, 237, 16, 228, 0]), (5, [238, 0, 239, 260, 241, 0, 0, 260, 260, 261, 260, 262, 260, 263, 264, 265]), (15, [0, 228, 0, 256, 257, 231, 228, 232, 233, 266, 258, 259, 248, 18, 228, 0]), (5, [238, 0, 239, 249, 249, 0, 0, 249, 249, 250, 249, 249, 249, 267, 268, 269]), (11, [270, 0, 271, 271, 271, 0, 272, 271, 271, 271, 271, 0, 271, 20, 273, 274]), (1, [21, 0, 203, 275, 276, 206, 0, 277, 278, 209, 210, 279, 41, 0, 212, 213]), (10, [280, 22, 281, 282, 0, 0, 283, 282, 282, 281, 0, 284, 282, 285, 286, 287]), (4, [288, 23, 289, 289, 0, 0, 290, 289, 289, 289, 289, 0, 289, 38, 291, 292]), (3, [293, 24, 294, 0, 0, 31, 295, 296, 296, 294, 0, 297, 296, 298, 299, 300]), (8, [301, 25, 0, 0, 302, 30, 303, 304, 0, 305, 306, 307, 304, 308, 309, 310]), (9, [311, 312, 312, 0, 0, 313, 312, 314, 315, 0, 316, 26, 314, 28, 312, 312]), (15, [0, 228, 0, 317, 318, 317, 317, 317, 317, 27, 317, 319, 317, 320, 317, 0]), (2, [321, 321, 0, 0, 322, 323, 324, 325, 326, 0, 327, 328, 325, 329, 324, 324]), (15, [0, 228, 0, 317, 330, 317, 317, 317, 317, 29, 317, 319, 317, 320, 317, 0]), (2, [321, 321, 0, 0, 331, 323, 324, 325, 326, 0, 327, 332, 325, 329, 324, 324]), (15, [0, 228, 0, 317, 333, 334, 334, 334, 334, 335, 336, 337, 334, 338, 334, 0]), (8, [339, 32, 0, 0, 340, 37, 303, 341, 0, 342, 343, 344, 341, 345, 309, 310])]
private def br_1 : List (Nat × List Nat) := [(9, [311, 312, 312, 0, 0, 313, 312, 314, 315, 0, 316, 33, 314, 35, 312, 312]), (15, [0, 228, 0, 317, 318, 317, 317, 317, 317, 34, 317, 319, 317, 320, 317, 0]), (2, [321, 321, 0, 0, 322, 323, 324, 346, 326, 0, 327, 328, 346, 329, 324, 324]), (15, [0, 228, 0, 317, 330, 317, 317, 317, 317, 36, 317, 319, 317, 320, 317, 0]), (2, [321, 321, 0, 0, 331, 323, 324, 346, 326, 0, 327, 332, 346, 329, 324, 324]), (15, [0, 228, 0, 317, 347, 348, 348, 348, 348, 349, 350, 351, 348, 352, 348, 0]), (9, [311, 312, 312, 0, 0, 313, 312, 314, 315, 0, 316, 353, 314, 39, 312, 312]), (15, [0, 228, 0, 330, 330, 330, 330, 330, 330, 40, 330, 330, 330, 354, 330, 0]), (2, [321, 321, 0, 0, 355, 323, 324, 356, 326, 0, 327, 332, 356, 329, 324, 324]), (10, [280, 42, 281, 357, 0, 0, 283, 357, 357, 281, 0, 284, 357, 285, 286, 287]), (4, [288, 43, 289, 289, 0, 0, 290, 289, 289, 289, 289, 0, 289, 64, 291, 292]), (3, [293, 44, 294, 0, 0, 54, 295, 358, 358, 294, 0, 297, 358, 298, 299, 300]), (8, [301, 45, 0, 0, 302, 52, 303, 359, 0, 305, 306, 307, 359, 308, 309, 310]), (9, [311, 312, 312, 0, 0, 313, 312, 314, 315, 0, 316, 46, 314, 49, 312, 312]), (15, [0, 228, 0, 360, 361, 231, 228, 362, 233, 47, 363, 364, 365, 48, 228, 0]), (2, [366, 324, 0, 0, 367, 368, 324, 325, 369, 0, 370, 371, 325, 372, 324, 324]), (5, [238, 0, 239, 373, 374, 0, 0, 373, 373, 239, 373, 375, 373, 251, 252, 253]), (15, [0, 228, 0, 360, 230, 231, 228, 362, 233, 50, 363, 236, 330, 51, 228, 0]), (2, [366, 324, 0, 0, 367, 368, 324, 325, 369, 0, 370, 371, 325, 372, 324, 324]), (5, [238, 0, 239, 373, 241, 0, 0, 373, 373, 239, 373, 375, 373, 251, 252, 253]), (15, [0, 228, 0, 360, 376, 231, 228, 362, 377, 378, 363, 379, 380, 53, 228, 0]), (5, [238, 0, 239, 373, 381, 0, 0, 382, 382, 383, 384, 385, 382, 386, 387, 388]), (8, [339, 55, 0, 0, 340, 62, 303, 389, 0, 342, 343, 344, 389, 345, 309, 310]), (9, [311, 312, 312, 0, 0, 313, 312, 314, 315, 0, 316, 56, 314, 59, 312, 312]), (15, [0, 228, 0, 390, 361, 231, 228, 232, 233, 57, 363, 364, 365, 58, 228, 0]), (2, [391, 324, 0, 0, 392, 368, 324, 346, 369, 0, 370, 393, 346, 247, 324, 324]), (5, [238, 0, 239, 373, 374, 0, 0, 373, 373, 239, 373, 375, 373, 251, 252, 253]), (15, [0, 228, 0, 229, 230, 231, 228, 232, 233, 60, 363, 236, 330, 61, 228, 0]), (2, [391, 324, 0, 0, 392, 368, 324, 346, 369, 0, 370, 393, 346, 247, 324, 324]), (5, [238, 0, 239, 373, 241, 0, 0, 373, 373, 239, 373, 375, 373, 251, 252, 253]), (15, [0, 228, 0, 394, 395, 231, 228, 396, 397, 398, 363, 399, 400, 63, 228, 0]), (5, [238, 0, 239, 373, 401, 0, 0, 402, 402, 403, 404, 405, 402, 406, 407, 408])]
private def br_2 : List (Nat × List Nat) := [(9, [311, 312, 312, 0, 0, 313, 312, 314, 315, 0, 316, 353, 314, 65, 312, 312]), (2, [409, 324, 0, 0, 66, 368, 324, 410, 369, 0, 370, 411, 410, 68, 324, 324]), (15, [0, 228, 0, 412, 257, 231, 228, 413, 414, 415, 363, 259, 237, 67, 228, 0]), (5, [238, 0, 239, 260, 241, 0, 0, 260, 260, 261, 260, 262, 260, 263, 264, 265]), (15, [0, 228, 0, 412, 257, 231, 228, 413, 414, 416, 363, 259, 248, 69, 228, 0]), (5, [238, 0, 239, 249, 249, 0, 0, 249, 249, 250, 249, 249, 249, 267, 268, 269]), (9, [417, 71, 418, 0, 0, 419, 420, 72, 421, 0, 422, 74, 418, 75, 423, 424]), (11, [163, 0, 425, 165, 165, 0, 426, 165, 165, 425, 165, 0, 165, 167, 427, 428]), (15, [0, 429, 0, 430, 431, 432, 429, 433, 433, 73, 434, 435, 433, 436, 429, 0]), (2, [437, 329, 0, 0, 438, 439, 440, 441, 441, 0, 442, 443, 441, 266, 444, 445]), (4, [170, 446, 447, 173, 0, 0, 448, 173, 173, 447, 173, 0, 173, 175, 449, 450]), (11, [178, 0, 425, 179, 179, 0, 426, 179, 179, 425, 179, 0, 179, 76, 427, 428]), (0, [0, 191, 0, 451, 452, 193, 191, 77, 89, 196, 197, 453, 0, 199, 200, 201]), (1, [454, 0, 203, 204, 205, 206, 0, 455, 278, 209, 210, 211, 78, 0, 212, 213]), (4, [214, 79, 456, 216, 0, 0, 457, 216, 216, 456, 216, 0, 216, 84, 458, 459]), (12, [460, 80, 0, 461, 462, 463, 464, 0, 83, 465, 466, 467, 0, 468, 469, 470]), (15, [0, 228, 0, 229, 230, 231, 228, 471, 472, 81, 235, 236, 330, 82, 228, 0]), (2, [220, 220, 0, 0, 234, 221, 220, 346, 223, 0, 224, 393, 473, 247, 226, 227]), (5, [238, 0, 239, 373, 241, 0, 0, 373, 373, 239, 373, 375, 373, 251, 252, 253]), (8, [339, 474, 0, 0, 475, 476, 477, 389, 0, 478, 479, 480, 389, 481, 482, 483]), (12, [484, 85, 0, 461, 462, 463, 464, 0, 88, 485, 466, 486, 0, 487, 469, 470]), (15, [0, 228, 0, 256, 257, 231, 228, 488, 489, 86, 258, 259, 330, 87, 228, 0]), (2, [220, 220, 0, 0, 234, 221, 220, 356, 223, 0, 224, 255, 490, 266, 226, 227]), (5, [238, 0, 239, 241, 241, 0, 0, 241, 241, 239, 241, 241, 241, 267, 268, 269]), (8, [180, 474, 0, 0, 475, 476, 477, 184, 0, 491, 479, 492, 184, 493, 482, 483]), (8, [195, 195, 0, 0, 475, 494, 195, 184, 0, 491, 495, 492, 184, 493, 496, 497]), (3, [498, 91, 499, 0, 0, 500, 501, 502, 502, 499, 0, 115, 502, 503, 504, 505]), (11, [506, 0, 507, 507, 507, 0, 508, 507, 507, 507, 92, 0, 507, 103, 509, 510]), (0, [0, 511, 0, 512, 192, 513, 511, 514, 515, 516, 93, 198, 0, 517, 518, 519]), (8, [520, 94, 0, 0, 521, 522, 523, 359, 0, 524, 521, 521, 359, 525, 526, 527]), (7, [528, 95, 99, 0, 529, 530, 531, 0, 0, 532, 529, 529, 533, 534, 535, 536]), (9, [165, 165, 165, 0, 0, 537, 165, 538, 539, 0, 96, 98, 538, 179, 540, 541])]
private def br_3 : List (Nat × List Nat) := [(10, [280, 542, 543, 357, 0, 0, 97, 357, 357, 544, 0, 545, 357, 546, 547, 548]), (5, [549, 0, 550, 550, 550, 0, 0, 550, 550, 550, 551, 550, 550, 267, 552, 553]), (4, [170, 554, 555, 173, 0, 0, 556, 173, 173, 555, 173, 0, 173, 175, 557, 558]), (9, [165, 165, 165, 0, 0, 537, 165, 538, 539, 0, 100, 102, 538, 179, 540, 541]), (10, [280, 542, 543, 357, 0, 0, 101, 357, 357, 544, 0, 545, 357, 546, 547, 548]), (5, [549, 0, 550, 550, 550, 0, 0, 550, 550, 550, 551, 550, 550, 267, 552, 553]), (4, [170, 554, 555, 173, 0, 0, 556, 173, 173, 555, 173, 0, 173, 175, 557, 558]), (0, [0, 191, 0, 559, 192, 193, 191, 560, 561, 516, 104, 198, 0, 199, 200, 201]), (1, [562, 0, 203, 563, 276, 206, 0, 564, 565, 209, 210, 279, 105, 0, 212, 213]), (8, [306, 106, 0, 0, 525, 522, 523, 359, 0, 566, 525, 525, 359, 525, 526, 527]), (7, [567, 107, 111, 0, 534, 530, 531, 0, 0, 568, 534, 534, 533, 534, 535, 536]), (9, [167, 167, 167, 0, 0, 569, 167, 538, 570, 0, 571, 108, 538, 109, 572, 573]), (4, [170, 554, 555, 173, 0, 0, 556, 173, 173, 555, 173, 0, 173, 175, 557, 558]), (10, [574, 542, 543, 575, 0, 0, 110, 575, 575, 544, 0, 576, 575, 546, 547, 548]), (5, [577, 0, 550, 550, 550, 0, 0, 550, 550, 550, 241, 550, 550, 267, 552, 553]), (9, [167, 167, 167, 0, 0, 569, 167, 538, 570, 0, 571, 112, 538, 113, 572, 573]), (4, [170, 554, 555, 173, 0, 0, 556, 173, 173, 555, 173, 0, 173, 175, 557, 558]), (10, [574, 542, 543, 575, 0, 0, 114, 575, 575, 544, 0, 576, 575, 546, 547, 548]), (5, [577, 0, 550, 550, 550, 0, 0, 550, 550, 550, 241, 550, 550, 267, 552, 553]), (4, [578, 579, 580, 580, 0, 0, 581, 580, 580, 580, 579, 0, 580, 579, 582, 583]), (15, [0, 117, 0, 433, 120, 433, 433, 433, 433, 130, 433, 141, 433, 147, 433, 0]), (5, [584, 0, 585, 551, 585, 0, 0, 551, 551, 585, 551, 585, 551, 267, 118, 119]), (6, [0, 586, 587, 588, 589, 588, 0, 588, 590, 591, 588, 592, 588, 593, 0, 594]), (14, [0, 595, 596, 597, 598, 597, 595, 597, 599, 600, 597, 601, 597, 602, 0, 0]), (5, [603, 0, 604, 551, 121, 0, 0, 551, 551, 604, 551, 125, 551, 267, 128, 129]), (9, [605, 605, 605, 0, 0, 122, 605, 431, 606, 0, 124, 374, 431, 241, 607, 608]), (0, [0, 609, 0, 610, 192, 123, 609, 611, 612, 516, 613, 614, 0, 615, 616, 617]), (11, [618, 0, 513, 513, 513, 0, 619, 513, 513, 513, 513, 0, 513, 193, 620, 621]), (10, [622, 622, 622, 357, 0, 0, 622, 357, 357, 622, 0, 623, 357, 546, 624, 625]), (9, [605, 605, 605, 0, 0, 126, 605, 431, 606, 0, 127, 626, 431, 241, 607, 608]), (4, [627, 627, 627, 628, 0, 0, 627, 628, 628, 627, 628, 0, 628, 629, 630, 631]), (10, [622, 622, 622, 357, 0, 0, 622, 357, 357, 622, 0, 632, 357, 546, 624, 625])]
private def br_4 : List (Nat × List Nat) := [(6, [0, 586, 587, 588, 589, 588, 0, 588, 590, 591, 588, 592, 588, 593, 0, 633]), (14, [0, 595, 596, 597, 598, 597, 595, 597, 599, 600, 597, 601, 597, 602, 0, 0]), (2, [437, 329, 0, 0, 438, 131, 133, 441, 441, 0, 134, 443, 441, 266, 137, 139]), (11, [634, 0, 132, 635, 635, 0, 636, 635, 635, 637, 635, 0, 635, 221, 638, 639]), (0, [0, 511, 0, 640, 192, 513, 511, 641, 642, 643, 644, 198, 0, 517, 518, 519]), (5, [645, 0, 646, 647, 647, 0, 0, 647, 647, 648, 647, 647, 647, 649, 650, 651]), (3, [498, 135, 652, 0, 0, 653, 654, 502, 502, 655, 0, 136, 502, 656, 657, 658]), (11, [659, 0, 660, 661, 661, 0, 662, 661, 661, 663, 660, 0, 661, 224, 664, 665]), (4, [666, 667, 668, 669, 0, 0, 670, 669, 669, 671, 668, 0, 669, 672, 673, 674]), (5, [645, 0, 646, 675, 675, 0, 0, 675, 675, 676, 675, 675, 675, 677, 138, 678]), (6, [0, 586, 587, 679, 680, 681, 0, 682, 590, 683, 684, 592, 685, 593, 0, 633]), (0, [0, 686, 0, 687, 688, 689, 686, 690, 691, 692, 693, 694, 0, 695, 696, 140]), (14, [0, 697, 698, 699, 700, 701, 697, 702, 703, 704, 705, 706, 698, 707, 0, 0]), (4, [708, 364, 709, 709, 0, 0, 142, 709, 709, 709, 709, 0, 709, 259, 143, 145]), (5, [710, 0, 711, 373, 711, 0, 0, 373, 373, 711, 373, 627, 373, 251, 712, 713]), (5, [710, 0, 711, 551, 711, 0, 0, 551, 551, 711, 551, 714, 551, 267, 144, 715]), (6, [0, 586, 587, 716, 589, 717, 0, 718, 590, 591, 719, 592, 588, 593, 0, 720]), (0, [0, 721, 0, 219, 192, 722, 721, 459, 723, 516, 558, 724, 0, 725, 726, 146]), (14, [0, 727, 698, 728, 698, 729, 727, 730, 731, 698, 732, 733, 698, 734, 0, 0]), (5, [238, 0, 239, 551, 239, 0, 0, 551, 551, 239, 551, 239, 551, 267, 268, 269])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(8194, 57341), (10774, 54761), (10258, 55277), (11030, 54505), (10770, 54765), (10242, 55293), (59926, 5609), (43542, 21993), (8250, 4997), (8250, 4996), (10266, 54245), (8250, 54213), (10266, 55269), (8250, 54149), (8250, 37765), (49734, 7577), (9258, 7060), (583, 7576), (9258, 56277), (583, 15768), (9258, 56213), (9258, 39829), (51782, 5529), (8218, 56293), (9258, 5012), (2631, 5528), (9258, 54229), (2631, 13720), (9258, 54165), (9258, 37781), (57926, 7577), (8775, 7576)]
private def lf_1 : List (Nat × Nat) := [(49278, 4481), (50286, 14737), (10266, 53729), (8250, 53697), (127, 4480), (49278, 13185), (10266, 54753), (49278, 14721), (49278, 12673), (8250, 53633), (8250, 37249), (67, 16284), (10259, 55276), (99, 16284), (451, 15900), (323, 16028), (8707, 56828), (1123, 15260), (10243, 55292), (8195, 57340), (16451, 16284), (32835, 16284), (59, 62404), (2582, 54761), (58, 62405), (50, 62405), (34, 65501), (386, 65149), (258, 65277), (2578, 54765), (1058, 64477), (2050, 63485)]
private def lf_2 : List (Nat × Nat) := [(51734, 5609), (35350, 21993), (57926, 5529), (1131, 5012), (8775, 5528), (9259, 54228), (1131, 54164), (1131, 37780), (71, 15768), (103, 15768), (91, 4484), (327, 15512), (1127, 14744), (8219, 55780), (16455, 15768), (32839, 15768), (49218, 16285), (49242, 13189), (49234, 13189), (49250, 16285), (49602, 15901), (49474, 16029), (50794, 14741), (50258, 13189), (51266, 13189), (8215, 54760), (57410, 8125), (57410, 8124), (87, 5544), (8775, 7608), (87, 14248), (87, 15784)]
private def lf_3 : List (Nat × Nat) := [(87, 13736), (87, 62888), (87, 46504), (49746, 12677), (8199, 56824), (8263, 7608), (8263, 8120), (599, 13736), (599, 62888), (599, 46504), (123, 4484), (2119, 13720), (49274, 13189), (49266, 13189), (50274, 15261), (51266, 14237), (2135, 5544), (2135, 14248), (8279, 7592), (2135, 13736), (2135, 62888), (2135, 46504), (49786, 12677), (2647, 13736), (2647, 62888), (2647, 46504), (8226, 8093), (8226, 8092), (8226, 57309), (8226, 57245), (8226, 40861), (1066, 64469)]
private def lf_4 : List (Nat × Nat) := [(2066, 55277), (1194, 64085), (2838, 54505), (2050, 55293), (49782, 5513), (8226, 6028), (567, 5512), (8226, 55245), (49782, 15753), (49782, 13705), (8226, 55181), (8226, 38797), (8226, 6045), (8226, 6044), (8226, 55261), (8226, 55197), (8226, 38813), (49750, 4489), (8226, 5004), (8226, 54221), (535, 4488), (49750, 14729), (49750, 12681), (8226, 54157), (8226, 37773), (49230, 4481), (49230, 14737), (8226, 53697), (15, 4480), (49230, 15249), (49230, 15761), (49230, 14721)]
private def lf_5 : List (Nat × Nat) := [(49230, 12673), (8226, 53633), (8226, 37249), (8226, 4997), (49734, 15769), (49766, 15769), (8226, 4996), (49990, 15513), (50758, 14745), (535, 54760), (2567, 54776), (535, 65000), (535, 62952), (7, 65528), (23, 65512), (39, 65496), (49222, 15769), (49738, 4484), (263, 65272), (1031, 64504), (2055, 55288), (8199, 57336), (8711, 56824), (23, 63464), (2055, 63480), (15, 63984), (15, 53728), (15, 64496), (15, 65008), (15, 63968), (15, 61920), (49246, 4481)]
private def lf_6 : List (Nat × Nat) := [(49262, 14737), (31, 4480), (49262, 15249), (49262, 15761), (49246, 14721), (49246, 12673), (49746, 4484), (1039, 63984), (31, 53728), (1039, 64496), (31, 54752), (31, 63968), (31, 61920), (51782, 13721), (2583, 62952), (2071, 63464), (57922, 4484), (631, 5512), (599, 4488), (79, 4480), (49226, 15253), (49234, 15237), (49354, 14869), (50242, 15261), (8727, 56808), (8727, 54760), (49738, 4485), (49738, 14741), (49254, 15769), (49478, 15513), (50246, 14745), (49738, 14725)]
private def lf_7 : List (Nat × Nat) := [(49738, 12677), (599, 5544), (2631, 5560), (599, 15784), (8207, 55792), (49482, 14869), (8207, 56304), (8207, 55776), (8207, 53728), (79, 14768), (79, 4512), (79, 15280), (79, 15792), (79, 14752), (79, 12704), (79, 61856), (79, 45472), (95, 4480), (49242, 15237), (49746, 4485), (49770, 14741), (49746, 14725), (49258, 15253), (9231, 55792), (49386, 14869), (49506, 16029), (9231, 56304), (8223, 55776), (8223, 53728), (1103, 14768), (95, 4512), (1103, 15280)]
private def lf_8 : List (Nat × Nat) := [(95, 5536), (95, 14752), (95, 12704), (95, 61856), (95, 45472), (8226, 4485), (8226, 4484), (51270, 13721), (50250, 15253), (50378, 14869), (50506, 14869), (50762, 14741), (50762, 12677), (8378, 4613), (8378, 4612), (10394, 53861), (8378, 53829), (8378, 4868), (10394, 54885), (8378, 53765), (8378, 37381), (9386, 6676), (9386, 55893), (9386, 55829), (9386, 39445), (49218, 4996), (49274, 4996), (49266, 4996), (49250, 4996), (10775, 54760), (50274, 4996), (51266, 4996)]
private def lf_9 : List (Nat × Nat) := [(57410, 4996), (49786, 4485), (10263, 55272), (10394, 53349), (8378, 53317), (49786, 4484), (10394, 54373), (10247, 55288), (8378, 53253), (8378, 36869), (8346, 55909), (9386, 4628), (9386, 53845), (9386, 53781), (9386, 37397), (123, 13188), (115, 13188), (2115, 13188), (187, 62020), (186, 62021), (1259, 4628), (9387, 53844), (1259, 53780), (1259, 37396), (49246, 4097), (9094, 56441), (50286, 14353), (8346, 53345), (8346, 53313), (49246, 12801), (8346, 54369), (49246, 14337)]
private def lf_10 : List (Nat × Nat) := [(49246, 12289), (8346, 53249), (8346, 36865), (49370, 12805), (49498, 12805), (219, 4100), (8579, 56956), (1135, 14736), (8346, 53601), (8346, 53569), (95, 13184), (8346, 54625), (95, 14720), (95, 12672), (8346, 53505), (8346, 37121), (49278, 4097), (49278, 12801), (49278, 14337), (49278, 12289), (49402, 12805), (49530, 12805), (251, 4100), (127, 13184), (127, 14720), (127, 12672), (355, 16028), (1379, 15004), (16707, 16028), (33091, 16028), (49782, 4489), (9250, 5004)]
private def lf_11 : List (Nat × Nat) := [(11282, 54253), (9250, 54221), (631, 4488), (49782, 12681), (9250, 54157), (9250, 37773), (9250, 7069), (9250, 7068), (9250, 56285), (9250, 56221), (9250, 39837), (67, 8092), (75, 8084), (99, 8092), (203, 7700), (331, 7700), (10771, 54764), (8259, 8092), (16451, 8092), (32835, 8092), (49230, 7569), (79, 7568), (11282, 53729), (9250, 53697), (79, 8080), (79, 15760), (9250, 53633), (9250, 37249), (49230, 7313), (79, 7312), (11282, 53473), (9250, 53441)]
private def lf_12 : List (Nat × Nat) := [(79, 7824), (79, 4224), (79, 15504), (9250, 53377), (9250, 36993), (615, 7576), (1123, 4996), (839, 7320), (16967, 7576), (33351, 7576), (9218, 56317), (9734, 55801), (9731, 55804), (631, 7560), (631, 13704), (58886, 6649), (42502, 23033), (50758, 6585), (1091, 7100), (2647, 5544), (1091, 56252), (1091, 39868), (9235, 56292), (1123, 5020), (9251, 54236), (1123, 54172), (1123, 37788), (75, 16276), (203, 15892), (331, 15892), (1059, 64476), (10, 65525)]
private def lf_13 : List (Nat × Nat) := [(138, 65141), (266, 65141), (79, 16272), (49230, 15505), (79, 16016), (615, 15768), (839, 15512), (50790, 14745), (16967, 15768), (33351, 15768), (57926, 5513), (8775, 5512), (631, 15752), (57926, 7609), (9250, 5021), (9234, 56301), (9250, 5020), (9250, 54237), (9250, 54173), (9250, 37789), (49218, 8125), (49218, 8124), (66, 57277), (2646, 54697), (10775, 5608), (2130, 55213), (2902, 54441), (2642, 54701), (2114, 55229), (8258, 57277), (32834, 24509), (16450, 40893)]
private def lf_14 : List (Nat × Nat) := [(19030, 38313), (10775, 21992), (18514, 38829), (19286, 38057), (19026, 38317), (18498, 38845), (24642, 40893), (51798, 5545), (51282, 6060), (583, 7608), (839, 7352), (16967, 7608), (33351, 7608), (67, 8124), (10267, 54244), (10395, 53860), (10523, 53860), (11283, 54244), (2115, 6076), (8259, 8124), (16451, 8124), (32835, 8124), (49766, 7577), (8227, 57308), (99, 57244), (99, 40860), (1607, 6584), (3655, 4536), (17991, 6584), (34375, 6584), (10759, 54776), (599, 7592)]
private def lf_15 : List (Nat × Nat) := [(615, 5528), (615, 13720), (615, 54680), (615, 38296), (11783, 53752), (35414, 21929), (49254, 7577), (103, 7576), (8231, 57304), (103, 8088), (103, 57240), (103, 40856), (1131, 7060), (1259, 6676), (1387, 6676), (10779, 53732), (1123, 7068), (49222, 7609), (51794, 5548), (71, 7608), (71, 8120), (71, 15800), (71, 57272), (71, 40888), (49778, 4492), (11287, 54248), (9255, 54216), (1127, 5000), (631, 12680), (1127, 54152), (1127, 37768), (50278, 6553)]
private def lf_16 : List (Nat × Nat) := [(49738, 7572), (1127, 6552), (9255, 56280), (1127, 7064), (1127, 56216), (1127, 39832), (50278, 4505), (9239, 56296), (51786, 5524), (1127, 4504), (9255, 54232), (1127, 5016), (1127, 12696), (1127, 54168), (1127, 37784), (16455, 7608), (16455, 8120), (16455, 15800), (16455, 40888), (122, 53637), (114, 53637), (98, 53637), (250, 53253), (634, 53637), (1122, 53637), (24583, 7672), (67, 37252), (123, 37252), (115, 37252), (99, 37252), (251, 36868), (379, 36868)]
private def lf_17 : List (Nat × Nat) := [(635, 37252), (1123, 37252), (2115, 37252), (8259, 37252), (16451, 37252), (16450, 37253), (40963, 24572), (16506, 37253), (16498, 37253), (16482, 37253), (16634, 36869), (16762, 36869), (17018, 37253), (17506, 37253), (18498, 37253), (24642, 37253), (51266, 6045), (51266, 6044), (51266, 6077), (51266, 6076), (599, 56744), (599, 40360), (16983, 7592), (16983, 40360), (1130, 54165), (98, 55197), (1258, 53781), (1122, 54173), (34882, 22461), (67, 38812), (99, 38812), (1387, 37396)]
private def lf_18 : List (Nat × Nat) := [(2115, 38812), (8259, 38812), (16451, 38812), (16450, 38813), (17514, 37781), (16482, 38813), (17642, 37397), (17770, 37397), (17506, 37789), (18498, 38813), (24642, 38813)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17, lf_18]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 148 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 148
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

private def g_s1 : Graph := extend g_0 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 9 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_s1 9 11) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 9 13

private def g_s3 : Graph := extend g_s2 11 13

private def g_s4 : Graph := extend g_s3 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s4 0 3) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 67) (b := 16284) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_2
  · exact good_sound (a := 10259) (b := 55276) sub' (by decide)
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact good_sound (a := 67) (b := 16284) sub' (by decide)
  · exact good_sound (a := 451) (b := 15900) sub' (by decide)
  · exact good_sound (a := 323) (b := 16028) sub' (by decide)
  · exact good_sound (a := 8707) (b := 56828) sub' (by decide)
  · exact good_sound (a := 1123) (b := 15260) sub' (by decide)
  · exact good_sound (a := 10243) (b := 55292) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8195) (b := 57340) sub' (by decide)
  · exact good_sound (a := 16451) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32835) (b := 16284) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49278) (b := 4481) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 50286) (b := 14737) sub' (by decide)
  · exact good_sound (a := 10266) (b := 53729) sub' (by decide)
  · exact good_sound (a := 8250) (b := 53697) sub' (by decide)
  · exact good_sound (a := 127) (b := 4480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49278) (b := 13185) sub' (by decide)
  · exact good_sound (a := 10266) (b := 54753) sub' (by decide)
  · exact good_sound (a := 49278) (b := 14721) sub' (by decide)
  · exact good_sound (a := 127) (b := 4480) sub' (by decide)
  · exact good_sound (a := 49278) (b := 12673) sub' (by decide)
  · exact good_sound (a := 8250) (b := 53633) sub' (by decide)
  · exact good_sound (a := 8250) (b := 37249) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 57926) (b := 7577) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9258) (b := 7060) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9258) (b := 56277) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact good_sound (a := 9258) (b := 7060) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 9258) (b := 56213) sub' (by decide)
  · exact good_sound (a := 9258) (b := 39829) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8250) (b := 4997) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 8250) (b := 4996) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10266) (b := 54245) sub' (by decide)
  · exact good_sound (a := 8250) (b := 54213) sub' (by decide)
  · exact good_sound (a := 8250) (b := 4996) sub' (by decide)
  · exact good_sound (a := 8250) (b := 4996) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10266) (b := 55269) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_1
  · exact good_sound (a := 8250) (b := 4996) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 8250) (b := 54149) sub' (by decide)
  · exact good_sound (a := 8250) (b := 37765) sub' (by decide)

private def g_s5 : Graph := extend g_0 13 5

private def g_s6 : Graph := extend g_s5 11 13

private def g_s7 : Graph := extend g_s6 1 0

private def g_s8 : Graph := extend g_s7 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 23 (extend g_s8 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 38 (extend g_s8 4 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8226) (b := 6045) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_3
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 55261) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact sound deg 4 38 _ sub' cert_4
  · exact good_sound (a := 8226) (b := 55197) sub' (by decide)
  · exact good_sound (a := 8226) (b := 38813) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49782) (b := 5513) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 8226) (b := 6028) sub' (by decide)
  · exact good_sound (a := 567) (b := 5512) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 55245) sub' (by decide)
  · exact good_sound (a := 567) (b := 5512) sub' (by decide)
  · exact good_sound (a := 567) (b := 5512) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6028) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49782) (b := 15753) sub' (by decide)
  · exact good_sound (a := 567) (b := 5512) sub' (by decide)
  · exact good_sound (a := 49782) (b := 13705) sub' (by decide)
  · exact good_sound (a := 8226) (b := 55181) sub' (by decide)
  · exact good_sound (a := 8226) (b := 38797) sub' (by decide)

private def g_s9 : Graph := extend g_s6 1 12

private def g_s10 : Graph := extend g_s9 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 43 (extend g_s10 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 64 (extend g_s10 4 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8226) (b := 6045) sub' (by decide)
  · exact sound deg 6 43 _ sub' cert_5
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 55261) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 6044) sub' (by decide)
  · exact sound deg 5 64 _ sub' cert_6
  · exact good_sound (a := 8226) (b := 55197) sub' (by decide)
  · exact good_sound (a := 8226) (b := 38813) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49782) (b := 5513) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 8226) (b := 6028) sub' (by decide)
  · exact good_sound (a := 631) (b := 5512) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 55245) sub' (by decide)
  · exact good_sound (a := 631) (b := 5512) sub' (by decide)
  · exact good_sound (a := 631) (b := 5512) sub' (by decide)
  · exact good_sound (a := 8226) (b := 6028) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49782) (b := 15753) sub' (by decide)
  · exact good_sound (a := 631) (b := 5512) sub' (by decide)
  · exact good_sound (a := 49782) (b := 13705) sub' (by decide)
  · exact good_sound (a := 8226) (b := 55181) sub' (by decide)
  · exact good_sound (a := 8226) (b := 38797) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 2582) (b := 54761) sub' (by decide)
  · exact good_sound (a := 1066) (b := 64469) sub' (by decide)
  · exact good_sound (a := 2066) (b := 55277) sub' (by decide)
  · exact good_sound (a := 34) (b := 65501) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1194) (b := 64085) sub' (by decide)
  · exact good_sound (a := 2838) (b := 54505) sub' (by decide)
  · exact good_sound (a := 2578) (b := 54765) sub' (by decide)
  · exact good_sound (a := 1058) (b := 64477) sub' (by decide)
  · exact good_sound (a := 2050) (b := 55293) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 51734) (b := 5609) sub' (by decide)
  · exact good_sound (a := 35350) (b := 21993) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8226) (b := 8093) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8226) (b := 57309) sub' (by decide)
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8226) (b := 8092) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 8226) (b := 57245) sub' (by decide)
  · exact good_sound (a := 8226) (b := 40861) sub' (by decide)

private def g_s11 : Graph := extend g_0 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 71 (extend g_s11 9 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 72 (extend g_s11 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 74 (extend g_s11 9 11) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 9 13

private def g_s13 : Graph := extend g_s12 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 77 (extend g_s13 0 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 89 (extend g_s13 0 8) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 67) (b := 16284) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 123) (b := 13188) sub' (by decide)
  · exact good_sound (a := 115) (b := 13188) sub' (by decide)
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact good_sound (a := 67) (b := 16284) sub' (by decide)
  · exact sound deg 6 77 _ sub' cert_10
  · exact sound deg 2 89 _ sub' cert_11
  · exact good_sound (a := 8707) (b := 56828) sub' (by decide)
  · exact good_sound (a := 1123) (b := 15260) sub' (by decide)
  · exact good_sound (a := 2115) (b := 13188) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8195) (b := 57340) sub' (by decide)
  · exact good_sound (a := 16451) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32835) (b := 16284) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 57926) (b := 7577) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9386) (b := 6676) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9386) (b := 55893) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact good_sound (a := 9386) (b := 6676) sub' (by decide)
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8775) (b := 7576) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 9386) (b := 55829) sub' (by decide)
  · exact good_sound (a := 9386) (b := 39445) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8378) (b := 4613) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_7
  · exact good_sound (a := 8378) (b := 4612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10394) (b := 53861) sub' (by decide)
  · exact good_sound (a := 8378) (b := 53829) sub' (by decide)
  · exact sound deg 3 72 _ sub' cert_8
  · exact good_sound (a := 8378) (b := 4868) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10394) (b := 54885) sub' (by decide)
  · exact sound deg 2 74 _ sub' cert_9
  · exact good_sound (a := 8378) (b := 4612) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 8378) (b := 53765) sub' (by decide)
  · exact good_sound (a := 8378) (b := 37381) sub' (by decide)

private def g_s14 : Graph := extend g_0 13 10

private def g_s15 : Graph := extend g_s14 3 1

private def g_s16 : Graph := extend g_s15 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 93 (extend g_s16 0 10) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 67) (b := 8092) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 75) (b := 8084) sub' (by decide)
  · exact good_sound (a := 10259) (b := 55276) sub' (by decide)
  · exact good_sound (a := 99) (b := 8092) sub' (by decide)
  · exact good_sound (a := 67) (b := 8092) sub' (by decide)
  · exact good_sound (a := 203) (b := 7700) sub' (by decide)
  · exact good_sound (a := 331) (b := 7700) sub' (by decide)
  · exact good_sound (a := 10771) (b := 54764) sub' (by decide)
  · exact sound deg 6 93 _ sub' cert_12
  · exact good_sound (a := 10243) (b := 55292) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8259) (b := 8092) sub' (by decide)
  · exact good_sound (a := 16451) (b := 8092) sub' (by decide)
  · exact good_sound (a := 32835) (b := 8092) sub' (by decide)

private def g_s17 : Graph := extend g_s15 11 13

private def g_s18 : Graph := extend g_s17 0 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 105 (extend g_s18 1 12) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1059) (b := 64476) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2582) (b := 54761) sub' (by decide)
  · exact good_sound (a := 10) (b := 65525) sub' (by decide)
  · exact good_sound (a := 2066) (b := 55277) sub' (by decide)
  · exact good_sound (a := 34) (b := 65501) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 138) (b := 65141) sub' (by decide)
  · exact good_sound (a := 266) (b := 65141) sub' (by decide)
  · exact good_sound (a := 2578) (b := 54765) sub' (by decide)
  · exact good_sound (a := 1058) (b := 64477) sub' (by decide)
  · exact good_sound (a := 2050) (b := 55293) sub' (by decide)
  · exact sound deg 6 105 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact good_sound (a := 51734) (b := 5609) sub' (by decide)
  · exact good_sound (a := 35350) (b := 21993) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 67) (b := 16284) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 75) (b := 16276) sub' (by decide)
  · exact good_sound (a := 10259) (b := 55276) sub' (by decide)
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact good_sound (a := 67) (b := 16284) sub' (by decide)
  · exact good_sound (a := 203) (b := 15892) sub' (by decide)
  · exact good_sound (a := 331) (b := 15892) sub' (by decide)
  · exact good_sound (a := 10771) (b := 54764) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 10243) (b := 55292) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8195) (b := 57340) sub' (by decide)
  · exact good_sound (a := 16451) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32835) (b := 16284) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9250) (b := 7069) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9250) (b := 7068) sub' (by decide)
  · exact good_sound (a := 9250) (b := 7068) sub' (by decide)
  · exact good_sound (a := 9250) (b := 7068) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9250) (b := 56285) sub' (by decide)
  · exact good_sound (a := 9250) (b := 7068) sub' (by decide)
  · exact good_sound (a := 9250) (b := 7068) sub' (by decide)
  · exact good_sound (a := 9250) (b := 7068) sub' (by decide)
  · exact node_16 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 9250) (b := 7068) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 9250) (b := 56221) sub' (by decide)
  · exact good_sound (a := 9250) (b := 39837) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 115 (extend g_s14 3 11) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49782) (b := 4489) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 9250) (b := 5004) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 11282) (b := 54253) sub' (by decide)
  · exact good_sound (a := 9250) (b := 54221) sub' (by decide)
  · exact good_sound (a := 631) (b := 4488) sub' (by decide)
  · exact good_sound (a := 631) (b := 4488) sub' (by decide)
  · exact good_sound (a := 9250) (b := 5004) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 115 _ sub' cert_14
  · exact good_sound (a := 631) (b := 4488) sub' (by decide)
  · exact good_sound (a := 49782) (b := 12681) sub' (by decide)
  · exact good_sound (a := 9250) (b := 54157) sub' (by decide)
  · exact good_sound (a := 9250) (b := 37773) sub' (by decide)

private def g_s19 : Graph := extend g_0 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 117 (extend g_s19 15 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 120 (extend g_s19 15 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 130 (extend g_s19 15 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 141 (extend g_s19 15 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 147 (extend g_s19 15 13) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 117 _ sub' cert_15
  · exact absurd (by decide) hn
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact sound deg 5 120 _ sub' cert_16
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact sound deg 4 130 _ sub' cert_17
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact sound deg 4 141 _ sub' cert_18
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact sound deg 2 147 _ sub' cert_19
  · exact good_sound (a := 10775) (b := 54760) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8194) (b := 57341) sub' (by decide)
  · exact good_sound (a := 10774) (b := 54761) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 10258) (b := 55277) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 11030) (b := 54505) sub' (by decide)
  · exact good_sound (a := 10770) (b := 54765) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 10242) (b := 55293) sub' (by decide)
  · exact node_19 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 59926) (b := 5609) sub' (by decide)
  · exact good_sound (a := 43542) (b := 21993) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30032

theorem PEqualNP.Outside.L_lib_30032 : let N : List (List ℕ) := [[2, 12], [6, 13], [3, 9], [4, 10], [5, 11], [1, 6], [0, 14], [3, 8], [2, 3], [3, 4], [4, 5], [1, 5], [2, 7], [0, 6], [0, 15], [0, 2]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30032.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
