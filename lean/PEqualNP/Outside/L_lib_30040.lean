import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30040

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 11 ∧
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
  a.testBit 4 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 113, 0, 0, 113, 15, 113, 62, 75, 114, 0, 97, 115, 116, 98, 113]), (13, [117, 2, 118, 0, 0, 119, 8, 120, 121, 122, 9, 123, 123, 0, 124, 10]), (15, [0, 0, 125, 126, 127, 127, 127, 128, 129, 130, 131, 3, 132, 133, 134, 0]), (14, [0, 4, 135, 136, 137, 137, 0, 138, 139, 140, 141, 142, 142, 142, 0, 143]), (9, [144, 0, 0, 145, 144, 144, 144, 144, 144, 0, 146, 5, 147, 148, 149, 150]), (2, [151, 152, 0, 0, 151, 6, 151, 151, 151, 153, 154, 0, 155, 156, 7, 157]), (3, [158, 159, 160, 0, 0, 0, 161, 162, 163, 164, 165, 166, 166, 166, 167, 168]), (5, [169, 170, 171, 172, 173, 0, 0, 174, 175, 176, 177, 178, 178, 178, 0, 179]), (14, [0, 180, 181, 182, 183, 183, 0, 184, 185, 186, 187, 142, 142, 142, 0, 188]), (9, [189, 0, 0, 190, 189, 189, 189, 189, 189, 0, 191, 191, 191, 191, 192, 193]), (6, [0, 194, 195, 196, 197, 198, 0, 199, 200, 201, 202, 11, 203, 204, 205, 0]), (4, [206, 206, 207, 208, 0, 0, 0, 209, 210, 211, 212, 12, 213, 214, 215, 216]), (14, [0, 217, 218, 219, 220, 220, 0, 221, 222, 223, 224, 142, 142, 142, 0, 13]), (15, [0, 0, 225, 143, 226, 143, 227, 228, 229, 230, 14, 231, 231, 231, 232, 0]), (1, [233, 0, 0, 234, 233, 233, 233, 235, 236, 237, 0, 238, 238, 238, 239, 238]), (3, [240, 16, 160, 0, 0, 0, 19, 241, 242, 243, 37, 244, 244, 244, 245, 40]), (2, [159, 17, 0, 0, 159, 159, 159, 159, 159, 246, 18, 0, 247, 248, 249, 250]), (9, [251, 0, 0, 152, 251, 251, 251, 251, 251, 0, 252, 152, 253, 254, 255, 256]), (9, [251, 0, 0, 154, 251, 251, 251, 251, 251, 0, 252, 154, 253, 254, 255, 256]), (15, [0, 0, 257, 258, 226, 20, 258, 259, 260, 261, 33, 258, 258, 258, 36, 0]), (13, [127, 262, 263, 0, 0, 119, 21, 264, 265, 266, 267, 268, 268, 0, 269, 32]), (4, [270, 271, 272, 273, 0, 0, 0, 274, 275, 276, 277, 22, 213, 214, 278, 279]), (9, [280, 0, 0, 281, 280, 280, 23, 280, 280, 0, 282, 30, 283, 284, 280, 31]), (12, [285, 286, 287, 24, 0, 288, 27, 289, 290, 291, 292, 293, 0, 0, 294, 295]), (14, [0, 296, 297, 182, 298, 298, 0, 25, 26, 299, 300, 301, 302, 303, 0, 304]), (0, [0, 0, 305, 306, 307, 307, 308, 0, 309, 310, 311, 308, 312, 313, 307, 308]), (7, [314, 0, 315, 316, 314, 314, 317, 0, 0, 318, 319, 317, 320, 321, 314, 317]), (14, [0, 296, 297, 182, 298, 298, 0, 28, 29, 299, 300, 301, 302, 303, 0, 304]), (0, [0, 0, 305, 306, 307, 307, 308, 0, 309, 310, 311, 308, 312, 313, 307, 308]), (7, [314, 0, 315, 316, 314, 314, 317, 0, 0, 318, 319, 317, 320, 321, 314, 317]), (2, [322, 152, 0, 0, 322, 322, 152, 322, 322, 323, 154, 0, 324, 325, 322, 152]), (14, [0, 296, 297, 182, 298, 298, 0, 326, 327, 328, 300, 329, 302, 330, 0, 304])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 331, 332, 196, 197, 198, 0, 333, 334, 335, 336, 337, 337, 337, 205, 0]), (1, [338, 0, 0, 34, 338, 338, 339, 340, 341, 342, 0, 35, 343, 344, 338, 339]), (2, [345, 345, 0, 0, 345, 345, 346, 347, 348, 349, 350, 0, 351, 352, 345, 346]), (2, [345, 345, 0, 0, 345, 345, 346, 347, 348, 349, 350, 0, 351, 352, 345, 346]), (5, [353, 354, 355, 356, 357, 0, 0, 358, 359, 360, 361, 356, 362, 363, 0, 364]), (2, [165, 165, 0, 0, 165, 165, 165, 365, 366, 367, 38, 0, 368, 369, 370, 371]), (9, [372, 0, 0, 154, 372, 372, 372, 372, 372, 0, 39, 154, 373, 374, 375, 376]), (13, [377, 146, 118, 0, 0, 378, 379, 120, 121, 122, 378, 123, 123, 0, 380, 381]), (9, [382, 0, 0, 41, 382, 382, 382, 382, 382, 0, 383, 42, 384, 385, 386, 43]), (2, [387, 152, 0, 0, 387, 387, 387, 387, 387, 388, 154, 0, 389, 390, 391, 152]), (2, [387, 152, 0, 0, 387, 387, 387, 387, 387, 388, 154, 0, 389, 390, 391, 152]), (13, [377, 150, 118, 0, 0, 119, 44, 120, 121, 122, 193, 123, 123, 0, 380, 53]), (4, [392, 393, 272, 273, 0, 0, 0, 394, 275, 395, 396, 45, 213, 214, 397, 279]), (6, [0, 398, 399, 46, 197, 400, 0, 401, 402, 403, 404, 405, 406, 407, 408, 0]), (12, [409, 410, 411, 47, 0, 412, 50, 409, 409, 409, 413, 414, 0, 0, 415, 409]), (14, [0, 296, 297, 182, 298, 298, 0, 48, 49, 299, 300, 329, 416, 417, 0, 418]), (0, [0, 0, 305, 306, 419, 419, 419, 0, 309, 310, 420, 308, 421, 422, 423, 308]), (7, [424, 0, 315, 316, 424, 424, 424, 0, 0, 318, 425, 317, 426, 427, 428, 317]), (14, [0, 296, 297, 182, 298, 298, 0, 51, 52, 299, 300, 329, 416, 303, 0, 418]), (0, [0, 0, 305, 306, 419, 419, 419, 0, 309, 310, 420, 308, 421, 429, 423, 308]), (7, [424, 0, 315, 316, 424, 424, 424, 0, 0, 318, 425, 317, 426, 430, 428, 317]), (6, [0, 398, 431, 196, 197, 400, 0, 432, 433, 403, 404, 54, 406, 407, 408, 0]), (4, [392, 434, 272, 273, 0, 0, 0, 394, 275, 435, 212, 55, 213, 214, 397, 436]), (12, [437, 438, 439, 56, 0, 288, 440, 441, 442, 443, 444, 445, 0, 0, 446, 59]), (14, [0, 447, 448, 219, 449, 449, 0, 57, 58, 450, 451, 452, 416, 417, 0, 452]), (0, [0, 0, 453, 454, 419, 419, 419, 0, 455, 456, 420, 457, 421, 422, 423, 457]), (7, [424, 0, 458, 459, 424, 424, 424, 0, 0, 460, 425, 461, 426, 427, 428, 461]), (14, [0, 447, 448, 219, 449, 449, 0, 60, 61, 450, 451, 452, 416, 417, 0, 452]), (0, [0, 0, 453, 454, 419, 419, 419, 0, 455, 456, 420, 457, 421, 422, 423, 457]), (7, [424, 0, 458, 459, 424, 424, 424, 0, 0, 460, 425, 461, 426, 427, 428, 461]), (0, [0, 0, 462, 463, 63, 463, 64, 0, 464, 465, 66, 463, 463, 463, 463, 68]), (13, [117, 466, 467, 0, 0, 119, 468, 466, 466, 466, 466, 469, 469, 0, 124, 470])]
private def br_2 : List (Nat × List Nat) := [(13, [117, 466, 467, 0, 0, 119, 65, 466, 466, 466, 466, 469, 469, 0, 124, 470]), (14, [0, 471, 181, 182, 183, 183, 0, 472, 185, 473, 187, 474, 474, 474, 0, 475]), (13, [117, 476, 477, 0, 0, 119, 478, 479, 480, 481, 67, 482, 482, 0, 124, 483]), (9, [189, 0, 0, 190, 189, 189, 189, 484, 484, 0, 484, 484, 484, 484, 192, 193]), (13, [117, 485, 486, 0, 0, 119, 69, 485, 485, 485, 485, 487, 487, 0, 124, 70]), (14, [0, 471, 181, 182, 183, 183, 0, 472, 185, 473, 187, 488, 488, 488, 0, 188]), (6, [0, 489, 195, 196, 197, 198, 0, 490, 200, 491, 202, 71, 492, 493, 205, 0]), (4, [494, 495, 207, 208, 0, 0, 0, 496, 210, 497, 212, 72, 213, 214, 498, 494]), (14, [0, 499, 218, 219, 220, 220, 0, 500, 222, 501, 224, 488, 488, 488, 0, 73]), (15, [0, 0, 502, 503, 226, 504, 505, 506, 507, 508, 74, 509, 509, 509, 510, 0]), (1, [511, 0, 0, 512, 511, 511, 511, 235, 236, 513, 0, 238, 238, 238, 514, 238]), (13, [117, 76, 477, 0, 0, 119, 78, 479, 480, 481, 82, 482, 482, 0, 124, 83]), (7, [515, 0, 516, 517, 515, 515, 515, 0, 0, 77, 518, 519, 519, 519, 520, 521]), (8, [522, 523, 0, 524, 522, 522, 522, 522, 0, 0, 525, 523, 523, 523, 526, 527]), (14, [0, 180, 181, 182, 183, 183, 0, 79, 80, 186, 187, 528, 528, 528, 0, 188]), (0, [0, 0, 529, 530, 531, 531, 532, 0, 533, 534, 478, 532, 532, 532, 531, 532]), (7, [535, 0, 536, 537, 535, 535, 317, 0, 0, 81, 538, 317, 317, 317, 535, 317]), (8, [539, 540, 0, 541, 542, 542, 540, 539, 0, 0, 543, 540, 540, 540, 542, 540]), (9, [189, 0, 0, 190, 189, 189, 189, 484, 544, 0, 544, 544, 544, 544, 192, 193]), (7, [545, 0, 546, 547, 545, 545, 545, 0, 0, 84, 548, 519, 519, 519, 549, 85]), (8, [550, 551, 0, 552, 550, 550, 550, 550, 0, 0, 553, 551, 551, 551, 554, 551]), (6, [0, 555, 195, 196, 197, 198, 0, 86, 556, 557, 202, 87, 492, 493, 205, 0]), (0, [0, 0, 558, 559, 560, 560, 560, 0, 561, 562, 483, 563, 563, 563, 564, 563]), (4, [565, 566, 207, 208, 0, 0, 0, 567, 568, 569, 212, 88, 213, 214, 570, 571]), (12, [572, 573, 574, 89, 0, 288, 575, 576, 577, 578, 573, 579, 0, 0, 580, 93]), (14, [0, 581, 218, 219, 220, 220, 0, 90, 461, 582, 224, 528, 528, 528, 0, 91]), (0, [0, 0, 558, 559, 560, 560, 560, 0, 583, 584, 483, 585, 585, 585, 564, 585]), (15, [0, 0, 502, 586, 226, 504, 505, 587, 507, 508, 92, 509, 509, 509, 510, 0]), (1, [588, 0, 0, 589, 588, 588, 588, 590, 236, 591, 0, 238, 238, 238, 592, 238]), (14, [0, 581, 218, 219, 220, 220, 0, 94, 461, 582, 224, 528, 528, 593, 0, 95]), (0, [0, 0, 558, 559, 560, 560, 560, 0, 583, 584, 483, 585, 585, 594, 564, 585]), (15, [0, 0, 502, 586, 226, 504, 505, 587, 507, 508, 96, 509, 509, 509, 510, 0])]
private def br_3 : List (Nat × List Nat) := [(1, [588, 0, 0, 589, 588, 588, 588, 590, 236, 591, 0, 238, 238, 595, 592, 238]), (13, [117, 596, 477, 0, 0, 119, 597, 479, 480, 481, 598, 482, 482, 0, 124, 599]), (5, [600, 99, 601, 602, 104, 0, 0, 603, 604, 605, 105, 602, 602, 602, 0, 107]), (13, [606, 100, 607, 0, 0, 119, 608, 609, 610, 611, 103, 612, 612, 0, 613, 614]), (9, [144, 0, 0, 145, 144, 144, 144, 144, 144, 0, 615, 101, 616, 617, 149, 150]), (2, [618, 152, 0, 0, 618, 102, 618, 618, 618, 619, 154, 0, 620, 621, 170, 622]), (3, [623, 159, 624, 0, 0, 0, 625, 626, 627, 628, 629, 630, 630, 630, 631, 632]), (9, [633, 0, 0, 190, 189, 189, 633, 633, 633, 0, 633, 633, 633, 633, 633, 633]), (3, [357, 357, 634, 0, 0, 0, 357, 357, 357, 357, 357, 635, 635, 635, 357, 357]), (13, [117, 636, 477, 0, 0, 119, 637, 479, 480, 481, 106, 482, 482, 0, 124, 638]), (9, [189, 0, 0, 190, 189, 189, 189, 189, 189, 0, 639, 639, 639, 639, 192, 193]), (15, [0, 0, 640, 641, 226, 641, 226, 642, 643, 644, 108, 641, 641, 641, 111, 0]), (13, [117, 131, 477, 0, 0, 119, 645, 479, 480, 481, 109, 482, 482, 0, 124, 110]), (6, [0, 646, 647, 648, 197, 649, 0, 650, 651, 652, 653, 653, 653, 653, 654, 0]), (1, [233, 0, 0, 234, 233, 233, 233, 235, 236, 237, 0, 238, 238, 238, 239, 238]), (13, [134, 655, 477, 0, 0, 119, 645, 479, 480, 481, 656, 482, 482, 0, 124, 112]), (14, [0, 657, 658, 219, 220, 220, 0, 659, 660, 661, 662, 510, 510, 510, 0, 510])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(33874, 31661), (34386, 31149), (37970, 19373), (42066, 19373), (33914, 15237), (1139, 14340), (33882, 31653), (1139, 15236), (1139, 15108), (1139, 14852), (1139, 14336), (33914, 31621), (32892, 16259), (32888, 16263), (32880, 16263), (33276, 15363), (33148, 15491), (33404, 15491), (33912, 14342), (36944, 20399), (41040, 20399), (49264, 16263), (16444, 16259), (16440, 16263), (16432, 16263), (16828, 15363), (16700, 15491), (16956, 15491), (17464, 14342), (1107, 30760), (1107, 63528), (1009, 15366)]
private def lf_1 : List (Nat × Nat) := [(1017, 15366), (2033, 14342), (5073, 19502), (9169, 19502), (17393, 15366), (33777, 15366), (469, 31786), (32854, 31657), (981, 31786), (33878, 31657), (4565, 19498), (8661, 19498), (33237, 31786), (32886, 15241), (501, 15370), (1139, 14348), (16439, 47176), (119, 15240), (119, 15112), (119, 14856), (119, 15368), (119, 14344), (501, 31754), (119, 47112), (49238, 15273), (16853, 15402), (60, 16259), (56, 65479), (48, 65479), (444, 15363), (316, 15491), (572, 15491)]
private def lf_2 : List (Nat × Nat) := [(1080, 64455), (1107, 14376), (1107, 47144), (17466, 48069), (16444, 49091), (16440, 49095), (16432, 49095), (16828, 48195), (16700, 48323), (17978, 47557), (17464, 48071), (50234, 15301), (1009, 15364), (1017, 15364), (32894, 16257), (17393, 15364), (33777, 15364), (1146, 48005), (124, 49027), (120, 49031), (80, 65455), (112, 49031), (508, 48131), (380, 48259), (1658, 47493), (1144, 48007), (4176, 20399), (8272, 20399), (16496, 49031), (1043, 30824), (28, 49027), (24, 49031)]
private def lf_3 : List (Nat × Nat) := [(1171, 30824), (284, 48259), (1555, 30824), (1048, 48007), (4112, 53231), (8208, 53231), (17427, 14440), (33811, 30824), (17466, 48005), (16444, 49027), (16440, 49031), (16432, 49031), (16828, 48131), (16700, 48259), (17978, 47493), (17464, 48007), (1139, 47108), (32848, 32687), (17459, 47168), (1139, 48004), (1139, 47876), (1139, 47620), (1139, 47104), (1139, 63488), (115, 48132), (123, 48132), (243, 48132), (883, 48132), (627, 48132), (509, 47106), (16499, 48132), (33906, 15245)]
private def lf_4 : List (Nat × Nat) := [(1139, 15244), (1139, 15116), (1139, 14860), (1139, 14344), (33906, 31629), (1013, 15370), (4597, 3082), (8693, 3082), (16885, 15370), (33269, 15370), (1009, 15374), (2033, 14350), (5105, 3086), (9201, 3086), (17393, 15374), (33777, 15374), (17459, 47180), (17459, 47176), (17459, 48076), (17459, 47948), (17459, 47692), (32880, 15366), (32880, 14340), (32880, 16262), (32880, 16134), (32880, 15878), (32880, 15364), (32880, 14336), (32880, 32647), (31, 63584), (30, 63584), (28, 65507)]
private def lf_5 : List (Nat × Nat) := [(24, 65511), (158, 63584), (284, 64739), (542, 63584), (1048, 64487), (16415, 47200), (33818, 15301), (17329, 48206), (17337, 48198), (18353, 47182), (21425, 35918), (25521, 35918), (32880, 8071), (32880, 7174), (32880, 6148), (33882, 23461), (32880, 8070), (32880, 7942), (32880, 7686), (32880, 7172), (32880, 6144), (32880, 24455), (1009, 39942), (17458, 48077), (16444, 48065), (16432, 49103), (17970, 47565), (17456, 48079), (977, 30760), (20528, 36815), (24624, 40911), (49200, 16335)]
private def lf_6 : List (Nat × Nat) := [(17586, 47181), (16441, 48198), (16433, 48206), (17586, 47177), (17586, 47949), (17586, 47693), (17457, 47182), (20529, 35918), (24625, 40014), (16561, 48206), (18226, 47309), (16569, 48198), (16700, 47297), (16700, 47809), (17585, 47182), (20657, 35918), (24753, 40014), (16821, 48202), (17333, 48202), (20917, 35914), (25013, 35914), (50096, 15439), (49968, 15567), (49712, 15823), (33745, 30760), (24624, 36815), (1138, 48005), (17459, 14412), (17459, 15308), (17459, 15180), (1650, 47493), (1136, 48007)]
private def lf_7 : List (Nat × Nat) := [(17459, 14408), (16435, 48204), (32850, 31661), (16563, 48204), (17203, 48204), (16947, 48204), (20531, 35916), (24627, 35916), (16439, 48200), (33876, 31659), (16567, 48200), (16695, 48200), (16951, 48200), (17845, 47178), (20535, 35912), (24631, 35912), (1075, 63560), (1074, 64461), (49232, 14380), (49232, 14376), (48, 65487), (1202, 63560), (1842, 63560), (1586, 63949), (1072, 64463), (4144, 53199), (8240, 53199), (33842, 15309), (247, 15368), (375, 15368), (631, 15368), (4215, 3080)]
private def lf_8 : List (Nat × Nat) := [(8311, 3080), (16503, 15368), (32887, 15368), (1009, 15372), (5105, 3084), (9201, 3084), (17393, 15372), (33777, 15372), (33906, 15237), (32862, 32673), (18353, 47174), (33906, 31621), (2033, 47110), (1009, 48142), (2033, 47118), (5105, 35854), (9201, 35854), (17393, 48142), (501, 48138), (1013, 48138), (4597, 35850), (8693, 35850), (16885, 48138), (413, 64610), (30, 48065), (412, 64611), (1562, 47557), (1048, 48071), (16797, 48226), (1138, 48013), (17459, 14404), (112, 49039)]
private def lf_9 : List (Nat × Nat) := [(17459, 15300), (17459, 15172), (1650, 47501), (1136, 48015), (17459, 14400), (4208, 36751), (8304, 36751), (16496, 49039), (120, 40839), (120, 7174), (120, 6148), (88, 57255), (120, 7172), (120, 6144), (120, 57223), (20528, 36751), (24624, 40847), (50226, 15301), (113, 48142), (1137, 47118), (4209, 35854), (8305, 39950), (16497, 48142), (241, 48142), (1265, 47118), (4337, 35854), (8433, 39950), (16625, 48142), (8305, 35854), (8433, 35854), (124, 48001), (476, 64547)]
private def lf_10 : List (Nat × Nat) := [(348, 64675), (30, 48001), (1562, 47493), (33681, 30824), (33906, 7045), (33777, 7174), (1139, 6148), (17459, 6208), (1139, 7044), (1139, 6916), (1139, 6660), (33777, 7172), (1139, 6144), (33906, 23429), (17458, 48013), (16444, 48001), (16432, 49039), (17970, 47501), (17456, 48015), (477, 64546), (17586, 47117), (121, 48134), (17586, 47885), (17586, 47629), (17586, 47113), (18226, 47245), (249, 48134), (16700, 47745), (16700, 47233), (34002, 30765), (34002, 30761), (34002, 31533)]
private def lf_11 : List (Nat × Nat) := [(34002, 31277), (113, 16262), (113, 14340), (16433, 49094), (113, 14336), (113, 49030), (16446, 47169), (17586, 47169), (16958, 47169), (81, 30760), (49214, 14401), (1145, 14342), (1147, 14340), (17465, 47174), (1147, 15236), (1147, 15108), (1147, 14852), (127, 14336), (1145, 47110), (127, 16256), (32881, 16262), (32881, 14340), (32881, 14336), (32849, 30760), (126, 47105), (1266, 47105), (638, 47105), (4176, 53167), (8272, 53167), (32785, 30824), (30, 47105), (1170, 63593)]
private def lf_12 : List (Nat × Nat) := [(542, 47105), (49169, 14440), (16446, 47105), (17586, 47105), (16958, 47105), (1147, 47108), (1235, 63528), (95, 63520), (16447, 47168), (1147, 48004), (1147, 47876), (1147, 47620), (127, 47104), (127, 63488), (115, 49028), (123, 49028), (627, 48516), (16499, 49028), (241, 16134), (253, 16130), (249, 16134), (1273, 14342), (34642, 30889), (16625, 16134), (33009, 16134), (497, 15366), (765, 15618), (505, 15366), (1521, 14342), (16881, 15366), (33265, 15366), (1875, 30760)]
private def lf_13 : List (Nat × Nat) := [(16445, 48962), (16441, 48966), (16433, 48966), (16574, 47169), (17594, 47941), (17594, 47685), (16561, 48966), (16573, 48962), (16569, 48966), (17593, 47174), (16817, 48198), (17085, 48450), (16825, 48198), (16688, 48839), (17841, 47174), (127, 16128), (241, 48902), (253, 48898), (249, 48902), (1273, 47110), (16625, 48902), (497, 48134), (765, 48386), (505, 48134), (1521, 47110), (16881, 48134), (126, 47233), (380, 47233), (638, 47233), (125, 48898), (121, 48902), (113, 48902)]
private def lf_14 : List (Nat × Nat) := [(1274, 47877), (1274, 47621), (254, 47105), (16497, 48902), (1811, 30824), (30, 47233), (1938, 30824), (284, 47233), (542, 47233), (18195, 14440), (32913, 30824), (33914, 7045), (33009, 7942), (1147, 6148), (16447, 6208), (1147, 7044), (1147, 6916), (1147, 6660), (127, 6144), (33914, 23429), (16446, 47233), (16958, 47233), (17594, 47877), (17594, 47621), (16574, 47105), (1875, 63528), (127, 47232), (115, 48900), (123, 48900), (243, 48900), (627, 48388), (16499, 48900)]
private def lf_15 : List (Nat × Nat) := [(24624, 40839), (8305, 40710), (8307, 40708), (509, 15362), (16829, 48194), (127, 15360), (509, 48130), (50258, 15277), (17491, 14380), (17491, 14376), (17491, 15276), (17491, 15148), (17491, 14892), (1082, 15237), (1082, 14340), (1082, 48069), (1082, 15236), (1082, 15108), (1082, 14852), (62, 14336), (1082, 64453), (1082, 48005), (2041, 14342), (5073, 3118), (9169, 3118), (469, 15402), (981, 15402), (4565, 3114), (8661, 3114), (33237, 15402), (54, 15241), (17459, 14348)]
private def lf_16 : List (Nat × Nat) := [(54, 48073), (54, 15240), (54, 15112), (54, 14856), (54, 65481), (54, 14344), (54, 64457), (54, 48009), (62, 65473), (48, 14348), (48, 14344), (1080, 14342), (1080, 48071), (1080, 48007), (32894, 32641), (17491, 47148), (17491, 47144), (17491, 48044), (17491, 47916), (17491, 47660), (33850, 15301), (33213, 31810), (124, 32643), (120, 32647), (112, 32647), (508, 31747), (380, 31875), (636, 31875), (32831, 31808), (16496, 15364), (49264, 15366), (49264, 15364)]
private def lf_17 : List (Nat × Nat) := [(509, 64514), (1147, 63492), (1147, 64388), (1147, 64260), (1147, 64004), (127, 64512)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 113 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 113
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

private def g_s1 : Graph := extend g_0 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 8 (extend g_s1 13 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_s1 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 10 (extend g_s1 13 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33914) (b := 15237) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 1139) (b := 14340) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33882) (b := 31653) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_1
  · exact good_sound (a := 1139) (b := 15236) sub' (by decide)
  · exact good_sound (a := 1139) (b := 15108) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14852) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 1139) (b := 14336) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14336) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33914) (b := 31621) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_3

private def g_s2 : Graph := extend g_0 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 16 (extend g_s2 3 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 3 6

private def g_s4 : Graph := extend g_s3 15 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 21 (extend g_s4 13 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 32 (extend g_s4 13 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32880) (b := 16263) sub' (by decide)
  · exact good_sound (a := 32880) (b := 15366) sub' (by decide)
  · exact good_sound (a := 32880) (b := 14340) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33882) (b := 31653) sub' (by decide)
  · exact sound deg 6 21 _ sub' cert_5
  · exact good_sound (a := 32880) (b := 16262) sub' (by decide)
  · exact good_sound (a := 32880) (b := 16134) sub' (by decide)
  · exact good_sound (a := 32880) (b := 15878) sub' (by decide)
  · exact good_sound (a := 32880) (b := 15364) sub' (by decide)
  · exact good_sound (a := 32880) (b := 14336) sub' (by decide)
  · exact good_sound (a := 32880) (b := 14336) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32880) (b := 32647) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 33 (extend g_s3 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 36 (extend g_s3 15 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17459) (b := 47180) sub' (by decide)
  · exact good_sound (a := 17459) (b := 47176) sub' (by decide)
  · exact good_sound (a := 32848) (b := 32687) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 17459) (b := 47176) sub' (by decide)
  · exact good_sound (a := 17459) (b := 48076) sub' (by decide)
  · exact good_sound (a := 17459) (b := 47948) sub' (by decide)
  · exact good_sound (a := 17459) (b := 47692) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_7
  · exact good_sound (a := 17459) (b := 47176) sub' (by decide)
  · exact good_sound (a := 17459) (b := 47176) sub' (by decide)
  · exact good_sound (a := 17459) (b := 47176) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_8
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 37 (extend g_s2 3 10) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s2 3 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 41 (extend g_s5 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 42 (extend g_s5 9 11) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 44 (extend g_s6 13 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 53 (extend g_s6 13 15) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33906) (b := 15237) sub' (by decide)
  · exact good_sound (a := 33777) (b := 15366) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14340) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33882) (b := 31653) sub' (by decide)
  · exact sound deg 6 44 _ sub' cert_12
  · exact good_sound (a := 1139) (b := 15236) sub' (by decide)
  · exact good_sound (a := 1139) (b := 15108) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14852) sub' (by decide)
  · exact good_sound (a := 33777) (b := 15364) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14336) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14336) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33906) (b := 31621) sub' (by decide)
  · exact sound deg 6 53 _ sub' cert_13

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1009) (b := 48142) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 41 _ sub' cert_10
  · exact good_sound (a := 1009) (b := 48142) sub' (by decide)
  · exact good_sound (a := 1009) (b := 48142) sub' (by decide)
  · exact good_sound (a := 1009) (b := 48142) sub' (by decide)
  · exact good_sound (a := 1009) (b := 48142) sub' (by decide)
  · exact good_sound (a := 1009) (b := 48142) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2033) (b := 47118) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_11
  · exact good_sound (a := 5105) (b := 35854) sub' (by decide)
  · exact good_sound (a := 9201) (b := 35854) sub' (by decide)
  · exact good_sound (a := 17393) (b := 48142) sub' (by decide)
  · exact node_6 deg sub'

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33906) (b := 15245) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_4
  · exact good_sound (a := 1139) (b := 14348) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1139) (b := 15244) sub' (by decide)
  · exact good_sound (a := 1139) (b := 15116) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14860) sub' (by decide)
  · exact sound deg 4 37 _ sub' cert_9
  · exact good_sound (a := 1139) (b := 14344) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14344) sub' (by decide)
  · exact good_sound (a := 1139) (b := 14344) sub' (by decide)
  · exact good_sound (a := 33906) (b := 31629) sub' (by decide)
  · exact node_5 deg sub'

private def g_s7 : Graph := extend g_0 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 63 (extend g_s7 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 64 (extend g_s7 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 66 (extend g_s7 0 10) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 0 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 69 (extend g_s8 13 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 70 (extend g_s8 13 15) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33914) (b := 15237) sub' (by decide)
  · exact good_sound (a := 32881) (b := 16262) sub' (by decide)
  · exact good_sound (a := 32881) (b := 14340) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33882) (b := 31653) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_17
  · exact good_sound (a := 32881) (b := 16262) sub' (by decide)
  · exact good_sound (a := 32881) (b := 16262) sub' (by decide)
  · exact good_sound (a := 32881) (b := 16262) sub' (by decide)
  · exact good_sound (a := 32881) (b := 16262) sub' (by decide)
  · exact good_sound (a := 32881) (b := 14336) sub' (by decide)
  · exact good_sound (a := 32881) (b := 14336) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33914) (b := 31621) sub' (by decide)
  · exact sound deg 6 70 _ sub' cert_18

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34002) (b := 30765) sub' (by decide)
  · exact good_sound (a := 34002) (b := 30761) sub' (by decide)
  · exact sound deg 2 63 _ sub' cert_14
  · exact good_sound (a := 34002) (b := 30761) sub' (by decide)
  · exact sound deg 3 64 _ sub' cert_15
  · exact absurd (by decide) hn
  · exact good_sound (a := 34002) (b := 31533) sub' (by decide)
  · exact good_sound (a := 34002) (b := 31277) sub' (by decide)
  · exact sound deg 3 66 _ sub' cert_16
  · exact good_sound (a := 34002) (b := 30761) sub' (by decide)
  · exact good_sound (a := 34002) (b := 30761) sub' (by decide)
  · exact good_sound (a := 34002) (b := 30761) sub' (by decide)
  · exact good_sound (a := 34002) (b := 30761) sub' (by decide)
  · exact node_8 deg sub'

private def g_s9 : Graph := extend g_0 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 76 (extend g_s9 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 78 (extend g_s9 13 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 82 (extend g_s9 13 10) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 84 (extend g_s10 7 9) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 7 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 86 (extend g_s11 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 87 (extend g_s11 6 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126) (b := 47233) sub' (by decide)
  · exact good_sound (a := 124) (b := 49027) sub' (by decide)
  · exact good_sound (a := 120) (b := 49031) sub' (by decide)
  · exact good_sound (a := 80) (b := 65455) sub' (by decide)
  · exact good_sound (a := 112) (b := 49031) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 86 _ sub' cert_23
  · exact good_sound (a := 380) (b := 47233) sub' (by decide)
  · exact good_sound (a := 638) (b := 47233) sub' (by decide)
  · exact good_sound (a := 1144) (b := 48007) sub' (by decide)
  · exact sound deg 6 87 _ sub' cert_24
  · exact good_sound (a := 4176) (b := 53167) sub' (by decide)
  · exact good_sound (a := 8272) (b := 53167) sub' (by decide)
  · exact good_sound (a := 16496) (b := 49031) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 241) (b := 48902) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 253) (b := 48898) sub' (by decide)
  · exact good_sound (a := 249) (b := 48902) sub' (by decide)
  · exact good_sound (a := 241) (b := 48902) sub' (by decide)
  · exact good_sound (a := 241) (b := 48902) sub' (by decide)
  · exact good_sound (a := 241) (b := 48902) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 84 _ sub' cert_22
  · exact good_sound (a := 1273) (b := 47110) sub' (by decide)
  · exact good_sound (a := 34642) (b := 30889) sub' (by decide)
  · exact good_sound (a := 34642) (b := 30889) sub' (by decide)
  · exact good_sound (a := 34642) (b := 30889) sub' (by decide)
  · exact good_sound (a := 16625) (b := 48902) sub' (by decide)
  · exact node_11 deg sub'

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33914) (b := 15237) sub' (by decide)
  · exact sound deg 3 76 _ sub' cert_19
  · exact good_sound (a := 1147) (b := 14340) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33882) (b := 31653) sub' (by decide)
  · exact sound deg 4 78 _ sub' cert_20
  · exact good_sound (a := 1147) (b := 15236) sub' (by decide)
  · exact good_sound (a := 1147) (b := 15108) sub' (by decide)
  · exact good_sound (a := 1147) (b := 14852) sub' (by decide)
  · exact sound deg 2 82 _ sub' cert_21
  · exact good_sound (a := 127) (b := 14336) sub' (by decide)
  · exact good_sound (a := 127) (b := 14336) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33914) (b := 31621) sub' (by decide)
  · exact node_10 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 97 (extend g_0 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 98 (extend g_0 10 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 33874) (b := 31661) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33874) (b := 31661) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 33874) (b := 31661) sub' (by decide)
  · exact node_7 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 34386) (b := 31149) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 97 _ sub' cert_25
  · exact good_sound (a := 37970) (b := 19373) sub' (by decide)
  · exact good_sound (a := 42066) (b := 19373) sub' (by decide)
  · exact sound deg 6 98 _ sub' cert_26
  · exact good_sound (a := 33874) (b := 31661) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30040

theorem PEqualNP.Outside.L_lib_30040 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30040.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
