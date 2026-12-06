import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29204

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 5], [5, 11], [0, 6], [0, 12], [1, 8], [1, 2], [2, 10], [2, 3], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 8 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [122, 0, 0, 123, 1, 124, 76, 125, 0, 126, 127, 90, 113]), (10, [2, 128, 0, 0, 128, 14, 128, 64, 70, 128, 0, 128, 128]), (5, [0, 3, 129, 130, 131, 0, 0, 132, 133, 6, 9, 134, 11]), (7, [135, 0, 136, 4, 135, 5, 135, 0, 0, 137, 138, 135, 139]), (2, [140, 141, 0, 0, 0, 142, 143, 144, 145, 141, 141, 146, 147]), (2, [140, 148, 0, 0, 0, 149, 150, 144, 148, 148, 148, 151, 152]), (1, [153, 0, 0, 7, 154, 8, 155, 156, 157, 0, 158, 159, 160]), (2, [161, 162, 0, 0, 0, 163, 164, 165, 166, 167, 168, 169, 170]), (2, [171, 162, 0, 0, 0, 149, 164, 172, 173, 174, 175, 169, 170]), (2, [176, 177, 0, 0, 0, 149, 178, 144, 145, 177, 10, 179, 180]), (9, [181, 181, 0, 182, 181, 181, 183, 184, 185, 0, 0, 186, 187]), (12, [0, 0, 188, 189, 190, 190, 191, 192, 193, 12, 13, 194, 0]), (1, [195, 0, 0, 196, 197, 198, 199, 200, 201, 0, 202, 203, 204]), (9, [205, 206, 0, 207, 208, 209, 210, 211, 206, 0, 0, 212, 213]), (12, [0, 0, 214, 215, 216, 15, 216, 46, 53, 62, 63, 216, 0]), (9, [217, 218, 0, 16, 213, 31, 213, 219, 218, 0, 0, 213, 213]), (2, [220, 221, 0, 0, 0, 222, 17, 223, 224, 221, 182, 27, 30]), (11, [225, 226, 227, 228, 229, 0, 0, 230, 18, 231, 232, 0, 233]), (3, [234, 235, 236, 0, 0, 0, 19, 237, 236, 235, 235, 238, 26]), (4, [239, 240, 241, 242, 0, 0, 20, 243, 23, 244, 245, 0, 246]), (5, [0, 247, 248, 249, 250, 0, 0, 21, 22, 251, 252, 253, 254]), (0, [0, 0, 255, 256, 257, 257, 258, 0, 258, 259, 260, 261, 258]), (7, [262, 0, 263, 143, 262, 262, 264, 0, 0, 265, 266, 267, 268]), (5, [0, 247, 248, 249, 250, 0, 0, 24, 25, 251, 252, 253, 254]), (0, [0, 0, 255, 256, 257, 257, 258, 0, 258, 259, 260, 261, 258]), (7, [262, 0, 263, 143, 262, 262, 135, 0, 0, 265, 266, 267, 139]), (6, [0, 269, 270, 271, 272, 272, 0, 273, 270, 274, 275, 276, 0]), (4, [277, 278, 241, 279, 0, 0, 280, 281, 28, 282, 245, 0, 283]), (11, [284, 285, 286, 287, 229, 0, 0, 288, 286, 285, 289, 0, 29]), (6, [0, 290, 276, 291, 292, 292, 0, 293, 276, 294, 295, 276, 0]), (5, [0, 296, 297, 298, 299, 0, 0, 300, 297, 301, 302, 303, 297]), (2, [220, 221, 0, 0, 0, 149, 32, 304, 305, 221, 181, 42, 45])]
private def br_1 : List (Nat × List Nat) := [(11, [306, 307, 227, 228, 229, 0, 0, 308, 33, 309, 310, 0, 311]), (3, [234, 235, 312, 0, 0, 0, 34, 313, 312, 235, 314, 315, 41]), (4, [316, 317, 241, 242, 0, 0, 35, 318, 38, 319, 320, 0, 321]), (5, [0, 322, 248, 249, 250, 0, 0, 36, 37, 323, 252, 253, 254]), (0, [0, 0, 255, 256, 257, 257, 324, 0, 324, 325, 260, 261, 324]), (7, [262, 0, 263, 143, 262, 262, 264, 0, 0, 326, 266, 267, 268]), (5, [0, 322, 248, 249, 250, 0, 0, 39, 40, 323, 252, 253, 254]), (0, [0, 0, 255, 256, 257, 257, 324, 0, 324, 325, 260, 261, 324]), (7, [262, 0, 263, 143, 262, 262, 135, 0, 0, 326, 266, 267, 139]), (6, [0, 327, 328, 271, 272, 272, 0, 329, 328, 330, 331, 332, 0]), (4, [333, 334, 241, 279, 0, 0, 335, 336, 43, 337, 320, 0, 338]), (11, [284, 285, 339, 287, 229, 0, 0, 340, 339, 285, 341, 0, 44]), (6, [0, 342, 332, 291, 292, 292, 0, 343, 332, 344, 345, 332, 0]), (5, [0, 346, 347, 298, 299, 0, 0, 348, 347, 349, 302, 303, 347]), (2, [350, 47, 0, 0, 0, 149, 351, 144, 145, 48, 50, 352, 353]), (7, [148, 0, 354, 141, 148, 148, 355, 0, 0, 356, 357, 358, 359]), (1, [174, 0, 0, 167, 174, 174, 360, 361, 49, 0, 362, 363, 364]), (7, [148, 0, 365, 141, 148, 148, 355, 0, 0, 366, 357, 358, 359]), (9, [181, 181, 0, 182, 181, 181, 183, 184, 51, 0, 0, 186, 187]), (7, [148, 0, 367, 141, 148, 148, 355, 0, 0, 52, 368, 358, 359]), (1, [175, 0, 0, 168, 175, 175, 369, 370, 366, 0, 371, 372, 373]), (2, [350, 54, 0, 0, 0, 149, 374, 144, 145, 56, 58, 375, 376]), (7, [148, 0, 55, 141, 148, 148, 355, 0, 0, 356, 357, 358, 359]), (3, [377, 378, 236, 0, 0, 0, 379, 237, 236, 378, 378, 380, 381]), (1, [174, 0, 0, 167, 174, 174, 360, 361, 57, 0, 362, 363, 364]), (7, [148, 0, 365, 141, 148, 148, 355, 0, 0, 366, 357, 358, 359]), (9, [181, 181, 0, 182, 181, 181, 183, 184, 59, 0, 0, 186, 187]), (7, [148, 0, 367, 141, 148, 148, 355, 0, 0, 60, 368, 358, 359]), (1, [175, 0, 0, 168, 175, 175, 369, 370, 366, 0, 61, 372, 373]), (3, [382, 383, 384, 0, 0, 0, 385, 386, 384, 387, 383, 388, 389]), (1, [195, 0, 0, 196, 204, 198, 204, 200, 201, 0, 390, 204, 204]), (9, [391, 392, 0, 207, 213, 209, 213, 393, 392, 0, 0, 213, 213])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 394, 395, 396, 396, 397, 0, 398, 65, 68, 399, 400]), (2, [176, 401, 0, 0, 0, 149, 402, 403, 404, 66, 67, 405, 406]), (1, [407, 0, 0, 408, 407, 407, 409, 361, 410, 0, 411, 412, 413]), (1, [414, 0, 0, 415, 414, 414, 416, 370, 410, 0, 417, 418, 419]), (2, [176, 420, 0, 0, 0, 149, 421, 403, 404, 420, 69, 422, 423]), (9, [424, 424, 0, 425, 424, 424, 426, 184, 427, 0, 0, 428, 429]), (7, [430, 0, 431, 432, 430, 430, 433, 0, 0, 71, 74, 434, 435]), (2, [176, 436, 0, 0, 0, 149, 437, 403, 404, 72, 73, 438, 439]), (1, [174, 0, 0, 167, 174, 174, 360, 361, 366, 0, 411, 363, 364]), (1, [175, 0, 0, 168, 175, 175, 369, 370, 366, 0, 440, 372, 373]), (2, [176, 441, 0, 0, 0, 149, 442, 403, 404, 441, 75, 443, 444]), (9, [181, 181, 0, 182, 181, 181, 183, 184, 445, 0, 0, 186, 187]), (5, [0, 446, 447, 448, 449, 0, 0, 77, 84, 450, 451, 452, 453]), (10, [132, 132, 0, 0, 132, 78, 132, 82, 83, 132, 0, 132, 454]), (0, [0, 0, 455, 456, 457, 79, 458, 0, 458, 80, 81, 459, 458]), (2, [350, 460, 0, 0, 0, 461, 460, 462, 460, 460, 460, 463, 460]), (1, [464, 0, 0, 465, 464, 466, 467, 468, 467, 0, 469, 470, 467]), (3, [377, 260, 260, 0, 0, 0, 260, 471, 260, 260, 472, 473, 260]), (12, [0, 0, 474, 475, 476, 476, 477, 478, 477, 479, 480, 481, 0]), (0, [0, 0, 482, 483, 484, 484, 485, 0, 458, 486, 487, 488, 489]), (10, [133, 133, 0, 0, 133, 85, 133, 490, 89, 133, 0, 133, 491]), (7, [135, 0, 136, 492, 135, 86, 135, 0, 0, 87, 88, 135, 139]), (2, [350, 150, 0, 0, 0, 493, 150, 144, 150, 150, 150, 151, 150]), (1, [494, 0, 0, 495, 494, 496, 497, 498, 497, 0, 499, 500, 497]), (9, [501, 502, 0, 503, 501, 504, 502, 505, 502, 0, 0, 506, 502]), (12, [0, 0, 507, 508, 509, 509, 477, 478, 477, 510, 511, 481, 0]), (4, [91, 512, 513, 514, 0, 0, 515, 92, 93, 516, 517, 0, 518]), (5, [0, 519, 520, 521, 522, 0, 0, 523, 524, 525, 526, 524, 527]), (12, [0, 0, 214, 528, 216, 529, 481, 530, 481, 531, 532, 481, 0]), (5, [0, 519, 520, 533, 522, 0, 0, 94, 101, 534, 535, 107, 527]), (10, [132, 132, 0, 0, 132, 95, 132, 99, 100, 132, 0, 132, 454]), (0, [0, 0, 455, 456, 457, 96, 459, 0, 459, 97, 98, 459, 459])]
private def br_3 : List (Nat × List Nat) := [(2, [350, 463, 0, 0, 0, 461, 463, 536, 463, 463, 463, 463, 463]), (1, [464, 0, 0, 465, 464, 466, 470, 537, 470, 0, 469, 470, 470]), (3, [377, 473, 473, 0, 0, 0, 473, 538, 473, 473, 539, 473, 473]), (12, [0, 0, 474, 475, 476, 476, 481, 530, 481, 540, 541, 481, 0]), (0, [0, 0, 542, 543, 544, 544, 485, 0, 459, 545, 546, 547, 489]), (10, [133, 133, 0, 0, 133, 102, 133, 490, 106, 133, 0, 133, 491]), (7, [135, 0, 136, 492, 135, 103, 135, 0, 0, 104, 105, 135, 139]), (2, [350, 151, 0, 0, 0, 493, 151, 144, 151, 151, 151, 151, 151]), (1, [494, 0, 0, 495, 494, 496, 500, 498, 500, 0, 499, 500, 500]), (9, [501, 506, 0, 503, 501, 504, 506, 505, 506, 0, 0, 506, 506]), (12, [0, 0, 507, 508, 509, 509, 481, 530, 481, 548, 549, 481, 0]), (2, [550, 551, 0, 0, 0, 149, 552, 553, 551, 551, 551, 108, 303]), (3, [554, 555, 555, 0, 0, 0, 253, 556, 555, 555, 555, 109, 557]), (10, [134, 558, 0, 0, 128, 110, 559, 560, 558, 558, 0, 128, 561]), (12, [0, 0, 380, 562, 216, 111, 481, 530, 481, 563, 564, 481, 0]), (11, [565, 566, 238, 567, 229, 0, 0, 568, 569, 570, 571, 0, 112]), (6, [0, 572, 573, 574, 575, 575, 0, 576, 577, 578, 579, 577, 0]), (6, [0, 580, 581, 582, 583, 583, 0, 114, 118, 584, 585, 586, 0]), (5, [0, 587, 588, 589, 590, 0, 0, 115, 116, 591, 592, 593, 117]), (0, [0, 0, 594, 595, 596, 597, 458, 0, 598, 599, 600, 459, 598]), (0, [0, 0, 601, 595, 602, 597, 602, 0, 598, 599, 600, 602, 598]), (0, [0, 0, 601, 595, 602, 597, 602, 0, 598, 599, 600, 602, 598]), (5, [0, 587, 588, 589, 590, 0, 0, 119, 120, 591, 592, 593, 121]), (12, [0, 0, 214, 603, 216, 604, 477, 605, 606, 607, 608, 481, 0]), (12, [0, 0, 214, 609, 216, 610, 477, 605, 606, 611, 612, 481, 0]), (12, [0, 0, 214, 609, 216, 610, 477, 605, 606, 611, 612, 481, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(4214, 385), (6230, 425), (6230, 417), (55, 384), (6230, 1961), (6230, 1449), (7762, 429), (52, 1923), (56, 1923), (48, 1923), (3667, 428), (3667, 300), (2096, 1923), (2257, 1838), (2261, 1834), (3793, 302), (3281, 814), (6353, 1838), (1594, 389), (185, 1798), (2265, 1830), (185, 5958), (1587, 388), (1587, 260), (185, 8006), (185, 5894), (177, 1798), (7770, 421), (177, 5958), (177, 8006), (177, 5894), (564, 387)]
private def lf_1 : List (Nat × Nat) := [(2131, 1836), (564, 4547), (564, 386), (564, 258), (564, 1411), (564, 6595), (564, 4483), (4218, 389), (1592, 262), (2139, 1828), (1592, 4551), (59, 388), (59, 260), (59, 1796), (59, 1284), (1592, 6599), (1592, 4487), (4210, 389), (51, 388), (51, 260), (51, 1796), (51, 1284), (5754, 389), (1080, 774), (1080, 5063), (1080, 7111), (1080, 4999), (563, 1284), (571, 1284), (627, 1284), (691, 1284), (1076, 770)]
private def lf_2 : List (Nat × Nat) := [(2611, 1284), (4659, 1284), (4212, 1923), (4216, 1923), (4144, 1923), (4208, 1923), (3667, 4524), (3667, 4396), (6256, 1923), (4724, 387), (6740, 427), (2131, 5932), (6740, 419), (4660, 451), (4724, 386), (4724, 258), (4724, 1411), (4660, 2499), (6226, 429), (5236, 899), (5236, 770), (7252, 939), (2643, 5420), (7252, 931), (5172, 963), (5236, 898), (5172, 3011), (6738, 429), (6228, 1963), (6232, 1955), (6224, 1967), (4208, 899)]
private def lf_3 : List (Nat × Nat) := [(4208, 770), (4208, 898), (4208, 1927), (4208, 1798), (6746, 421), (571, 388), (571, 260), (2587, 4452), (2586, 4581), (2068, 6123), (2072, 6119), (2064, 6127), (2714, 4452), (2584, 4583), (3092, 5099), (6682, 453), (4208, 1935), (4208, 1806), (1587, 268), (1587, 396), (1587, 2316), (539, 4452), (538, 4581), (20, 6123), (24, 6119), (666, 4452), (536, 4583), (1044, 5099), (4634, 453), (570, 4549), (52, 6091), (56, 6087)]
private def lf_4 : List (Nat × Nat) := [(48, 6095), (568, 4551), (1072, 5071), (2096, 6095), (4144, 1999), (53, 5962), (57, 5958), (49, 5966), (698, 4421), (569, 4422), (1073, 4942), (2097, 5966), (177, 5966), (181, 5962), (209, 1838), (697, 4422), (1201, 4942), (2225, 5966), (4305, 1838), (1650, 4493), (571, 324), (2136, 1955), (112, 6031), (571, 452), (1648, 4495), (571, 1348), (571, 2372), (539, 6500), (538, 6629), (24, 8167), (4698, 2469), (666, 6500)]
private def lf_5 : List (Nat × Nat) := [(536, 6631), (4634, 2533), (4208, 3975), (4208, 3846), (571, 2308), (2072, 6115), (571, 2436), (571, 3332), (634, 6533), (120, 8071), (112, 8071), (571, 2500), (632, 6535), (571, 3396), (570, 4485), (2651, 4388), (56, 6023), (48, 6023), (2651, 4516), (568, 4487), (1072, 4999), (2096, 6023), (563, 388), (563, 260), (3611, 4452), (3610, 4581), (3738, 4452), (3608, 4583), (3092, 5091), (7706, 453), (563, 268), (563, 396)]
private def lf_6 : List (Nat × Nat) := [(563, 1292), (563, 2316), (1563, 4452), (1562, 4581), (1690, 4452), (1560, 4583), (1044, 5091), (5658, 453), (562, 4557), (560, 4559), (690, 4429), (561, 4430), (689, 4430), (626, 4493), (563, 324), (563, 452), (624, 4495), (563, 1348), (563, 2372), (1563, 6500), (1562, 6629), (5722, 2469), (1690, 6500), (1560, 6631), (5658, 2533), (563, 2308), (563, 2436), (563, 3332), (626, 6533), (563, 2500), (624, 6535), (563, 3396)]
private def lf_7 : List (Nat × Nat) := [(562, 4485), (3675, 4388), (3675, 4516), (560, 4487), (5746, 389), (1587, 4548), (1587, 6596), (1587, 4484), (6356, 1835), (241, 1798), (1713, 262), (1201, 774), (2225, 1798), (4273, 1798), (115, 1796), (179, 1796), (1075, 772), (2099, 1796), (4147, 1796), (181, 258), (693, 258), (181, 770), (1201, 770), (115, 1284), (179, 1284), (6868, 1323), (2099, 1284), (4147, 1284), (1587, 4420), (1587, 6468), (1587, 4356), (5746, 397)]
private def lf_8 : List (Nat × Nat) := [(181, 1802), (1587, 4428), (1587, 6476), (1587, 4364), (5234, 909), (693, 1290), (1075, 268), (1075, 4428), (1075, 908), (1075, 780), (1075, 6476), (1075, 4364), (6740, 1451), (5232, 899), (5232, 770), (5232, 898), (53, 1922), (57, 1922), (49, 1922), (113, 1922), (7890, 301), (2097, 1922), (4145, 1922), (1593, 262), (1593, 4422), (1595, 388), (1595, 260), (1593, 6470), (1593, 4358), (51, 1924), (59, 1924), (115, 1924)]
private def lf_9 : List (Nat × Nat) := [(565, 258), (1083, 772), (2099, 1924), (4147, 1924), (51, 1412), (59, 1412), (115, 1412), (565, 1410), (2099, 1412), (4147, 1412), (1081, 774), (1081, 4934), (1081, 6982), (1081, 4870), (563, 1412), (571, 1412), (627, 1412), (1077, 770), (2611, 1412), (4659, 1412), (177, 1794), (181, 1794), (185, 1794), (241, 1794), (2225, 1794), (4273, 1794), (1721, 262), (1721, 4422), (1721, 6470), (1721, 4358), (693, 1282), (1209, 774)]
private def lf_10 : List (Nat × Nat) := [(1209, 4934), (1209, 6982), (1209, 4870), (1205, 770), (54, 4545), (52, 4545), (56, 4545), (48, 4545), (564, 4545), (1076, 4545), (2096, 4545), (4150, 449), (7763, 428), (2133, 1962), (2137, 1954), (2129, 1966), (182, 4417), (182, 6465), (49, 5958), (3675, 420), (49, 6086), (49, 8006), (2131, 428), (2645, 426), (2645, 418), (565, 4418), (565, 4546), (2645, 1450), (565, 6466), (1073, 5070), (182, 5449), (1073, 6990)]
private def lf_11 : List (Nat × Nat) := [(4212, 1922), (4216, 1922), (4208, 1922), (55, 4416), (55, 4544), (55, 6080), (55, 5568), (55, 6464), (53, 5954), (57, 5954), (49, 5954), (113, 1794), (182, 5953), (182, 5441), (2097, 5954), (4145, 1794), (3795, 300), (7763, 300), (2265, 1826), (3675, 292), (2131, 300), (2773, 298), (2773, 290), (693, 4418), (2259, 300), (2773, 1322), (693, 6466), (2643, 300), (1201, 4930), (3285, 810), (3285, 802), (2771, 300)]
private def lf_12 : List (Nat × Nat) := [(1201, 6978), (4212, 1794), (4216, 1794), (4208, 1794), (55, 5952), (55, 5440), (22, 6625), (20, 8171), (24, 6625), (4182, 2465), (532, 6625), (1044, 6625), (4118, 2529), (54, 6593), (52, 6593), (23, 2344), (48, 6593), (23, 2464), (23, 2336), (23, 3880), (23, 3368), (4150, 2497), (150, 6504), (150, 6496), (55, 6592), (150, 8040), (150, 7528), (56, 6593), (564, 6593), (1076, 6593), (49, 8134), (565, 6594)]
private def lf_13 : List (Nat × Nat) := [(1073, 7118), (182, 7497), (55, 8128), (55, 7616), (53, 8002), (57, 8002), (49, 8002), (182, 8001), (182, 7489), (2097, 1794), (55, 8000), (55, 7488), (2096, 1927), (2096, 1798), (2096, 6087), (2096, 1926), (2096, 1935), (2096, 1806), (2096, 1934), (2096, 6031), (2096, 1794), (2096, 6083), (2096, 1922), (2096, 6019), (55, 6472), (55, 8008), (55, 7496), (4208, 3983), (4208, 3854), (55, 2312), (55, 2432), (55, 2304)]
private def lf_14 : List (Nat × Nat) := [(55, 3848), (55, 3336), (118, 6529), (1587, 2380), (55, 2376), (112, 8079), (55, 2496), (55, 2368), (55, 3912), (55, 3400), (118, 4481), (116, 4481), (120, 4481), (112, 4481), (628, 4481), (1140, 4481), (2160, 4481), (54, 4481), (52, 4481), (56, 4481), (48, 4481), (564, 4481), (1076, 4481), (2096, 4481), (2133, 6058), (2262, 4393), (2129, 6062), (2262, 4385), (246, 4353), (2262, 5929), (2262, 5417), (2133, 5930)]
private def lf_15 : List (Nat × Nat) := [(2129, 5934), (2135, 4520), (2135, 4512), (55, 4480), (55, 4352), (2135, 6056), (2135, 5544), (2135, 4392), (2135, 4384), (2135, 5928), (2135, 5416)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 122 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 122
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 4 2 (extend g_s1 10 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 5

private def g_s3 : Graph := extend g_s2 12 5

private def g_s4 : Graph := extend g_s3 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 17 (extend g_s4 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 27 (extend g_s4 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 30 (extend g_s4 2 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4208) (b := 1927) sub' (by decide)
  · exact good_sound (a := 4208) (b := 1798) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6746) (b := 421) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_1
  · exact good_sound (a := 571) (b := 388) sub' (by decide)
  · exact good_sound (a := 571) (b := 260) sub' (by decide)
  · exact good_sound (a := 4208) (b := 1798) sub' (by decide)
  · exact good_sound (a := 571) (b := 1284) sub' (by decide)
  · exact sound deg 4 27 _ sub' cert_2
  · exact sound deg 2 30 _ sub' cert_3

private def g_s5 : Graph := extend g_s3 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 32 (extend g_s5 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 42 (extend g_s5 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 45 (extend g_s5 2 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4208) (b := 1927) sub' (by decide)
  · exact good_sound (a := 4208) (b := 1798) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7770) (b := 421) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_4
  · exact good_sound (a := 563) (b := 388) sub' (by decide)
  · exact good_sound (a := 563) (b := 260) sub' (by decide)
  · exact good_sound (a := 4208) (b := 1798) sub' (by decide)
  · exact good_sound (a := 563) (b := 1284) sub' (by decide)
  · exact sound deg 4 42 _ sub' cert_5
  · exact sound deg 2 45 _ sub' cert_6

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4208) (b := 899) sub' (by decide)
  · exact good_sound (a := 4208) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 6738) (b := 429) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 6738) (b := 429) sub' (by decide)
  · exact good_sound (a := 4208) (b := 898) sub' (by decide)
  · exact good_sound (a := 4208) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6738) (b := 429) sub' (by decide)
  · exact good_sound (a := 6738) (b := 429) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 46 (extend g_s2 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 53 (extend g_s2 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 62 (extend g_s2 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 63 (extend g_s2 12 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6228) (b := 1963) sub' (by decide)
  · exact good_sound (a := 6232) (b := 1955) sub' (by decide)
  · exact good_sound (a := 6224) (b := 1967) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 6224) (b := 1967) sub' (by decide)
  · exact sound deg 5 46 _ sub' cert_7
  · exact sound deg 6 53 _ sub' cert_8
  · exact sound deg 2 62 _ sub' cert_9
  · exact sound deg 2 63 _ sub' cert_10
  · exact good_sound (a := 6224) (b := 1967) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 64 (extend g_s1 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 70 (extend g_s1 10 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 2 _ sub' cert_0
  · exact good_sound (a := 7762) (b := 429) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7762) (b := 429) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 7762) (b := 429) sub' (by decide)
  · exact sound deg 4 64 _ sub' cert_11
  · exact sound deg 4 70 _ sub' cert_12
  · exact good_sound (a := 7762) (b := 429) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7762) (b := 429) sub' (by decide)
  · exact good_sound (a := 7762) (b := 429) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 76 (extend g_0 8 6) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_0 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 91 (extend g_s6 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 92 (extend g_s6 4 7) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 4 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 94 (extend g_s7 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 101 (extend g_s7 5 8) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 5 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 108 (extend g_s8 2 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2096) (b := 1927) sub' (by decide)
  · exact good_sound (a := 2096) (b := 1798) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7770) (b := 421) sub' (by decide)
  · exact good_sound (a := 2096) (b := 6087) sub' (by decide)
  · exact good_sound (a := 2096) (b := 1926) sub' (by decide)
  · exact good_sound (a := 2096) (b := 1798) sub' (by decide)
  · exact good_sound (a := 2096) (b := 1798) sub' (by decide)
  · exact good_sound (a := 2096) (b := 1798) sub' (by decide)
  · exact sound deg 6 108 _ sub' cert_18
  · exact good_sound (a := 2096) (b := 6023) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 54) (b := 6593) sub' (by decide)
  · exact good_sound (a := 52) (b := 6593) sub' (by decide)
  · exact good_sound (a := 56) (b := 6593) sub' (by decide)
  · exact good_sound (a := 48) (b := 6593) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 94 _ sub' cert_16
  · exact sound deg 4 101 _ sub' cert_17
  · exact good_sound (a := 564) (b := 6593) sub' (by decide)
  · exact good_sound (a := 1076) (b := 6593) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 4150) (b := 2497) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 91 _ sub' cert_14
  · exact good_sound (a := 22) (b := 6625) sub' (by decide)
  · exact good_sound (a := 20) (b := 8171) sub' (by decide)
  · exact good_sound (a := 24) (b := 6625) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4182) (b := 2465) sub' (by decide)
  · exact sound deg 2 92 _ sub' cert_15
  · exact node_7 deg sub'
  · exact good_sound (a := 532) (b := 6625) sub' (by decide)
  · exact good_sound (a := 1044) (b := 6625) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4118) (b := 2529) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 113 (extend g_0 8 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4214) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6230) (b := 425) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 6230) (b := 417) sub' (by decide)
  · exact sound deg 5 76 _ sub' cert_13
  · exact good_sound (a := 55) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6230) (b := 1961) sub' (by decide)
  · exact good_sound (a := 6230) (b := 1449) sub' (by decide)
  · exact node_6 deg sub'
  · exact sound deg 4 113 _ sub' cert_19

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29204

theorem PEqualNP.Outside.L_lib_29204 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 5], [5, 11], [0, 6], [0, 12], [1, 8], [1, 2], [2, 10], [2, 3], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29204.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
