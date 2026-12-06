import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30038

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 13], [0, 15], [3, 4], [6, 12], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 12 ∧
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
  a.testBit 2 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [122, 0, 0, 123, 1, 124, 22, 122, 122, 0, 125, 52, 122, 76, 126, 122]), (4, [127, 2, 128, 3, 0, 0, 0, 127, 127, 127, 15, 129, 127, 130, 131, 127]), (6, [0, 0, 132, 133, 132, 134, 0, 135, 136, 137, 138, 132, 139, 132, 140, 139]), (13, [141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 143, 4, 0, 150, 151]), (10, [152, 152, 0, 0, 5, 153, 152, 152, 152, 152, 0, 154, 152, 155, 156, 152]), (1, [157, 0, 0, 6, 11, 158, 157, 157, 157, 157, 0, 159, 157, 160, 161, 157]), (6, [0, 0, 132, 7, 132, 162, 0, 135, 136, 137, 163, 164, 165, 166, 167, 165]), (3, [168, 169, 170, 0, 0, 0, 171, 172, 173, 174, 175, 176, 8, 177, 10, 178]), (14, [179, 180, 181, 181, 182, 181, 0, 183, 184, 185, 186, 187, 0, 188, 0, 9]), (15, [0, 189, 190, 190, 191, 192, 0, 193, 194, 195, 196, 197, 198, 199, 200, 0]), (5, [201, 202, 203, 203, 204, 0, 0, 205, 206, 207, 208, 209, 204, 210, 0, 204]), (3, [168, 169, 170, 0, 0, 0, 211, 172, 173, 174, 212, 176, 12, 177, 14, 213]), (14, [179, 180, 181, 181, 182, 181, 0, 183, 184, 185, 214, 187, 0, 188, 0, 13]), (15, [0, 189, 190, 190, 191, 192, 0, 193, 194, 195, 215, 197, 198, 199, 200, 0]), (5, [201, 202, 203, 203, 216, 0, 0, 205, 206, 207, 217, 209, 216, 210, 0, 216]), (6, [0, 0, 132, 218, 132, 219, 0, 135, 136, 137, 16, 132, 220, 132, 221, 220]), (13, [222, 223, 143, 0, 0, 224, 225, 226, 147, 148, 227, 143, 17, 0, 228, 229]), (1, [230, 0, 0, 231, 18, 232, 230, 230, 230, 230, 0, 233, 230, 234, 235, 230]), (3, [236, 169, 237, 0, 0, 0, 211, 238, 239, 240, 212, 241, 19, 242, 21, 213]), (14, [243, 180, 244, 244, 182, 244, 0, 245, 246, 247, 214, 248, 0, 249, 0, 20]), (15, [0, 189, 250, 250, 191, 251, 0, 252, 253, 254, 215, 255, 256, 257, 258, 0]), (5, [259, 202, 260, 260, 216, 0, 0, 261, 262, 263, 217, 264, 216, 265, 0, 216]), (6, [0, 0, 132, 23, 132, 31, 0, 135, 136, 137, 34, 132, 42, 132, 51, 266]), (4, [267, 268, 269, 269, 0, 0, 0, 270, 271, 272, 273, 274, 24, 275, 27, 30]), (10, [276, 276, 0, 0, 277, 278, 25, 276, 276, 276, 0, 279, 276, 280, 281, 276]), (14, [282, 283, 284, 284, 284, 284, 0, 285, 286, 287, 288, 289, 0, 290, 0, 26]), (15, [0, 291, 292, 292, 292, 293, 0, 294, 295, 296, 297, 298, 299, 300, 301, 0]), (10, [276, 276, 0, 0, 302, 278, 28, 276, 276, 276, 0, 303, 276, 304, 281, 276]), (14, [282, 283, 305, 305, 305, 284, 0, 285, 286, 287, 288, 289, 0, 290, 0, 29]), (15, [0, 291, 292, 292, 292, 293, 0, 294, 295, 296, 297, 298, 299, 300, 301, 0]), (15, [0, 306, 307, 307, 307, 293, 0, 308, 309, 310, 311, 312, 299, 313, 301, 0]), (3, [314, 315, 316, 0, 0, 0, 32, 317, 318, 319, 320, 321, 322, 323, 324, 322])]
private def br_1 : List (Nat × List Nat) := [(14, [325, 283, 326, 326, 326, 326, 0, 327, 328, 329, 288, 330, 0, 331, 0, 33]), (15, [0, 291, 332, 332, 332, 332, 0, 333, 334, 335, 297, 336, 337, 338, 339, 0]), (4, [340, 268, 269, 269, 0, 0, 0, 341, 271, 272, 273, 274, 35, 275, 38, 41]), (1, [342, 0, 0, 163, 343, 344, 36, 342, 342, 342, 0, 345, 342, 346, 347, 342]), (14, [348, 283, 349, 349, 349, 349, 0, 350, 351, 352, 353, 354, 0, 355, 0, 37]), (15, [0, 291, 356, 356, 356, 356, 0, 357, 358, 359, 360, 361, 362, 363, 364, 0]), (1, [342, 0, 0, 163, 365, 344, 39, 342, 342, 342, 0, 366, 342, 367, 347, 342]), (14, [348, 283, 368, 368, 368, 349, 0, 350, 351, 352, 353, 354, 0, 355, 0, 40]), (15, [0, 291, 356, 356, 356, 356, 0, 357, 358, 359, 360, 361, 362, 363, 364, 0]), (15, [0, 306, 307, 307, 307, 369, 0, 308, 309, 310, 311, 312, 362, 313, 364, 0]), (14, [370, 283, 326, 326, 326, 326, 0, 371, 372, 373, 288, 330, 0, 331, 0, 43]), (12, [0, 374, 44, 375, 376, 377, 378, 379, 380, 381, 382, 383, 0, 384, 385, 0]), (5, [386, 387, 388, 388, 389, 0, 0, 390, 391, 392, 393, 394, 45, 395, 0, 48]), (15, [0, 291, 332, 332, 332, 332, 0, 46, 47, 310, 297, 336, 362, 338, 364, 0]), (0, [0, 0, 396, 397, 398, 399, 400, 0, 401, 402, 403, 404, 405, 406, 407, 405]), (7, [408, 0, 409, 410, 411, 412, 413, 0, 0, 414, 415, 416, 408, 417, 418, 408]), (15, [0, 291, 419, 419, 419, 419, 0, 49, 50, 310, 297, 336, 362, 338, 364, 0]), (0, [0, 0, 396, 397, 398, 399, 400, 0, 401, 402, 403, 404, 405, 406, 407, 405]), (7, [408, 0, 409, 410, 411, 412, 413, 0, 0, 414, 415, 416, 408, 417, 418, 408]), (5, [420, 421, 422, 422, 423, 0, 0, 424, 425, 426, 427, 428, 429, 430, 0, 429]), (2, [431, 432, 0, 0, 433, 53, 434, 435, 436, 437, 438, 0, 54, 439, 75, 440]), (3, [441, 442, 443, 0, 0, 0, 444, 441, 441, 441, 445, 441, 441, 441, 446, 447]), (4, [129, 55, 128, 56, 0, 0, 0, 129, 129, 129, 66, 129, 129, 129, 448, 129]), (6, [0, 0, 132, 133, 132, 134, 0, 135, 136, 137, 138, 132, 139, 132, 140, 139]), (6, [0, 0, 132, 57, 132, 162, 0, 135, 136, 137, 58, 132, 165, 132, 167, 165]), (13, [449, 450, 143, 0, 0, 451, 449, 449, 449, 449, 452, 449, 449, 0, 453, 449]), (13, [449, 454, 143, 0, 0, 451, 449, 449, 449, 449, 59, 449, 449, 0, 453, 449]), (10, [154, 154, 0, 0, 60, 455, 154, 154, 154, 154, 0, 154, 154, 154, 456, 154]), (1, [157, 0, 0, 457, 457, 158, 157, 157, 157, 157, 0, 61, 157, 65, 161, 157]), (3, [458, 459, 460, 0, 0, 0, 461, 462, 463, 464, 465, 176, 62, 177, 64, 466]), (14, [467, 468, 469, 469, 182, 469, 0, 470, 471, 472, 473, 187, 0, 188, 0, 63]), (15, [0, 474, 475, 475, 476, 192, 0, 477, 478, 479, 480, 481, 198, 482, 200, 0])]
private def br_2 : List (Nat × List Nat) := [(5, [483, 484, 485, 485, 486, 0, 0, 487, 488, 489, 490, 209, 486, 210, 0, 486]), (11, [491, 492, 493, 0, 494, 495, 491, 491, 491, 491, 496, 0, 491, 0, 497, 491]), (6, [0, 0, 132, 218, 132, 219, 0, 135, 136, 137, 67, 132, 220, 132, 221, 220]), (13, [498, 454, 143, 0, 0, 499, 498, 498, 498, 498, 68, 498, 498, 0, 500, 498]), (1, [230, 0, 0, 457, 501, 232, 230, 230, 230, 230, 0, 69, 230, 74, 235, 230]), (10, [502, 70, 0, 0, 503, 504, 72, 502, 502, 502, 0, 502, 502, 502, 505, 502]), (14, [506, 507, 508, 508, 508, 508, 0, 509, 510, 511, 473, 289, 0, 290, 0, 71]), (15, [0, 512, 513, 513, 513, 251, 0, 514, 515, 516, 512, 512, 256, 512, 258, 0]), (14, [517, 518, 508, 508, 508, 508, 0, 519, 510, 511, 473, 289, 0, 290, 0, 73]), (15, [0, 520, 521, 521, 521, 251, 0, 522, 523, 524, 480, 298, 256, 300, 258, 0]), (11, [525, 492, 493, 0, 526, 527, 525, 525, 525, 525, 496, 0, 525, 0, 528, 525]), (5, [529, 530, 531, 531, 529, 0, 0, 529, 529, 529, 532, 529, 529, 529, 0, 529]), (4, [130, 77, 128, 78, 0, 0, 0, 130, 130, 130, 93, 129, 130, 130, 533, 130]), (6, [0, 0, 132, 133, 132, 134, 0, 135, 136, 137, 138, 132, 139, 132, 140, 139]), (11, [534, 535, 493, 0, 536, 537, 538, 539, 540, 541, 542, 0, 79, 0, 543, 544]), (6, [0, 0, 132, 80, 132, 162, 0, 135, 136, 137, 81, 545, 165, 132, 167, 165]), (13, [546, 450, 143, 0, 0, 547, 546, 546, 546, 546, 452, 449, 546, 0, 548, 546]), (13, [546, 454, 143, 0, 0, 547, 546, 546, 546, 546, 82, 449, 546, 0, 548, 546]), (1, [157, 0, 0, 457, 457, 158, 157, 157, 157, 157, 0, 549, 157, 83, 161, 157]), (10, [155, 155, 0, 0, 84, 550, 155, 155, 155, 155, 0, 154, 155, 155, 551, 155]), (2, [552, 553, 0, 0, 554, 555, 556, 557, 558, 559, 560, 0, 85, 89, 561, 562]), (3, [458, 563, 564, 0, 0, 0, 565, 462, 566, 567, 568, 569, 86, 177, 88, 570]), (14, [467, 571, 572, 572, 182, 572, 0, 470, 573, 574, 575, 576, 0, 188, 0, 87]), (15, [0, 577, 578, 578, 476, 192, 0, 579, 580, 581, 582, 583, 198, 482, 200, 0]), (5, [483, 584, 585, 585, 586, 0, 0, 487, 587, 588, 589, 590, 586, 210, 0, 586]), (3, [458, 563, 564, 0, 0, 0, 565, 462, 566, 567, 568, 569, 90, 177, 92, 570]), (14, [467, 571, 572, 572, 182, 572, 0, 470, 573, 574, 575, 576, 0, 188, 0, 91]), (15, [0, 577, 578, 578, 476, 192, 0, 579, 580, 581, 582, 583, 198, 482, 200, 0]), (5, [483, 584, 585, 585, 586, 0, 0, 487, 587, 588, 589, 590, 586, 210, 0, 586]), (11, [534, 591, 493, 0, 592, 593, 594, 539, 540, 541, 542, 0, 94, 0, 595, 596]), (1, [230, 0, 0, 231, 95, 232, 230, 230, 230, 230, 0, 597, 230, 97, 235, 230]), (6, [0, 0, 132, 218, 132, 219, 0, 135, 136, 137, 96, 598, 220, 132, 221, 220])]
private def br_3 : List (Nat × List Nat) := [(13, [599, 454, 143, 0, 0, 600, 599, 599, 599, 599, 501, 498, 599, 0, 601, 599]), (13, [234, 234, 143, 0, 0, 602, 234, 234, 234, 234, 98, 233, 234, 0, 603, 234]), (6, [0, 0, 132, 452, 604, 219, 0, 135, 136, 137, 99, 598, 220, 132, 221, 220]), (2, [552, 553, 0, 0, 605, 555, 556, 557, 558, 559, 560, 0, 100, 111, 561, 562]), (8, [606, 101, 0, 607, 608, 609, 606, 606, 0, 0, 610, 611, 606, 106, 612, 606]), (10, [613, 102, 0, 0, 614, 615, 104, 613, 613, 613, 0, 502, 613, 613, 616, 613]), (14, [617, 618, 619, 619, 619, 619, 0, 620, 621, 622, 575, 623, 0, 290, 0, 103]), (15, [0, 624, 625, 625, 625, 251, 0, 626, 627, 628, 624, 629, 256, 624, 258, 0]), (14, [517, 630, 619, 619, 619, 619, 0, 519, 621, 622, 575, 623, 0, 290, 0, 105]), (15, [0, 631, 632, 632, 632, 251, 0, 633, 634, 635, 582, 629, 256, 300, 258, 0]), (10, [613, 107, 0, 0, 614, 615, 109, 613, 613, 613, 0, 502, 613, 613, 616, 613]), (14, [617, 618, 619, 619, 619, 619, 0, 620, 621, 622, 575, 623, 0, 290, 0, 108]), (15, [0, 624, 625, 625, 625, 251, 0, 626, 627, 628, 624, 629, 256, 624, 258, 0]), (14, [517, 630, 619, 619, 619, 619, 0, 519, 621, 622, 575, 623, 0, 290, 0, 110]), (15, [0, 631, 632, 632, 632, 251, 0, 633, 634, 635, 582, 629, 256, 300, 258, 0]), (8, [606, 112, 0, 607, 608, 609, 606, 606, 0, 0, 610, 611, 606, 117, 612, 606]), (10, [613, 113, 0, 0, 614, 615, 115, 613, 613, 613, 0, 502, 613, 613, 616, 613]), (14, [617, 618, 619, 619, 619, 619, 0, 620, 621, 622, 575, 623, 0, 290, 0, 114]), (15, [0, 624, 625, 625, 625, 251, 0, 626, 627, 628, 624, 629, 256, 624, 258, 0]), (14, [517, 630, 619, 619, 619, 619, 0, 519, 621, 622, 575, 623, 0, 290, 0, 116]), (15, [0, 631, 632, 632, 632, 251, 0, 633, 634, 635, 582, 629, 256, 300, 258, 0]), (10, [613, 118, 0, 0, 614, 615, 120, 613, 613, 613, 0, 502, 613, 613, 616, 613]), (14, [617, 618, 619, 619, 619, 619, 0, 620, 621, 622, 575, 623, 0, 290, 0, 119]), (15, [0, 624, 625, 625, 625, 251, 0, 626, 627, 628, 624, 629, 256, 624, 258, 0]), (14, [517, 630, 619, 619, 619, 619, 0, 519, 621, 622, 575, 623, 0, 290, 0, 121]), (15, [0, 631, 632, 632, 632, 251, 0, 633, 634, 635, 582, 629, 256, 300, 258, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(126, 37761), (10326, 54185), (94, 54177), (10326, 55209), (126, 54145), (110, 37777), (10260, 55275), (110, 48017), (110, 45969), (110, 54161), (10324, 55211), (10262, 53352), (30, 53344), (10708, 54315), (10580, 54443), (10836, 54443), (10262, 54376), (30, 36928), (30, 53312), (10629, 54394), (10246, 54265), (10244, 55291), (10342, 37785), (10310, 54201), (10628, 54395), (10500, 54523), (10756, 54523), (11268, 54265), (26694, 37785), (43078, 21433), (28, 38851), (28, 55267)]
private def lf_1 : List (Nat × Nat) := [(28, 49091), (28, 47043), (28, 55235), (28, 37827), (28, 54243), (28, 48067), (28, 46019), (28, 54211), (28, 53344), (11348, 54187), (28, 47168), (28, 36928), (28, 45120), (28, 53312), (397, 54386), (14, 54257), (12, 55283), (76, 55219), (396, 54387), (268, 54515), (524, 54515), (1036, 54257), (2060, 55283), (8204, 55283), (32844, 22451), (16813, 37970), (16430, 37841), (16428, 38867), (26676, 38859), (16812, 37971), (16684, 38099), (16940, 38099)]
private def lf_2 : List (Nat × Nat) := [(17452, 37841), (18476, 38867), (24620, 38867), (49198, 5073), (49196, 6099), (59444, 6027), (28, 53280), (49580, 5203), (49452, 5331), (49708, 5331), (50220, 5073), (28, 47104), (28, 36864), (28, 45056), (28, 53248), (429, 37970), (46, 37841), (44, 38867), (16460, 38835), (428, 37971), (300, 38099), (556, 38099), (1068, 37841), (2092, 38867), (8236, 38867), (78, 54193), (1036, 54259), (32846, 21425), (17452, 37843), (50220, 5075), (16462, 37809), (1068, 37843)]
private def lf_3 : List (Nat × Nat) := [(11284, 53352), (1052, 53344), (1052, 36928), (1052, 53312), (10247, 54392), (10246, 55289), (10342, 38809), (10310, 55225), (10374, 54392), (11268, 54257), (26694, 38809), (43078, 22457), (1052, 37827), (11284, 54251), (1052, 54243), (1052, 48067), (1052, 46019), (1052, 54211), (397, 53362), (12, 54259), (396, 53363), (268, 53491), (524, 53491), (2060, 54259), (8204, 54259), (16813, 36946), (16428, 37843), (16812, 36947), (16684, 37075), (16940, 37075), (18476, 37843), (24620, 37843)]
private def lf_4 : List (Nat × Nat) := [(49196, 5075), (1052, 53280), (49580, 4179), (49452, 4307), (49708, 4307), (1052, 47104), (1052, 36864), (1052, 45056), (1052, 53248), (429, 36946), (44, 37843), (428, 36947), (300, 37075), (556, 37075), (2092, 37843), (8236, 37843), (43092, 22443), (10263, 53352), (30, 37825), (28, 37825), (10390, 53352), (10516, 54507), (10772, 54507), (1052, 37825), (2076, 37825), (8220, 37825), (92, 38787), (108, 38803), (92, 55203), (108, 49043), (108, 46995), (92, 55171)]
private def lf_5 : List (Nat × Nat) := [(16829, 37954), (16446, 37825), (16444, 38851), (16828, 37955), (16700, 38083), (16956, 38083), (17468, 37825), (18492, 38851), (24636, 38851), (49214, 5057), (49212, 6083), (92, 53280), (49596, 5187), (49468, 5315), (49724, 5315), (50236, 5057), (51260, 6083), (92, 36864), (57404, 6083), (92, 53248), (108, 55187), (108, 65427), (108, 63379), (16412, 38851), (32798, 5057), (32796, 5057), (43412, 21611), (43284, 21739), (10709, 54826), (33820, 5057), (34844, 5057), (40988, 5057)]
private def lf_6 : List (Nat × Nat) := [(15, 53344), (14, 54241), (12, 54241), (142, 53344), (268, 53344), (524, 53344), (1036, 54241), (2060, 54241), (10356, 38795), (8204, 54241), (10356, 55179), (27061, 37962), (16444, 37825), (27060, 37963), (26932, 38091), (27188, 38091), (18492, 37825), (24636, 37825), (49212, 5057), (59828, 5195), (59700, 5323), (59956, 5323), (51260, 5057), (124, 36864), (57404, 5057), (124, 53248), (10263, 54376), (10390, 54376), (1148, 37763), (1132, 37779), (1116, 54179), (1132, 48019)]
private def lf_7 : List (Nat × Nat) := [(1132, 45971), (1148, 54147), (16829, 36930), (16444, 37827), (16828, 36931), (16700, 37059), (16956, 37059), (17468, 37827), (18492, 37827), (24636, 37827), (49212, 5059), (49596, 4163), (49468, 4291), (49724, 4291), (50236, 5059), (51260, 5059), (126, 36864), (57404, 5059), (126, 53248), (1132, 54163), (1132, 64403), (1132, 62355), (16412, 37827), (94, 53280), (16447, 36928), (16574, 36928), (16700, 36928), (16956, 36928), (10709, 21546), (10326, 20520), (49199, 4176), (94, 20512)]
private def lf_8 : List (Nat × Nat) := [(49215, 4160), (49215, 5056), (49215, 4928), (49215, 4672), (10326, 21544), (49199, 14416), (49199, 12368), (126, 20480), (63, 36928), (62, 37825), (44, 37825), (60, 37825), (190, 36928), (316, 36928), (572, 36928), (1084, 37825), (2108, 37825), (8252, 37825), (10325, 55210), (10326, 53289), (49326, 4177), (94, 53281), (49342, 4161), (49342, 4929), (49342, 4673), (10326, 54313), (49326, 14417), (126, 36865), (49326, 12369), (126, 53249), (126, 36993), (10453, 55082)]
private def lf_9 : List (Nat × Nat) := [(10326, 53417), (49452, 4305), (94, 53409), (49468, 4289), (49468, 4801), (10326, 54441), (49452, 14545), (49452, 12497), (126, 53377), (32828, 5057), (63, 53312), (62, 54209), (44, 54209), (60, 54209), (190, 53312), (316, 53312), (572, 53312), (1084, 54209), (2108, 54209), (26708, 38827), (8252, 54209), (389, 54394), (6, 64505), (86, 64425), (70, 64441), (388, 54395), (260, 54523), (516, 54523), (1028, 64505), (8278, 56233), (32838, 31673), (102, 48009)]
private def lf_10 : List (Nat × Nat) := [(14, 64497), (12, 64497), (78, 64433), (1036, 64497), (102, 64393), (32846, 31665), (110, 64401), (28, 48065), (10246, 53368), (28, 64481), (11268, 53368), (28, 64449), (10246, 54392), (28, 65507), (28, 65475), (11268, 54267), (15, 54384), (14, 65521), (12, 65523), (78, 65457), (142, 54384), (268, 64755), (524, 64755), (1036, 64499), (32846, 32689), (16431, 37968), (16430, 49105), (16428, 49107), (16558, 37968), (16684, 48339), (16940, 48339), (17452, 48083)]
private def lf_11 : List (Nat × Nat) := [(49198, 16337), (49196, 16339), (11268, 53304), (49580, 15443), (49452, 15571), (49708, 15571), (50220, 15315), (51244, 6099), (57388, 6099), (47, 37968), (46, 49105), (44, 49107), (16462, 49073), (174, 37968), (300, 48339), (556, 48339), (1068, 48083), (28, 39873), (2054, 54392), (2052, 63483), (3156, 62379), (28, 56289), (3076, 62459), (28, 56257), (1052, 48065), (1052, 64481), (1052, 64449), (11268, 54259), (126, 49025), (110, 49041), (94, 65441), (126, 65409)]
private def lf_12 : List (Nat × Nat) := [(16829, 48194), (16430, 48081), (16444, 49091), (16828, 48195), (16700, 48323), (16956, 48323), (509, 48130), (49212, 16259), (49596, 15363), (49468, 15491), (509, 48642), (16447, 37952), (16446, 49089), (16574, 37952), (49214, 16321), (49212, 16323), (49596, 15427), (49468, 15555), (49724, 15555), (1052, 39873), (3092, 62443), (1052, 56289), (1052, 56257), (16454, 48057), (46, 48081), (44, 48081), (1068, 48081), (110, 62353), (2437, 54394), (2054, 62457), (2134, 62377), (2150, 45977)]
private def lf_13 : List (Nat × Nat) := [(2118, 62393), (2436, 54395), (2308, 54523), (2564, 54523), (3076, 62457), (18502, 45977), (34886, 29625), (28, 38976), (28, 46017), (28, 62433), (28, 62401), (28, 39875), (28, 63459), (28, 63427), (7, 54392), (6, 63481), (86, 63401), (102, 47001), (70, 63417), (134, 54392), (260, 62715), (516, 62715), (1028, 62459), (16454, 47001), (32838, 30649), (14, 63473), (12, 63475), (78, 63409), (268, 62707), (524, 62707), (1036, 62451), (2060, 63475)]
private def lf_14 : List (Nat × Nat) := [(32846, 30641), (16430, 47057), (16428, 47059), (16684, 46291), (16940, 46291), (17452, 46035), (18476, 47059), (49198, 14289), (49196, 14291), (49580, 13395), (49452, 13523), (49708, 13523), (50220, 13267), (28, 38912), (46, 47057), (44, 47059), (16462, 47025), (300, 46291), (556, 46291), (1068, 46035), (2092, 47059), (2054, 63481), (3092, 62441), (2150, 47001), (2118, 63417), (18502, 47001), (34886, 30649), (1052, 39875), (1052, 38976), (1052, 46017), (1052, 62433), (1052, 62401)]
private def lf_15 : List (Nat × Nat) := [(1052, 62435), (1052, 62403), (11268, 53360), (1044, 62443), (1052, 37313), (11268, 53753), (11268, 53745), (1052, 53729), (10326, 54697), (1052, 39361), (1052, 53697), (126, 46977), (110, 46993), (94, 63393), (126, 63361), (16829, 46146), (16430, 46033), (16444, 47043), (16828, 46147), (16700, 46275), (16956, 46531), (18492, 47043), (509, 46082), (49212, 14211), (49596, 13315), (49468, 13443), (509, 46594), (1052, 38912), (16446, 47041), (49214, 14273), (49212, 14275), (49596, 13379)]
private def lf_16 : List (Nat × Nat) := [(49468, 13507), (49724, 13763)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 122 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 122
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
private theorem cert_0 : check 2 2 (extend g_s1 4 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 3

private def g_s3 : Graph := extend g_s2 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 10 4) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 28) (b := 55267) sub' (by decide)
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 49091) sub' (by decide)
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)
  · exact good_sound (a := 28) (b := 47043) sub' (by decide)
  · exact good_sound (a := 28) (b := 55235) sub' (by decide)
  · exact good_sound (a := 28) (b := 38851) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10629) (b := 54394) sub' (by decide)
  · exact good_sound (a := 10246) (b := 54265) sub' (by decide)
  · exact good_sound (a := 10244) (b := 55291) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10342) (b := 37785) sub' (by decide)
  · exact good_sound (a := 10310) (b := 54201) sub' (by decide)
  · exact good_sound (a := 10628) (b := 54395) sub' (by decide)
  · exact good_sound (a := 10500) (b := 54523) sub' (by decide)
  · exact good_sound (a := 10756) (b := 54523) sub' (by decide)
  · exact good_sound (a := 11268) (b := 54265) sub' (by decide)
  · exact good_sound (a := 10244) (b := 55291) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 26694) (b := 37785) sub' (by decide)
  · exact good_sound (a := 43078) (b := 21433) sub' (by decide)

private def g_s4 : Graph := extend g_s1 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 16 (extend g_s4 6 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 11284) (b := 53352) sub' (by decide)
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 53344) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10708) (b := 54315) sub' (by decide)
  · exact good_sound (a := 10580) (b := 54443) sub' (by decide)
  · exact good_sound (a := 10836) (b := 54443) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_2
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 36928) sub' (by decide)
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 53312) sub' (by decide)
  · exact good_sound (a := 1052) (b := 36928) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 37777) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 10260) (b := 55275) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 110) (b := 37777) sub' (by decide)
  · exact good_sound (a := 110) (b := 37777) sub' (by decide)
  · exact good_sound (a := 110) (b := 37777) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact good_sound (a := 110) (b := 37777) sub' (by decide)
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)
  · exact good_sound (a := 110) (b := 54161) sub' (by decide)
  · exact good_sound (a := 110) (b := 37777) sub' (by decide)

private def g_s5 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 23 (extend g_s5 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 31 (extend g_s5 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 34 (extend g_s5 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 42 (extend g_s5 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 51 (extend g_s5 6 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact sound deg 5 23 _ sub' cert_3
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact sound deg 4 31 _ sub' cert_4
  · exact absurd rfl hne
  · exact good_sound (a := 10708) (b := 54315) sub' (by decide)
  · exact good_sound (a := 10580) (b := 54443) sub' (by decide)
  · exact good_sound (a := 10836) (b := 54443) sub' (by decide)
  · exact sound deg 5 34 _ sub' cert_5
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact sound deg 6 42 _ sub' cert_6
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_7
  · exact good_sound (a := 43092) (b := 22443) sub' (by decide)

private def g_s6 : Graph := extend g_0 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 53 (extend g_s6 2 5) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 55 (extend g_s7 4 1) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 4 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 57 (extend g_s8 6 3) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 59 (extend g_s9 13 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact good_sound (a := 10246) (b := 54392) sub' (by decide)
  · exact good_sound (a := 10244) (b := 55291) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 28) (b := 64481) sub' (by decide)
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact sound deg 6 59 _ sub' cert_11
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 64449) sub' (by decide)
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_10
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 28) (b := 53344) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10708) (b := 54315) sub' (by decide)
  · exact good_sound (a := 10580) (b := 54443) sub' (by decide)
  · exact good_sound (a := 10836) (b := 54443) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 28) (b := 36928) sub' (by decide)
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 28) (b := 53312) sub' (by decide)
  · exact good_sound (a := 28) (b := 36928) sub' (by decide)

private def g_s10 : Graph := extend g_s7 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 67 (extend g_s10 6 10) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 11284) (b := 53352) sub' (by decide)
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 53344) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10708) (b := 54315) sub' (by decide)
  · exact good_sound (a := 10580) (b := 54443) sub' (by decide)
  · exact good_sound (a := 10836) (b := 54443) sub' (by decide)
  · exact sound deg 6 67 _ sub' cert_12
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 36928) sub' (by decide)
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 53312) sub' (by decide)
  · exact good_sound (a := 1052) (b := 36928) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_9
  · exact good_sound (a := 10260) (b := 55275) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact good_sound (a := 110) (b := 64401) sub' (by decide)
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 75 (extend g_s6 2 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 54394) sub' (by decide)
  · exact good_sound (a := 6) (b := 64505) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 86) (b := 64425) sub' (by decide)
  · exact sound deg 2 53 _ sub' cert_8
  · exact good_sound (a := 70) (b := 64441) sub' (by decide)
  · exact good_sound (a := 388) (b := 54395) sub' (by decide)
  · exact good_sound (a := 260) (b := 54523) sub' (by decide)
  · exact good_sound (a := 516) (b := 54523) sub' (by decide)
  · exact good_sound (a := 1028) (b := 64505) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 8278) (b := 56233) sub' (by decide)
  · exact sound deg 2 75 _ sub' cert_13
  · exact good_sound (a := 32838) (b := 31673) sub' (by decide)

private def g_s11 : Graph := extend g_0 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 77 (extend g_s11 4 1) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 4 3

private def g_s13 : Graph := extend g_s12 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 80 (extend g_s13 6 3) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 6 10

private def g_s15 : Graph := extend g_s14 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 83 (extend g_s15 1 13) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 28) (b := 37827) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 11268) (b := 54267) sub' (by decide)
  · exact good_sound (a := 11268) (b := 54267) sub' (by decide)
  · exact good_sound (a := 28) (b := 54243) sub' (by decide)
  · exact good_sound (a := 28) (b := 37827) sub' (by decide)
  · exact good_sound (a := 28) (b := 37827) sub' (by decide)
  · exact good_sound (a := 28) (b := 37827) sub' (by decide)
  · exact good_sound (a := 28) (b := 37827) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 28) (b := 39875) sub' (by decide)
  · exact good_sound (a := 28) (b := 37827) sub' (by decide)
  · exact sound deg 6 83 _ sub' cert_16
  · exact good_sound (a := 28) (b := 54211) sub' (by decide)
  · exact good_sound (a := 28) (b := 37827) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 28) (b := 46017) sub' (by decide)
  · exact good_sound (a := 10246) (b := 54392) sub' (by decide)
  · exact good_sound (a := 10244) (b := 55291) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 28) (b := 62433) sub' (by decide)
  · exact good_sound (a := 28) (b := 46017) sub' (by decide)
  · exact good_sound (a := 28) (b := 46017) sub' (by decide)
  · exact good_sound (a := 28) (b := 46017) sub' (by decide)
  · exact good_sound (a := 28) (b := 46017) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 28) (b := 48065) sub' (by decide)
  · exact good_sound (a := 28) (b := 46017) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 62401) sub' (by decide)
  · exact good_sound (a := 28) (b := 46017) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact sound deg 2 80 _ sub' cert_15
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 28) (b := 53344) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10708) (b := 54315) sub' (by decide)
  · exact good_sound (a := 10580) (b := 54443) sub' (by decide)
  · exact good_sound (a := 10836) (b := 54443) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 28) (b := 38976) sub' (by decide)
  · exact good_sound (a := 28) (b := 36928) sub' (by decide)
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 28) (b := 53312) sub' (by decide)
  · exact good_sound (a := 28) (b := 36928) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 54394) sub' (by decide)
  · exact good_sound (a := 2054) (b := 62457) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 62377) sub' (by decide)
  · exact good_sound (a := 2150) (b := 45977) sub' (by decide)
  · exact good_sound (a := 2118) (b := 62393) sub' (by decide)
  · exact good_sound (a := 2436) (b := 54395) sub' (by decide)
  · exact good_sound (a := 2308) (b := 54523) sub' (by decide)
  · exact good_sound (a := 2564) (b := 54523) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62457) sub' (by decide)
  · exact absurd rfl hne
  · exact node_13 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 18502) (b := 45977) sub' (by decide)
  · exact good_sound (a := 34886) (b := 29625) sub' (by decide)

private def g_s16 : Graph := extend g_s11 4 10

private def g_s17 : Graph := extend g_s16 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 95 (extend g_s17 1 4) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 1 13

private def g_s19 : Graph := extend g_s18 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 99 (extend g_s19 6 10) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 11268) (b := 53368) sub' (by decide)
  · exact good_sound (a := 11268) (b := 53360) sub' (by decide)
  · exact good_sound (a := 1052) (b := 53344) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10708) (b := 54315) sub' (by decide)
  · exact good_sound (a := 10580) (b := 54443) sub' (by decide)
  · exact good_sound (a := 10836) (b := 54443) sub' (by decide)
  · exact sound deg 6 99 _ sub' cert_18
  · exact good_sound (a := 1052) (b := 38976) sub' (by decide)
  · exact good_sound (a := 1052) (b := 36928) sub' (by decide)
  · exact good_sound (a := 10324) (b := 55211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 53312) sub' (by decide)
  · exact good_sound (a := 1052) (b := 36928) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)
  · exact good_sound (a := 10244) (b := 55291) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1052) (b := 62435) sub' (by decide)
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 1052) (b := 48067) sub' (by decide)
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1052) (b := 62403) sub' (by decide)
  · exact good_sound (a := 1052) (b := 46019) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1052) (b := 37827) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 11284) (b := 54251) sub' (by decide)
  · exact sound deg 3 95 _ sub' cert_17
  · exact good_sound (a := 1052) (b := 54243) sub' (by decide)
  · exact good_sound (a := 1052) (b := 37827) sub' (by decide)
  · exact good_sound (a := 1052) (b := 37827) sub' (by decide)
  · exact good_sound (a := 1052) (b := 37827) sub' (by decide)
  · exact good_sound (a := 1052) (b := 37827) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1052) (b := 39875) sub' (by decide)
  · exact good_sound (a := 1052) (b := 37827) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 1052) (b := 54211) sub' (by decide)
  · exact good_sound (a := 1052) (b := 37827) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 54394) sub' (by decide)
  · exact good_sound (a := 2054) (b := 63481) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3092) (b := 62441) sub' (by decide)
  · exact good_sound (a := 2150) (b := 47001) sub' (by decide)
  · exact good_sound (a := 2118) (b := 63417) sub' (by decide)
  · exact good_sound (a := 2436) (b := 54395) sub' (by decide)
  · exact good_sound (a := 2308) (b := 54523) sub' (by decide)
  · exact good_sound (a := 2564) (b := 54523) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62457) sub' (by decide)
  · exact absurd rfl hne
  · exact node_17 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 18502) (b := 47001) sub' (by decide)
  · exact good_sound (a := 34886) (b := 30649) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)
  · exact sound deg 2 77 _ sub' cert_14
  · exact good_sound (a := 10260) (b := 55275) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 110) (b := 48017) sub' (by decide)
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)
  · exact good_sound (a := 110) (b := 62353) sub' (by decide)
  · exact good_sound (a := 110) (b := 45969) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 37761) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10326) (b := 54185) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 94) (b := 54177) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 126) (b := 37761) sub' (by decide)
  · exact good_sound (a := 126) (b := 37761) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10326) (b := 55209) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 126) (b := 37761) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 126) (b := 54145) sub' (by decide)
  · exact good_sound (a := 126) (b := 37761) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30038

theorem PEqualNP.Outside.L_lib_30038 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 13], [0, 15], [3, 4], [6, 12], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30038.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
