import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29946

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [5, 6], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 11 ∧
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
  a.testBit 3 && b.testBit 11 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 187, 1, 188, 164, 0, 189, 190, 173, 191, 192, 174, 176]), (8, [193, 0, 0, 193, 2, 193, 54, 193, 0, 194, 73, 157, 193, 193]), (13, [0, 195, 196, 197, 3, 197, 0, 34, 35, 198, 199, 36, 197, 0]), (11, [200, 201, 202, 4, 203, 0, 0, 204, 205, 206, 207, 0, 208, 209]), (3, [210, 211, 212, 0, 0, 0, 213, 214, 215, 216, 217, 5, 32, 33]), (7, [218, 0, 6, 219, 15, 219, 218, 0, 0, 220, 24, 218, 219, 219]), (9, [221, 221, 0, 0, 222, 7, 221, 221, 221, 0, 223, 221, 10, 12]), (4, [224, 8, 225, 226, 0, 0, 227, 228, 229, 9, 230, 0, 231, 232]), (10, [233, 234, 233, 0, 0, 233, 233, 233, 233, 234, 0, 233, 233, 233]), (10, [235, 235, 235, 0, 0, 235, 235, 235, 235, 234, 0, 235, 235, 235]), (5, [236, 237, 238, 239, 240, 0, 0, 241, 242, 243, 244, 11, 0, 245]), (4, [246, 247, 225, 226, 0, 0, 227, 228, 229, 248, 230, 0, 249, 232]), (12, [250, 251, 252, 253, 253, 253, 0, 254, 255, 256, 257, 13, 0, 0]), (4, [258, 259, 225, 226, 0, 0, 227, 228, 229, 260, 230, 0, 14, 261]), (5, [262, 263, 264, 239, 265, 0, 0, 266, 267, 263, 268, 249, 0, 263]), (9, [221, 221, 0, 0, 269, 16, 221, 221, 221, 0, 270, 221, 19, 21]), (4, [271, 17, 225, 226, 0, 0, 227, 272, 229, 18, 230, 0, 231, 232]), (10, [233, 234, 233, 0, 0, 233, 233, 233, 233, 234, 0, 233, 233, 233]), (10, [235, 235, 235, 0, 0, 235, 235, 235, 235, 234, 0, 235, 235, 235]), (5, [273, 237, 238, 239, 240, 0, 0, 274, 242, 243, 244, 20, 0, 245]), (4, [271, 247, 225, 226, 0, 0, 227, 272, 229, 248, 230, 0, 249, 232]), (12, [275, 251, 252, 253, 253, 253, 0, 276, 255, 256, 257, 22, 0, 0]), (4, [271, 259, 225, 226, 0, 0, 227, 272, 229, 260, 230, 0, 23, 261]), (5, [277, 263, 264, 239, 265, 0, 0, 278, 267, 263, 268, 249, 0, 263]), (2, [279, 279, 0, 0, 280, 25, 279, 279, 279, 279, 0, 279, 27, 29]), (4, [281, 282, 26, 283, 0, 0, 284, 285, 286, 287, 288, 0, 289, 290]), (9, [225, 225, 0, 0, 291, 225, 225, 225, 225, 0, 270, 225, 225, 225]), (5, [292, 293, 294, 239, 295, 0, 0, 296, 297, 298, 299, 28, 0, 300]), (4, [246, 247, 301, 283, 0, 0, 284, 285, 286, 287, 288, 0, 249, 290]), (12, [302, 303, 304, 305, 305, 305, 0, 306, 307, 308, 309, 30, 0, 0]), (4, [258, 259, 310, 283, 0, 0, 284, 285, 286, 287, 288, 0, 31, 261]), (5, [311, 312, 313, 239, 314, 0, 0, 315, 316, 317, 318, 249, 0, 313])]
private def br_1 : List (Nat × List Nat) := [(5, [319, 237, 320, 321, 322, 0, 0, 323, 324, 243, 325, 326, 0, 327]), (12, [328, 251, 329, 330, 331, 330, 0, 332, 333, 256, 334, 335, 0, 0]), (0, [0, 0, 336, 337, 338, 337, 339, 0, 340, 341, 342, 339, 337, 337]), (7, [343, 0, 344, 219, 345, 219, 343, 0, 0, 220, 346, 343, 219, 219]), (11, [200, 201, 202, 37, 203, 0, 0, 204, 205, 206, 207, 0, 347, 348]), (4, [349, 350, 351, 352, 0, 0, 353, 354, 355, 356, 357, 0, 38, 46]), (3, [358, 211, 212, 0, 0, 0, 213, 359, 360, 216, 217, 39, 44, 45]), (5, [40, 361, 362, 239, 41, 0, 0, 42, 43, 363, 364, 249, 0, 365]), (9, [366, 367, 0, 0, 368, 366, 367, 366, 366, 0, 369, 367, 370, 371]), (9, [372, 372, 0, 0, 269, 373, 372, 372, 372, 0, 270, 372, 240, 265]), (0, [0, 0, 374, 337, 375, 337, 376, 0, 377, 341, 378, 376, 379, 380]), (7, [381, 0, 382, 219, 383, 219, 381, 0, 0, 220, 384, 381, 385, 386]), (5, [319, 361, 362, 239, 322, 0, 0, 323, 324, 363, 364, 249, 0, 365]), (5, [387, 361, 362, 239, 388, 0, 0, 389, 390, 363, 364, 249, 0, 365]), (3, [358, 211, 212, 0, 0, 0, 213, 359, 360, 216, 217, 47, 52, 53]), (9, [48, 391, 0, 0, 269, 392, 391, 49, 50, 0, 270, 391, 392, 51]), (12, [393, 393, 394, 395, 395, 395, 0, 396, 397, 393, 398, 399, 0, 0]), (12, [393, 400, 394, 395, 395, 395, 0, 400, 397, 400, 398, 399, 0, 0]), (12, [393, 401, 394, 395, 395, 395, 0, 400, 401, 401, 398, 399, 0, 0]), (12, [402, 403, 252, 253, 253, 253, 0, 404, 255, 405, 257, 399, 0, 0]), (5, [327, 406, 407, 408, 327, 0, 0, 327, 327, 409, 410, 411, 0, 327]), (12, [328, 403, 412, 413, 331, 399, 0, 332, 333, 405, 414, 399, 0, 0]), (11, [200, 201, 202, 55, 203, 0, 0, 204, 205, 206, 207, 0, 208, 209]), (13, [0, 415, 416, 417, 417, 417, 0, 56, 57, 418, 419, 58, 417, 0]), (0, [0, 0, 336, 337, 338, 337, 420, 0, 421, 341, 342, 420, 337, 337]), (7, [422, 0, 344, 219, 345, 219, 422, 0, 0, 220, 346, 422, 219, 219]), (4, [349, 423, 424, 425, 0, 0, 353, 426, 427, 428, 429, 0, 59, 66]), (3, [358, 430, 431, 0, 0, 0, 213, 359, 360, 216, 432, 60, 64, 65]), (5, [61, 433, 434, 239, 435, 0, 0, 62, 63, 436, 437, 249, 0, 365]), (9, [366, 438, 0, 0, 368, 366, 438, 366, 366, 0, 369, 438, 439, 440]), (0, [0, 0, 374, 337, 375, 337, 441, 0, 442, 341, 378, 441, 443, 444]), (7, [445, 0, 382, 219, 383, 219, 445, 0, 0, 220, 384, 445, 446, 447])]
private def br_2 : List (Nat × List Nat) := [(5, [319, 433, 434, 239, 435, 0, 0, 323, 324, 436, 437, 249, 0, 365]), (5, [387, 433, 434, 239, 435, 0, 0, 389, 390, 436, 437, 249, 0, 365]), (3, [358, 430, 431, 0, 0, 0, 213, 359, 360, 216, 432, 67, 71, 72]), (12, [68, 448, 449, 450, 450, 450, 0, 69, 70, 451, 452, 399, 0, 0]), (9, [393, 453, 0, 0, 454, 393, 453, 393, 393, 0, 455, 453, 393, 456]), (0, [0, 0, 457, 337, 458, 337, 459, 0, 460, 341, 461, 459, 337, 462]), (7, [463, 0, 464, 219, 465, 219, 463, 0, 0, 220, 466, 463, 219, 467]), (5, [327, 433, 434, 408, 435, 0, 0, 327, 327, 436, 437, 411, 0, 327]), (12, [328, 448, 449, 450, 450, 450, 0, 332, 333, 451, 452, 399, 0, 0]), (7, [219, 0, 74, 219, 98, 219, 122, 0, 0, 220, 132, 151, 219, 219]), (11, [200, 201, 202, 75, 203, 0, 0, 204, 205, 206, 207, 0, 208, 209]), (9, [76, 468, 0, 0, 222, 80, 468, 84, 469, 0, 223, 468, 93, 95]), (13, [0, 470, 471, 221, 221, 221, 0, 472, 473, 198, 474, 77, 221, 0]), (4, [349, 350, 225, 226, 0, 0, 227, 228, 475, 356, 230, 0, 78, 79]), (5, [366, 366, 476, 239, 372, 0, 0, 477, 478, 366, 479, 249, 0, 263]), (12, [393, 393, 394, 395, 395, 395, 0, 480, 481, 393, 398, 399, 0, 0]), (3, [482, 483, 484, 0, 0, 0, 213, 485, 486, 216, 487, 81, 488, 489]), (4, [224, 82, 225, 226, 0, 0, 227, 228, 475, 83, 230, 0, 490, 491]), (2, [282, 492, 0, 0, 493, 282, 282, 282, 282, 492, 0, 282, 282, 282]), (2, [287, 287, 0, 0, 493, 287, 287, 287, 287, 492, 0, 287, 287, 287]), (0, [0, 0, 494, 495, 495, 495, 85, 0, 496, 341, 497, 89, 495, 495]), (13, [0, 498, 471, 221, 221, 221, 0, 499, 473, 500, 474, 86, 221, 0]), (4, [501, 502, 225, 226, 0, 0, 227, 503, 475, 504, 230, 0, 87, 88]), (5, [366, 505, 476, 239, 372, 0, 0, 506, 478, 507, 479, 249, 0, 263]), (12, [393, 508, 394, 395, 395, 395, 0, 509, 481, 510, 398, 399, 0, 0]), (13, [0, 498, 471, 221, 221, 221, 0, 499, 473, 500, 474, 90, 221, 0]), (4, [349, 502, 225, 226, 0, 0, 227, 503, 475, 504, 230, 0, 91, 92]), (5, [366, 505, 476, 239, 372, 0, 0, 506, 478, 507, 479, 249, 0, 263]), (12, [393, 508, 394, 395, 395, 395, 0, 509, 481, 510, 398, 399, 0, 0]), (5, [236, 511, 238, 239, 240, 0, 0, 241, 512, 243, 244, 94, 0, 513]), (4, [246, 247, 225, 226, 0, 0, 227, 228, 475, 248, 230, 0, 249, 411]), (12, [250, 514, 252, 253, 253, 253, 0, 254, 515, 256, 257, 96, 0, 0])]
private def br_3 : List (Nat × List Nat) := [(4, [258, 259, 225, 226, 0, 0, 227, 228, 475, 260, 230, 0, 97, 399]), (5, [262, 263, 264, 239, 265, 0, 0, 266, 516, 263, 268, 249, 0, 263]), (11, [200, 201, 202, 99, 203, 0, 0, 204, 205, 206, 207, 0, 208, 209]), (13, [0, 470, 517, 197, 100, 197, 0, 109, 345, 198, 518, 110, 197, 0]), (2, [279, 279, 0, 0, 493, 101, 279, 279, 279, 279, 0, 279, 104, 106]), (3, [210, 483, 519, 0, 0, 0, 213, 214, 520, 216, 521, 102, 522, 523]), (4, [524, 282, 103, 283, 0, 0, 284, 525, 526, 287, 288, 0, 289, 290]), (9, [225, 225, 0, 0, 269, 225, 225, 225, 225, 0, 270, 225, 225, 225]), (5, [527, 293, 294, 239, 295, 0, 0, 528, 529, 298, 299, 105, 0, 300]), (4, [524, 247, 301, 283, 0, 0, 284, 525, 530, 287, 288, 0, 249, 290]), (12, [531, 303, 304, 305, 305, 305, 0, 532, 533, 308, 309, 107, 0, 0]), (4, [524, 259, 310, 283, 0, 0, 284, 525, 534, 287, 288, 0, 108, 261]), (5, [535, 312, 313, 239, 314, 0, 0, 536, 537, 317, 318, 249, 0, 313]), (0, [0, 0, 336, 337, 338, 337, 538, 0, 539, 341, 342, 538, 337, 337]), (4, [540, 350, 351, 352, 0, 0, 353, 541, 427, 356, 357, 0, 111, 118]), (3, [358, 483, 519, 0, 0, 0, 213, 359, 520, 216, 542, 112, 116, 117]), (5, [113, 543, 544, 239, 114, 0, 0, 115, 383, 363, 545, 249, 0, 365]), (2, [546, 547, 0, 0, 548, 546, 547, 546, 549, 547, 0, 547, 527, 535]), (2, [550, 550, 0, 0, 493, 551, 550, 550, 550, 550, 0, 550, 295, 314]), (0, [0, 0, 374, 337, 375, 337, 552, 0, 553, 341, 378, 552, 554, 555]), (5, [319, 543, 544, 239, 322, 0, 0, 323, 383, 363, 545, 249, 0, 365]), (5, [387, 543, 544, 239, 388, 0, 0, 389, 383, 363, 545, 249, 0, 365]), (2, [119, 556, 0, 0, 493, 557, 556, 120, 558, 556, 0, 556, 557, 121]), (12, [559, 560, 559, 561, 561, 561, 0, 562, 563, 564, 565, 399, 0, 0]), (12, [559, 560, 566, 561, 561, 561, 0, 566, 563, 564, 565, 399, 0, 0]), (12, [531, 303, 567, 305, 305, 305, 0, 532, 533, 308, 309, 399, 0, 0]), (11, [200, 201, 202, 123, 203, 0, 0, 204, 205, 206, 207, 0, 208, 209]), (13, [0, 568, 569, 218, 218, 218, 0, 124, 422, 570, 571, 125, 218, 0]), (0, [0, 0, 336, 337, 338, 337, 420, 0, 539, 341, 342, 420, 337, 337]), (4, [349, 572, 573, 574, 0, 0, 353, 575, 576, 577, 578, 0, 126, 129]), (5, [127, 579, 580, 239, 581, 0, 0, 128, 445, 582, 583, 249, 0, 365]), (2, [546, 584, 0, 0, 548, 546, 584, 546, 546, 584, 0, 584, 585, 586])]
private def br_4 : List (Nat × List Nat) := [(0, [0, 0, 374, 337, 375, 337, 441, 0, 553, 341, 378, 441, 443, 444]), (12, [130, 587, 588, 589, 589, 589, 0, 131, 463, 590, 591, 399, 0, 0]), (2, [559, 592, 0, 0, 593, 559, 592, 559, 559, 592, 0, 592, 559, 594]), (0, [0, 0, 457, 337, 458, 337, 459, 0, 595, 341, 461, 459, 337, 462]), (11, [200, 201, 202, 133, 203, 0, 0, 204, 205, 206, 207, 0, 208, 209]), (2, [134, 596, 0, 0, 280, 138, 596, 141, 597, 596, 0, 596, 146, 148]), (13, [0, 598, 517, 279, 279, 279, 0, 599, 600, 601, 602, 135, 279, 0]), (4, [349, 350, 351, 283, 0, 0, 284, 603, 427, 287, 288, 0, 136, 137]), (5, [546, 604, 546, 239, 550, 0, 0, 605, 606, 607, 608, 249, 0, 313]), (12, [559, 560, 559, 561, 561, 561, 0, 609, 563, 564, 565, 399, 0, 0]), (3, [610, 483, 519, 0, 0, 0, 213, 611, 612, 216, 613, 139, 614, 615]), (4, [616, 282, 140, 283, 0, 0, 284, 603, 526, 287, 288, 0, 617, 618]), (9, [225, 225, 0, 0, 291, 225, 225, 225, 225, 0, 270, 225, 225, 225]), (13, [0, 598, 517, 279, 279, 279, 0, 142, 600, 601, 602, 143, 279, 0]), (0, [0, 0, 336, 619, 619, 619, 620, 0, 621, 622, 623, 620, 619, 619]), (4, [349, 350, 351, 283, 0, 0, 284, 624, 427, 287, 288, 0, 144, 145]), (5, [546, 604, 625, 239, 550, 0, 0, 625, 606, 607, 608, 249, 0, 313]), (12, [559, 560, 566, 561, 561, 561, 0, 566, 563, 564, 565, 399, 0, 0]), (5, [626, 293, 294, 239, 295, 0, 0, 627, 529, 298, 299, 147, 0, 628]), (4, [246, 247, 301, 283, 0, 0, 284, 603, 530, 287, 288, 0, 249, 411]), (12, [629, 303, 304, 305, 305, 305, 0, 630, 533, 308, 309, 149, 0, 0]), (4, [258, 259, 310, 283, 0, 0, 284, 603, 534, 287, 288, 0, 150, 399]), (5, [631, 312, 313, 239, 314, 0, 0, 632, 537, 317, 318, 249, 0, 313]), (11, [633, 201, 202, 152, 203, 0, 0, 634, 205, 206, 207, 0, 635, 636]), (13, [0, 568, 569, 218, 218, 218, 0, 153, 422, 570, 571, 154, 218, 0]), (0, [0, 0, 336, 337, 338, 337, 420, 0, 539, 341, 342, 420, 337, 337]), (4, [349, 572, 573, 574, 0, 0, 637, 426, 576, 577, 578, 0, 155, 156]), (5, [638, 579, 580, 239, 581, 0, 0, 639, 445, 582, 583, 249, 0, 640]), (12, [641, 587, 588, 589, 589, 589, 0, 642, 463, 590, 591, 399, 0, 0]), (11, [643, 201, 202, 158, 203, 0, 0, 644, 645, 206, 207, 0, 646, 647]), (13, [0, 415, 416, 417, 417, 417, 0, 159, 160, 418, 419, 161, 417, 0]), (0, [0, 0, 336, 337, 338, 337, 420, 0, 421, 341, 342, 420, 337, 337])]
private def br_5 : List (Nat × List Nat) := [(7, [422, 0, 344, 219, 345, 219, 422, 0, 0, 220, 346, 422, 219, 219]), (4, [349, 423, 424, 425, 0, 0, 648, 426, 427, 428, 429, 0, 162, 163]), (5, [649, 433, 434, 239, 435, 0, 0, 650, 651, 436, 437, 249, 0, 652]), (12, [653, 448, 449, 450, 450, 450, 0, 654, 655, 451, 452, 399, 0, 0]), (3, [656, 657, 658, 0, 0, 0, 659, 660, 661, 216, 662, 165, 663, 664]), (4, [665, 666, 667, 668, 0, 0, 166, 669, 670, 671, 672, 0, 673, 674]), (11, [200, 201, 202, 167, 203, 0, 0, 204, 205, 206, 207, 0, 208, 209]), (8, [675, 0, 0, 193, 168, 675, 169, 675, 0, 194, 172, 675, 675, 675]), (10, [676, 677, 677, 0, 0, 676, 677, 676, 676, 677, 0, 677, 676, 676]), (13, [0, 415, 416, 417, 417, 417, 0, 170, 171, 418, 419, 678, 417, 0]), (0, [0, 0, 336, 337, 338, 679, 420, 0, 421, 341, 342, 420, 679, 679]), (7, [422, 0, 344, 219, 345, 680, 422, 0, 0, 220, 346, 422, 680, 680]), (2, [681, 492, 0, 0, 493, 681, 492, 681, 681, 492, 0, 492, 681, 681]), (1, [682, 0, 0, 682, 683, 682, 684, 685, 686, 0, 687, 684, 682, 682]), (5, [688, 689, 690, 239, 691, 0, 0, 692, 693, 694, 695, 175, 0, 696]), (4, [665, 666, 667, 668, 0, 0, 249, 669, 670, 671, 672, 0, 249, 674]), (11, [697, 698, 699, 177, 700, 0, 0, 701, 702, 703, 704, 0, 705, 706]), (12, [707, 708, 709, 710, 710, 710, 0, 711, 712, 713, 714, 178, 0, 0]), (4, [665, 666, 667, 668, 0, 0, 399, 669, 670, 671, 672, 0, 179, 399]), (5, [715, 716, 717, 239, 718, 0, 0, 719, 720, 721, 722, 723, 0, 180]), (3, [656, 657, 658, 0, 0, 0, 335, 660, 661, 216, 662, 181, 724, 335]), (8, [725, 0, 0, 193, 182, 725, 183, 725, 0, 194, 186, 725, 193, 725]), (10, [726, 677, 677, 0, 0, 726, 677, 726, 726, 677, 0, 677, 727, 726]), (13, [0, 415, 416, 728, 728, 728, 0, 184, 185, 418, 419, 729, 417, 0]), (0, [0, 0, 336, 337, 338, 730, 420, 0, 421, 341, 342, 420, 731, 730]), (7, [422, 0, 344, 219, 345, 732, 422, 0, 0, 220, 346, 422, 733, 732]), (2, [734, 492, 0, 0, 493, 734, 492, 734, 734, 492, 0, 492, 735, 734])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(12843, 3156), (12335, 2128), (12843, 3540), (12843, 3412), (12335, 3152), (12351, 2112), (12713, 3670), (13225, 3158), (12334, 2513), (12332, 2513), (12328, 4055), (12840, 3543), (13352, 2513), (104, 3991), (104, 3606), (104, 3092), (104, 2064), (104, 3990), (104, 3862), (104, 3604), (104, 3088), (104, 16279), (104, 12183), (15, 14384), (14, 14833), (12, 14833), (72, 16311), (142, 14384), (268, 14384), (520, 15863), (1032, 14833), (12344, 2241)]
private def lf_1 : List (Nat × Nat) := [(12457, 3670), (12969, 3158), (12344, 3011), (12461, 2642), (12461, 3666), (157, 14946), (28, 15331), (24, 15331), (88, 15267), (156, 14947), (280, 15075), (1048, 15331), (12312, 3043), (8216, 7139), (538, 15845), (12344, 4039), (536, 15847), (189, 14914), (46, 2513), (60, 15299), (40, 16343), (56, 15299), (188, 14915), (312, 15043), (552, 3543), (1080, 15299), (8248, 7107), (31, 2080), (30, 2080), (536, 2080), (4184, 2080), (4285, 10818)]
private def lf_2 : List (Nat × Nat) := [(4142, 2513), (4156, 11203), (4152, 11203), (4284, 10819), (4408, 10947), (4648, 3543), (5176, 11203), (31, 6176), (30, 6176), (536, 6176), (8216, 6176), (189, 10818), (4184, 11171), (60, 11203), (56, 11203), (188, 10819), (312, 10947), (1080, 11203), (12717, 2642), (12717, 3666), (153, 14946), (152, 14947), (185, 14914), (184, 14915), (4281, 10818), (4280, 10819), (185, 10818), (184, 10819), (12344, 3015), (13481, 2646), (409, 14950), (538, 14821)]
private def lf_3 : List (Nat × Nat) := [(24, 15335), (88, 15271), (408, 14951), (280, 15079), (536, 14823), (1048, 15335), (12312, 3047), (8216, 7143), (13481, 2642), (441, 14918), (570, 14789), (44, 3537), (56, 15303), (440, 14919), (312, 15047), (568, 14791), (1080, 15303), (8248, 7111), (28, 2080), (4537, 10822), (4666, 10693), (4140, 3537), (4152, 11207), (4536, 10823), (4408, 10951), (4664, 10695), (5176, 11207), (28, 6176), (441, 10822), (570, 10693), (4184, 11175), (56, 11207)]
private def lf_4 : List (Nat × Nat) := [(440, 10823), (312, 10951), (568, 10695), (1080, 11207), (4168, 4023), (44, 2513), (40, 4055), (4168, 2096), (4168, 4022), (4168, 3894), (1064, 2513), (4168, 2080), (4168, 12215), (8264, 8119), (4140, 2513), (4136, 4055), (8264, 6192), (8264, 8118), (8264, 7990), (5160, 2513), (8264, 6176), (12970, 3157), (12329, 3670), (12462, 2129), (12728, 2113), (12462, 2385), (12841, 3158), (12462, 3153), (12600, 2241), (13098, 3285), (12588, 2257), (12588, 3281)]
private def lf_5 : List (Nat × Nat) := [(120, 14336), (120, 10240), (31, 14368), (30, 14368), (28, 14368), (24, 14368), (88, 14368), (408, 14368), (280, 14368), (536, 14368), (1048, 14368), (15, 14368), (142, 14368), (268, 14368), (46, 14801), (44, 14801), (552, 15831), (1064, 14801), (4184, 10272), (4184, 2979), (441, 2626), (429, 14930), (429, 15954), (441, 14914), (441, 10818), (56, 3011), (12697, 2658), (682, 15445), (174, 14417), (440, 2113), (174, 14673), (174, 15441)]
private def lf_6 : List (Nat × Nat) := [(440, 14401), (440, 10305), (312, 2241), (810, 15573), (300, 14545), (300, 15569), (312, 14529), (312, 10433), (8264, 4023), (8264, 2096), (8264, 4022), (8264, 3894), (12729, 2626), (8601, 6754), (8280, 7075), (4156, 3011), (4152, 3011), (4536, 2627), (4408, 2755), (5176, 3011), (8280, 6176), (8280, 7074), (8280, 6946), (4537, 10818), (4142, 10705), (4536, 10819), (4648, 11735), (46, 10705), (44, 10705), (40, 12247), (552, 11735), (1064, 10705)]
private def lf_7 : List (Nat × Nat) := [(8280, 2080), (4140, 10705), (4136, 12247), (5160, 10705), (12350, 2497), (12348, 2497), (12344, 2497), (12856, 2497), (13368, 2497), (12478, 2113), (12478, 2369), (12604, 2241), (30, 14817), (28, 14817), (24, 14817), (158, 14368), (284, 14368), (536, 14817), (1048, 14817), (14, 14817), (12, 14817), (1032, 14817), (62, 2497), (60, 2497), (56, 2497), (568, 2497), (1080, 2497), (445, 2626), (445, 14914), (445, 10818), (190, 2113), (190, 2369)]
private def lf_8 : List (Nat × Nat) := [(190, 14401), (190, 10305), (316, 2241), (316, 14529), (316, 10433), (4158, 2497), (4156, 2497), (4152, 2497), (4664, 2497), (5176, 2497), (4541, 2626), (4525, 10834), (4525, 11858), (4541, 10818), (4778, 11349), (4270, 10321), (4286, 2113), (4286, 2369), (4270, 11345), (4286, 10305), (4412, 2241), (4906, 11477), (4396, 10449), (4396, 11473), (4412, 10433), (12477, 2626), (12477, 2882), (12334, 3537), (12348, 3011), (12476, 2627), (12604, 2755), (13368, 3011)]
private def lf_9 : List (Nat × Nat) := [(284, 15075), (60, 3011), (188, 2627), (316, 2755), (1080, 3011), (4284, 2627), (4412, 2755), (141, 14946), (14, 15857), (12, 16371), (140, 14947), (268, 15075), (1032, 15331), (12429, 2658), (8333, 6754), (12445, 2658), (8349, 6754), (13753, 2630), (13737, 2646), (12349, 3010), (12345, 3010), (12605, 2754), (13369, 3010), (12350, 2113), (12476, 2113), (12856, 2113), (89, 14368), (30, 14433), (156, 14433), (536, 14433), (62, 2113), (188, 2113)]
private def lf_10 : List (Nat × Nat) := [(568, 2113), (4158, 2113), (4284, 2113), (4664, 2113), (46, 3537), (316, 15043), (8381, 6722), (4142, 3537), (4412, 10947), (316, 10947), (12332, 3537), (13352, 2257), (12, 15857), (268, 14577), (1032, 15351), (13705, 2662), (9609, 6758), (153, 14950), (152, 14951), (1304, 15079), (185, 14918), (184, 14919), (1336, 15047), (284, 2080), (4281, 10822), (4280, 10823), (5432, 10951), (284, 6176), (185, 10822), (184, 10823), (1336, 10951), (12472, 2113)]
private def lf_11 : List (Nat × Nat) := [(12462, 3409), (153, 14368), (152, 14368), (1032, 14577), (46, 15825), (44, 15825), (1064, 14545), (4184, 2983), (185, 2630), (1449, 14934), (185, 2886), (56, 3015), (12441, 2662), (184, 2113), (174, 15697), (184, 14401), (184, 10305), (12473, 2630), (8345, 6758), (12473, 2886), (8280, 7079), (4666, 2501), (4152, 3015), (4280, 2631), (5432, 2759), (4664, 2503), (5176, 3015), (8280, 7078), (4140, 11729), (12350, 2241), (12348, 2241), (12856, 2241)]
private def lf_12 : List (Nat × Nat) := [(13368, 2241), (30, 14561), (28, 14561), (24, 14561), (216, 14368), (284, 14561), (536, 14561), (1048, 14561), (62, 2241), (60, 2241), (56, 2241), (568, 2241), (1080, 2241), (1465, 2630), (1465, 14918), (1465, 10822), (4158, 2241), (4156, 2241), (4152, 2241), (4664, 2241), (5176, 2241), (5561, 2630), (5545, 10838), (5561, 10822), (4270, 11601), (13497, 2630), (13497, 2886), (12858, 2501), (13496, 2631), (13624, 2759), (12856, 2503), (13368, 3015)]
private def lf_13 : List (Nat × Nat) := [(1176, 14951), (570, 2501), (1208, 2631), (1336, 2759), (568, 2503), (1080, 3015), (5304, 2631), (1161, 14950), (1160, 14951), (268, 15601), (1032, 15335), (13449, 2662), (9353, 6758), (1177, 14950), (13465, 2662), (9369, 6758), (12345, 3014), (13496, 2113), (13625, 2758), (12857, 2502), (13369, 3014), (1176, 14368), (4184, 2982), (1209, 14918), (1208, 14919), (9401, 6726), (5305, 10822), (5304, 10823), (1209, 10822), (1208, 10823), (120, 2177), (120, 2176)]
private def lf_14 : List (Nat × Nat) := [(120, 14465), (120, 10369), (88, 14497), (4184, 2209), (4184, 2208), (4184, 10401), (8280, 6305), (8280, 6304), (120, 2433), (120, 2432), (120, 2304), (120, 14721), (120, 10625), (88, 14753), (4184, 2465), (4184, 2464), (4184, 2336), (4184, 10657), (8280, 6561), (8280, 6560), (8280, 6432), (15, 14432), (14, 14432), (12, 14432), (586, 15797), (142, 14432), (268, 14432), (1032, 14432), (12303, 2144), (8207, 6240), (31, 14432), (30, 14432)]
private def lf_15 : List (Nat × Nat) := [(28, 14432), (24, 14432), (158, 14432), (284, 14432), (536, 14432), (1048, 14432), (12319, 2144), (8223, 6240), (94, 14753), (602, 15781), (12729, 3654), (95, 14368), (94, 14369), (94, 14497), (602, 14757), (12331, 3668), (12717, 2130), (12733, 2114), (12459, 3668), (12587, 3668), (12717, 3154), (63, 14400), (62, 14400), (60, 14400), (56, 14400), (190, 14400), (316, 14400), (568, 14400), (1080, 14400), (8255, 6208), (8296, 3991), (8296, 3606)]
private def lf_16 : List (Nat × Nat) := [(8296, 3092), (8296, 2064), (8296, 3990), (8296, 3862), (8296, 3604), (8296, 3088), (618, 15765), (618, 11669), (4159, 10304), (4158, 10304), (4156, 10304), (4152, 10304), (4286, 10304), (4412, 10304), (4664, 10304), (5176, 10304), (63, 10304), (62, 10304), (60, 10304), (56, 10304), (190, 10304), (316, 10304), (568, 10304), (1080, 10304), (12376, 2080), (4682, 11701), (4190, 10657), (4698, 11685), (8633, 7750), (8248, 2497), (4191, 10272), (4190, 10273)]
private def lf_17 : List (Nat × Nat) := [(8382, 6209), (4190, 10401), (8508, 6337), (4698, 10661), (9657, 6726)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 187 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 187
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

private def g_s1 : Graph := extend g_0 6 3

private def g_s2 : Graph := extend g_s1 8 4

private def g_s3 : Graph := extend g_s2 13 4

private def g_s4 : Graph := extend g_s3 11 3

private def g_s5 : Graph := extend g_s4 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 6 (extend g_s5 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 15 (extend g_s5 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 24 (extend g_s5 7 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12344) (b := 2241) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 6 _ sub' cert_0
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)
  · exact sound deg 5 15 _ sub' cert_1
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)
  · exact good_sound (a := 12344) (b := 2241) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12969) (b := 3158) sub' (by decide)
  · exact sound deg 5 24 _ sub' cert_2
  · exact good_sound (a := 12344) (b := 2241) sub' (by decide)
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 32 (extend g_s4 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 33 (extend g_s4 3 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact good_sound (a := 14) (b := 14833) sub' (by decide)
  · exact good_sound (a := 12) (b := 14833) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 72) (b := 16311) sub' (by decide)
  · exact good_sound (a := 142) (b := 14384) sub' (by decide)
  · exact good_sound (a := 268) (b := 14384) sub' (by decide)
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact good_sound (a := 1032) (b := 14833) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 2 32 _ sub' cert_3
  · exact sound deg 2 33 _ sub' cert_4

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 104) (b := 3991) sub' (by decide)
  · exact good_sound (a := 104) (b := 3606) sub' (by decide)
  · exact good_sound (a := 104) (b := 3092) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 104) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 104) (b := 3990) sub' (by decide)
  · exact good_sound (a := 104) (b := 3862) sub' (by decide)
  · exact good_sound (a := 104) (b := 3604) sub' (by decide)
  · exact good_sound (a := 104) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 104) (b := 16279) sub' (by decide)
  · exact good_sound (a := 104) (b := 12183) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 34 (extend g_s2 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 35 (extend g_s2 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 36 (extend g_s2 13 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12334) (b := 2513) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2513) sub' (by decide)
  · exact good_sound (a := 12328) (b := 4055) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 12328) (b := 4055) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 34 _ sub' cert_5
  · exact sound deg 2 35 _ sub' cert_6
  · exact good_sound (a := 12840) (b := 3543) sub' (by decide)
  · exact good_sound (a := 13352) (b := 2513) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_7
  · exact good_sound (a := 12328) (b := 4055) sub' (by decide)
  · exact absurd rfl hne

private def g_s6 : Graph := extend g_s1 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 55 (extend g_s6 11 3) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 104) (b := 3991) sub' (by decide)
  · exact good_sound (a := 104) (b := 3606) sub' (by decide)
  · exact good_sound (a := 104) (b := 3092) sub' (by decide)
  · exact sound deg 6 55 _ sub' cert_8
  · exact good_sound (a := 104) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 104) (b := 3990) sub' (by decide)
  · exact good_sound (a := 104) (b := 3862) sub' (by decide)
  · exact good_sound (a := 104) (b := 3604) sub' (by decide)
  · exact good_sound (a := 104) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 104) (b := 16279) sub' (by decide)
  · exact good_sound (a := 104) (b := 12183) sub' (by decide)

private def g_s7 : Graph := extend g_s1 8 10

private def g_s8 : Graph := extend g_s7 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 75 (extend g_s8 11 3) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 104) (b := 3991) sub' (by decide)
  · exact good_sound (a := 104) (b := 3606) sub' (by decide)
  · exact good_sound (a := 104) (b := 3092) sub' (by decide)
  · exact sound deg 6 75 _ sub' cert_9
  · exact good_sound (a := 104) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 104) (b := 3990) sub' (by decide)
  · exact good_sound (a := 104) (b := 3862) sub' (by decide)
  · exact good_sound (a := 104) (b := 3604) sub' (by decide)
  · exact good_sound (a := 104) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 104) (b := 16279) sub' (by decide)
  · exact good_sound (a := 104) (b := 12183) sub' (by decide)

private def g_s9 : Graph := extend g_s7 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 99 (extend g_s9 11 3) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 104) (b := 3991) sub' (by decide)
  · exact good_sound (a := 104) (b := 3606) sub' (by decide)
  · exact good_sound (a := 104) (b := 3092) sub' (by decide)
  · exact sound deg 6 99 _ sub' cert_10
  · exact good_sound (a := 104) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 104) (b := 3990) sub' (by decide)
  · exact good_sound (a := 104) (b := 3862) sub' (by decide)
  · exact good_sound (a := 104) (b := 3604) sub' (by decide)
  · exact good_sound (a := 104) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 104) (b := 16279) sub' (by decide)
  · exact good_sound (a := 104) (b := 12183) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 122 (extend g_s7 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 132 (extend g_s7 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 151 (extend g_s7 7 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)
  · exact sound deg 6 122 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12969) (b := 3158) sub' (by decide)
  · exact sound deg 6 132 _ sub' cert_12
  · exact sound deg 5 151 _ sub' cert_13
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)
  · exact good_sound (a := 12457) (b := 3670) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 157 (extend g_s1 8 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12713) (b := 3670) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12713) (b := 3670) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 12713) (b := 3670) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 12713) (b := 3670) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13225) (b := 3158) sub' (by decide)
  · exact node_7 deg sub'
  · exact sound deg 5 157 _ sub' cert_14
  · exact good_sound (a := 12713) (b := 3670) sub' (by decide)
  · exact good_sound (a := 12713) (b := 3670) sub' (by decide)

private def g_s10 : Graph := extend g_0 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 165 (extend g_s10 3 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 14432) sub' (by decide)
  · exact good_sound (a := 14) (b := 14432) sub' (by decide)
  · exact good_sound (a := 12) (b := 14432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 586) (b := 15797) sub' (by decide)
  · exact good_sound (a := 142) (b := 14432) sub' (by decide)
  · exact good_sound (a := 268) (b := 14432) sub' (by decide)
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact good_sound (a := 1032) (b := 14432) sub' (by decide)
  · exact sound deg 6 165 _ sub' cert_15
  · exact good_sound (a := 12303) (b := 2144) sub' (by decide)
  · exact good_sound (a := 8207) (b := 6240) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 173 (extend g_0 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 174 (extend g_0 6 12) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_0 6 13

private def g_s12 : Graph := extend g_s11 11 3

private def g_s13 : Graph := extend g_s12 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 179 (extend g_s13 4 12) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 14432) sub' (by decide)
  · exact good_sound (a := 30) (b := 14432) sub' (by decide)
  · exact good_sound (a := 28) (b := 14432) sub' (by decide)
  · exact good_sound (a := 24) (b := 14432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8280) (b := 6176) sub' (by decide)
  · exact good_sound (a := 158) (b := 14432) sub' (by decide)
  · exact good_sound (a := 284) (b := 14432) sub' (by decide)
  · exact good_sound (a := 536) (b := 14432) sub' (by decide)
  · exact good_sound (a := 1048) (b := 14432) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 179 _ sub' cert_18
  · exact good_sound (a := 8280) (b := 6176) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4159) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4158) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4156) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4152) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4152) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4152) (b := 10304) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4286) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4412) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4664) (b := 10304) sub' (by decide)
  · exact good_sound (a := 5176) (b := 10304) sub' (by decide)
  · exact node_13 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8296) (b := 3991) sub' (by decide)
  · exact good_sound (a := 8296) (b := 3606) sub' (by decide)
  · exact good_sound (a := 8296) (b := 3092) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 8296) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8296) (b := 3990) sub' (by decide)
  · exact good_sound (a := 8296) (b := 3862) sub' (by decide)
  · exact good_sound (a := 8296) (b := 3604) sub' (by decide)
  · exact good_sound (a := 8296) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 618) (b := 15765) sub' (by decide)
  · exact good_sound (a := 618) (b := 11669) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12843) (b := 3156) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 12335) (b := 2128) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 12843) (b := 3540) sub' (by decide)
  · exact good_sound (a := 12843) (b := 3412) sub' (by decide)
  · exact sound deg 2 173 _ sub' cert_16
  · exact good_sound (a := 12335) (b := 3152) sub' (by decide)
  · exact good_sound (a := 12351) (b := 2112) sub' (by decide)
  · exact sound deg 3 174 _ sub' cert_17
  · exact node_11 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29946

theorem PEqualNP.Outside.L_lib_29946 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [5, 6], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29946.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
