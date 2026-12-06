import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29812

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 8], [3, 4], [1, 3], [4, 10], [5, 12], [0, 6], [0, 2], [1, 9], [2, 7], [1, 2], [4, 11], [4, 5], [5, 13], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 8 ∧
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [190, 0, 0, 191, 1, 192, 26, 193, 193, 0, 194, 195, 117, 133]), (6, [0, 196, 0, 2, 197, 23, 0, 197, 197, 197, 24, 25, 197, 197]), (1, [198, 0, 199, 0, 0, 200, 201, 202, 3, 203, 204, 205, 206, 207]), (2, [208, 0, 0, 0, 4, 209, 7, 210, 210, 210, 211, 212, 9, 17]), (11, [5, 213, 214, 213, 0, 0, 215, 216, 6, 217, 213, 0, 218, 219]), (5, [0, 220, 221, 220, 222, 0, 0, 222, 222, 222, 220, 220, 222, 222]), (0, [0, 223, 0, 223, 224, 223, 225, 226, 0, 227, 223, 223, 228, 229]), (0, [0, 230, 0, 230, 230, 230, 8, 231, 0, 232, 233, 234, 235, 236]), (5, [0, 237, 221, 237, 237, 0, 0, 238, 239, 240, 241, 242, 243, 244]), (4, [245, 246, 10, 247, 0, 0, 248, 249, 250, 251, 252, 253, 0, 254]), (7, [255, 0, 11, 256, 14, 257, 258, 0, 259, 0, 260, 261, 262, 263]), (11, [12, 213, 214, 213, 0, 0, 215, 264, 13, 265, 213, 0, 266, 219]), (5, [0, 267, 221, 267, 267, 0, 0, 268, 222, 269, 270, 271, 222, 222]), (0, [0, 272, 0, 272, 272, 272, 225, 273, 0, 274, 275, 276, 228, 229]), (11, [15, 213, 214, 213, 0, 0, 215, 264, 16, 277, 213, 0, 266, 219]), (5, [0, 267, 221, 267, 267, 0, 0, 268, 222, 278, 270, 271, 222, 222]), (0, [0, 272, 0, 272, 272, 272, 225, 273, 0, 279, 275, 276, 228, 229]), (12, [280, 281, 18, 281, 281, 0, 282, 283, 284, 285, 286, 287, 0, 0]), (0, [0, 288, 0, 288, 288, 288, 19, 289, 0, 290, 291, 292, 293, 21]), (5, [0, 294, 221, 294, 294, 0, 0, 295, 239, 296, 297, 298, 299, 20]), (11, [222, 213, 214, 213, 0, 0, 215, 300, 301, 302, 213, 0, 303, 304]), (5, [0, 294, 221, 294, 294, 0, 0, 295, 239, 296, 297, 298, 299, 22]), (11, [222, 213, 214, 213, 0, 0, 215, 300, 301, 302, 213, 0, 303, 304]), (11, [305, 306, 214, 306, 0, 0, 307, 308, 308, 308, 306, 0, 309, 310]), (3, [311, 312, 313, 0, 0, 314, 315, 316, 316, 316, 0, 317, 318, 319]), (10, [320, 321, 322, 321, 0, 323, 324, 325, 325, 325, 0, 0, 326, 327]), (5, [0, 328, 329, 328, 328, 0, 0, 27, 30, 114, 330, 331, 332, 333]), (8, [334, 28, 0, 335, 336, 337, 338, 0, 0, 339, 340, 341, 342, 343]), (11, [344, 345, 346, 345, 0, 0, 347, 29, 348, 349, 345, 0, 350, 351]), (6, [0, 308, 0, 352, 197, 308, 0, 353, 353, 353, 354, 355, 356, 357]), (12, [31, 358, 359, 358, 358, 0, 32, 360, 60, 361, 362, 363, 0, 0]), (6, [0, 196, 0, 364, 197, 365, 0, 353, 353, 353, 366, 367, 356, 357])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 368, 0, 33, 368, 35, 368, 369, 0, 370, 51, 54, 368, 239]), (2, [34, 0, 0, 0, 223, 371, 230, 230, 230, 230, 372, 373, 272, 288]), (6, [0, 208, 0, 208, 208, 208, 0, 374, 374, 374, 375, 376, 377, 378]), (11, [36, 379, 380, 379, 0, 0, 381, 381, 381, 381, 379, 0, 382, 383]), (7, [384, 0, 37, 385, 386, 387, 44, 0, 388, 0, 389, 390, 391, 392]), (10, [38, 393, 394, 393, 0, 41, 395, 395, 395, 395, 0, 0, 396, 397]), (6, [0, 398, 0, 39, 399, 400, 0, 374, 374, 374, 40, 320, 377, 378]), (2, [208, 0, 0, 0, 401, 402, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 406, 0, 407, 408, 409]), (6, [0, 398, 0, 42, 410, 411, 0, 374, 374, 374, 43, 412, 377, 378]), (2, [208, 0, 0, 0, 401, 402, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 406, 0, 407, 408, 409]), (10, [45, 393, 394, 393, 0, 48, 395, 395, 395, 413, 0, 0, 396, 397]), (6, [0, 398, 0, 46, 399, 400, 0, 374, 374, 374, 47, 320, 377, 378]), (2, [208, 0, 0, 0, 401, 402, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 414, 0, 407, 408, 409]), (6, [0, 398, 0, 49, 410, 411, 0, 374, 374, 374, 50, 412, 377, 378]), (2, [208, 0, 0, 0, 401, 402, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 414, 0, 407, 408, 409]), (3, [52, 312, 313, 0, 0, 415, 416, 416, 416, 416, 0, 417, 418, 419]), (6, [0, 420, 0, 53, 421, 422, 0, 423, 423, 423, 311, 424, 425, 426]), (2, [208, 0, 0, 0, 223, 427, 233, 233, 233, 233, 428, 429, 275, 291]), (10, [55, 321, 322, 321, 0, 430, 431, 431, 431, 431, 0, 0, 432, 433]), (3, [56, 434, 435, 0, 0, 436, 437, 437, 437, 437, 0, 58, 438, 439]), (6, [0, 440, 0, 57, 421, 422, 0, 423, 423, 423, 311, 424, 425, 426]), (2, [208, 0, 0, 0, 441, 442, 443, 443, 443, 443, 444, 445, 446, 447]), (6, [0, 440, 0, 59, 399, 400, 0, 353, 353, 353, 448, 320, 356, 357]), (2, [208, 0, 0, 0, 223, 445, 234, 210, 210, 210, 449, 445, 276, 292]), (7, [384, 0, 61, 450, 451, 452, 87, 0, 453, 0, 454, 455, 456, 113]), (0, [0, 239, 0, 62, 239, 64, 239, 457, 0, 458, 75, 78, 239, 239]), (2, [63, 0, 0, 0, 223, 459, 230, 230, 230, 230, 460, 461, 272, 288]), (6, [0, 208, 0, 208, 208, 208, 0, 374, 374, 374, 375, 376, 377, 378])]
private def br_2 : List (Nat × List Nat) := [(11, [65, 379, 380, 379, 0, 0, 381, 381, 381, 381, 379, 0, 382, 383]), (1, [462, 0, 463, 0, 0, 462, 464, 202, 66, 465, 466, 467, 73, 468]), (10, [67, 393, 394, 393, 0, 70, 395, 395, 395, 395, 0, 0, 396, 397]), (6, [0, 398, 0, 68, 399, 400, 0, 374, 374, 374, 69, 320, 377, 378]), (2, [208, 0, 0, 0, 401, 209, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 406, 0, 407, 408, 409]), (6, [0, 398, 0, 71, 410, 411, 0, 374, 374, 374, 72, 412, 377, 378]), (2, [208, 0, 0, 0, 401, 209, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 406, 0, 407, 408, 409]), (4, [74, 469, 470, 471, 0, 0, 472, 473, 472, 474, 475, 476, 0, 477]), (6, [0, 398, 0, 478, 305, 479, 0, 480, 480, 480, 481, 482, 483, 484]), (3, [76, 312, 313, 0, 0, 485, 416, 416, 416, 416, 0, 486, 418, 419]), (6, [0, 420, 0, 77, 421, 422, 0, 423, 423, 423, 311, 424, 425, 426]), (2, [208, 0, 0, 0, 223, 487, 233, 233, 233, 233, 211, 488, 275, 291]), (10, [79, 321, 322, 321, 0, 489, 431, 431, 431, 431, 0, 0, 432, 433]), (1, [467, 0, 490, 0, 0, 467, 491, 202, 80, 465, 466, 467, 85, 492]), (3, [81, 434, 435, 0, 0, 493, 437, 437, 437, 437, 0, 83, 438, 439]), (6, [0, 440, 0, 82, 421, 422, 0, 423, 423, 423, 311, 424, 425, 426]), (2, [208, 0, 0, 0, 441, 494, 443, 443, 443, 443, 444, 212, 446, 447]), (6, [0, 440, 0, 84, 399, 400, 0, 353, 353, 353, 448, 320, 356, 357]), (2, [208, 0, 0, 0, 223, 212, 234, 210, 210, 210, 449, 212, 495, 292]), (4, [86, 469, 496, 497, 0, 0, 498, 473, 498, 474, 499, 500, 0, 501]), (6, [0, 440, 0, 478, 399, 479, 0, 480, 480, 480, 481, 482, 483, 484]), (0, [0, 239, 0, 88, 239, 90, 239, 457, 0, 502, 101, 104, 239, 239]), (2, [89, 0, 0, 0, 223, 459, 230, 230, 230, 230, 460, 461, 272, 288]), (6, [0, 208, 0, 208, 208, 208, 0, 374, 374, 374, 375, 376, 377, 378]), (11, [91, 379, 380, 379, 0, 0, 381, 381, 381, 503, 379, 0, 382, 383]), (1, [462, 0, 463, 0, 0, 462, 464, 202, 92, 465, 466, 467, 99, 468]), (10, [93, 393, 394, 393, 0, 96, 395, 395, 395, 413, 0, 0, 396, 397]), (6, [0, 398, 0, 94, 399, 400, 0, 374, 374, 374, 95, 320, 377, 378]), (2, [208, 0, 0, 0, 401, 209, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 414, 0, 407, 408, 409])]
private def br_3 : List (Nat × List Nat) := [(6, [0, 398, 0, 97, 410, 411, 0, 374, 374, 374, 98, 412, 377, 378]), (2, [208, 0, 0, 0, 401, 209, 230, 230, 230, 230, 403, 404, 272, 288]), (3, [311, 312, 313, 0, 0, 405, 406, 406, 406, 414, 0, 407, 408, 409]), (4, [100, 469, 470, 471, 0, 0, 472, 473, 472, 504, 475, 476, 0, 477]), (6, [0, 398, 0, 478, 305, 479, 0, 480, 480, 480, 481, 482, 483, 484]), (3, [102, 312, 313, 0, 0, 485, 416, 416, 416, 414, 0, 486, 418, 419]), (6, [0, 420, 0, 103, 421, 422, 0, 423, 423, 423, 311, 424, 425, 426]), (2, [208, 0, 0, 0, 223, 487, 233, 233, 233, 233, 211, 488, 275, 291]), (10, [105, 321, 322, 321, 0, 489, 431, 431, 431, 505, 0, 0, 432, 433]), (1, [467, 0, 490, 0, 0, 467, 491, 202, 106, 465, 466, 467, 111, 492]), (3, [107, 434, 435, 0, 0, 493, 437, 437, 437, 506, 0, 109, 438, 439]), (6, [0, 440, 0, 108, 421, 422, 0, 423, 423, 423, 311, 424, 425, 426]), (2, [208, 0, 0, 0, 441, 494, 443, 443, 443, 443, 444, 212, 446, 447]), (6, [0, 440, 0, 110, 399, 400, 0, 353, 353, 353, 448, 320, 356, 357]), (2, [208, 0, 0, 0, 223, 212, 234, 210, 210, 210, 449, 212, 495, 292]), (4, [112, 469, 496, 497, 0, 0, 498, 473, 498, 507, 499, 500, 0, 501]), (6, [0, 440, 0, 478, 399, 479, 0, 480, 480, 480, 481, 482, 483, 484]), (13, [508, 509, 510, 509, 509, 0, 0, 511, 511, 512, 513, 514, 515, 0]), (7, [516, 0, 115, 450, 517, 452, 518, 0, 519, 0, 454, 455, 520, 521]), (11, [522, 345, 346, 345, 0, 0, 523, 524, 524, 116, 345, 0, 525, 526]), (6, [0, 308, 0, 352, 197, 308, 0, 353, 353, 353, 354, 355, 356, 357]), (4, [118, 246, 527, 528, 0, 0, 529, 473, 119, 530, 531, 532, 0, 533]), (5, [0, 534, 535, 534, 534, 0, 0, 536, 536, 536, 537, 538, 536, 536]), (6, [0, 196, 0, 120, 197, 122, 0, 356, 356, 356, 125, 129, 356, 356]), (11, [121, 539, 540, 539, 0, 0, 541, 542, 542, 542, 539, 0, 542, 543]), (5, [0, 534, 535, 534, 534, 0, 0, 544, 544, 544, 545, 546, 544, 544]), (1, [547, 0, 548, 0, 0, 549, 550, 202, 123, 203, 551, 552, 553, 554]), (11, [555, 539, 540, 539, 0, 0, 556, 308, 308, 308, 539, 0, 124, 557]), (13, [558, 559, 560, 560, 561, 0, 0, 562, 562, 562, 563, 564, 562, 0]), (1, [565, 0, 566, 0, 0, 567, 550, 202, 126, 203, 551, 568, 569, 570]), (3, [311, 312, 313, 0, 0, 314, 571, 316, 316, 316, 0, 317, 127, 572]), (11, [128, 539, 540, 539, 0, 0, 573, 573, 573, 573, 573, 0, 573, 573])]
private def br_4 : List (Nat × List Nat) := [(5, [0, 574, 575, 574, 574, 0, 0, 544, 544, 544, 545, 546, 544, 544]), (1, [576, 0, 490, 0, 0, 577, 550, 202, 130, 203, 551, 552, 578, 579]), (10, [320, 321, 322, 321, 0, 323, 580, 325, 325, 325, 0, 0, 131, 581]), (11, [132, 539, 540, 539, 0, 0, 582, 582, 582, 582, 573, 0, 582, 582]), (5, [0, 583, 584, 583, 583, 0, 0, 544, 544, 544, 585, 546, 544, 544]), (4, [134, 586, 587, 588, 0, 0, 589, 473, 135, 530, 590, 591, 0, 164]), (5, [0, 592, 593, 592, 592, 0, 0, 594, 594, 594, 595, 596, 536, 594]), (12, [136, 597, 598, 597, 597, 0, 599, 360, 137, 361, 600, 601, 0, 0]), (5, [0, 592, 593, 592, 592, 0, 0, 602, 602, 602, 603, 604, 605, 602]), (5, [0, 592, 593, 592, 592, 0, 0, 138, 142, 156, 603, 604, 605, 160]), (1, [606, 0, 607, 0, 0, 608, 609, 202, 139, 203, 610, 611, 612, 613]), (8, [334, 140, 0, 335, 336, 337, 338, 0, 0, 614, 340, 341, 342, 343]), (11, [615, 616, 617, 616, 0, 0, 618, 141, 348, 619, 616, 0, 350, 351]), (6, [0, 308, 0, 620, 197, 308, 0, 357, 357, 357, 621, 622, 356, 357]), (7, [384, 0, 143, 450, 451, 452, 149, 0, 453, 0, 454, 455, 456, 150]), (0, [0, 239, 0, 144, 239, 146, 239, 457, 0, 458, 147, 148, 239, 239]), (2, [145, 0, 0, 0, 223, 459, 288, 288, 288, 288, 460, 461, 272, 288]), (6, [0, 208, 0, 208, 208, 208, 0, 378, 378, 378, 375, 376, 377, 378]), (11, [615, 616, 617, 616, 0, 0, 618, 383, 383, 383, 616, 0, 382, 383]), (3, [623, 312, 313, 0, 0, 485, 624, 419, 419, 419, 0, 486, 418, 419]), (10, [625, 321, 322, 321, 0, 489, 626, 433, 433, 433, 0, 0, 432, 433]), (13, [627, 628, 629, 628, 628, 0, 0, 630, 630, 630, 631, 632, 633, 0]), (0, [0, 239, 0, 151, 239, 153, 239, 457, 0, 502, 154, 155, 239, 239]), (2, [152, 0, 0, 0, 223, 459, 288, 288, 288, 288, 460, 461, 272, 288]), (6, [0, 208, 0, 208, 208, 208, 0, 378, 378, 378, 375, 376, 377, 378]), (11, [615, 616, 617, 616, 0, 0, 618, 383, 383, 634, 616, 0, 382, 383]), (3, [623, 312, 313, 0, 0, 485, 624, 419, 419, 414, 0, 486, 418, 419]), (10, [625, 321, 322, 321, 0, 489, 626, 433, 433, 505, 0, 0, 432, 433]), (1, [606, 0, 607, 0, 0, 635, 609, 636, 157, 203, 637, 638, 639, 640]), (7, [516, 0, 158, 450, 517, 452, 518, 0, 519, 0, 454, 455, 520, 521]), (11, [615, 616, 617, 616, 0, 0, 618, 524, 524, 159, 616, 0, 525, 526]), (6, [0, 308, 0, 620, 197, 308, 0, 357, 357, 357, 621, 622, 356, 357])]
private def br_5 : List (Nat × List Nat) := [(1, [606, 0, 607, 0, 0, 641, 609, 202, 161, 203, 642, 643, 644, 641]), (11, [615, 616, 617, 616, 0, 0, 618, 301, 301, 301, 616, 0, 645, 162]), (6, [0, 196, 0, 620, 197, 163, 0, 357, 357, 357, 621, 622, 356, 357]), (13, [646, 559, 647, 647, 561, 0, 0, 648, 648, 648, 649, 650, 562, 0]), (5, [0, 592, 593, 592, 592, 0, 0, 165, 168, 183, 603, 604, 605, 186]), (8, [334, 166, 0, 335, 336, 337, 338, 0, 0, 614, 340, 341, 342, 343]), (11, [615, 616, 617, 616, 0, 0, 618, 167, 348, 619, 616, 0, 350, 351]), (6, [0, 308, 0, 620, 197, 308, 0, 357, 357, 357, 621, 622, 356, 357]), (12, [602, 597, 598, 597, 597, 0, 599, 360, 169, 361, 600, 601, 0, 0]), (7, [384, 0, 170, 450, 451, 452, 176, 0, 453, 0, 454, 455, 456, 177]), (0, [0, 239, 0, 171, 239, 173, 239, 457, 0, 458, 174, 175, 239, 239]), (2, [172, 0, 0, 0, 223, 459, 288, 288, 288, 288, 460, 461, 272, 288]), (6, [0, 208, 0, 208, 208, 208, 0, 378, 378, 378, 375, 376, 377, 378]), (11, [615, 616, 617, 616, 0, 0, 618, 383, 383, 383, 616, 0, 382, 383]), (3, [623, 312, 313, 0, 0, 485, 624, 419, 419, 419, 0, 486, 418, 419]), (10, [625, 321, 322, 321, 0, 489, 626, 433, 433, 433, 0, 0, 432, 433]), (13, [627, 651, 629, 651, 651, 0, 0, 630, 630, 630, 631, 632, 633, 0]), (0, [0, 239, 0, 178, 239, 180, 239, 457, 0, 502, 181, 182, 239, 239]), (2, [179, 0, 0, 0, 223, 459, 288, 288, 288, 288, 460, 461, 272, 288]), (6, [0, 208, 0, 208, 208, 208, 0, 378, 378, 378, 375, 376, 377, 378]), (11, [615, 616, 617, 616, 0, 0, 618, 383, 383, 634, 616, 0, 382, 383]), (3, [623, 312, 313, 0, 0, 485, 624, 419, 419, 414, 0, 486, 418, 419]), (10, [625, 321, 322, 321, 0, 489, 626, 433, 433, 505, 0, 0, 432, 433]), (7, [516, 0, 184, 450, 517, 452, 518, 0, 519, 0, 454, 455, 520, 521]), (11, [615, 616, 617, 616, 0, 0, 618, 524, 524, 185, 616, 0, 525, 526]), (6, [0, 308, 0, 620, 197, 308, 0, 357, 357, 357, 621, 622, 356, 357]), (12, [602, 597, 598, 597, 597, 0, 599, 652, 187, 653, 600, 601, 0, 0]), (11, [615, 616, 617, 616, 0, 0, 618, 301, 301, 301, 616, 0, 645, 188]), (6, [0, 196, 0, 620, 197, 189, 0, 357, 357, 357, 621, 622, 356, 357]), (13, [646, 654, 647, 647, 561, 0, 0, 648, 648, 648, 649, 650, 562, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(126, 897), (12374, 4009), (12382, 929), (63, 896), (12382, 4001), (12382, 2977), (12370, 4013), (3119, 13264), (7, 16376), (6, 16377), (39, 16344), (70, 13233), (130, 15741), (514, 15741), (3111, 13272), (2087, 14296), (12358, 945), (8262, 5041), (122, 901), (12378, 933), (122, 900), (12378, 4005), (12378, 2981), (3082, 13301), (3086, 13297), (3146, 13237), (3210, 12661), (3594, 12661), (15434, 949), (11338, 5045), (3114, 13269), (3118, 13265)]
private def lf_1 : List (Nat × Nat) := [(3087, 13232), (3115, 13268), (51, 3980), (115, 3980), (3243, 12628), (3627, 12628), (4147, 3980), (8243, 3980), (59, 964), (187, 324), (571, 324), (1083, 964), (2107, 964), (4155, 964), (8251, 964), (58, 965), (186, 325), (12371, 4012), (570, 325), (1082, 965), (2106, 965), (4154, 965), (8250, 965), (3178, 913), (18, 16365), (26, 13285), (90, 13221), (154, 12645), (3178, 912), (538, 12645), (1050, 13285), (2074, 13285)]
private def lf_2 : List (Nat × Nat) := [(8282, 5029), (30, 385), (22, 3561), (30, 481), (30, 449), (30, 384), (30, 3553), (30, 2529), (30, 12769), (30, 8673), (3210, 12645), (3594, 12773), (15434, 945), (58, 13253), (186, 12613), (570, 12741), (1082, 13253), (2106, 13253), (59, 13252), (187, 12612), (571, 12740), (1083, 13252), (2107, 13252), (3594, 12789), (570, 12613), (571, 12612), (3178, 5009), (4122, 9189), (4186, 9125), (4250, 8549), (3178, 5008), (4634, 8549)]
private def lf_3 : List (Nat × Nat) := [(5146, 9189), (6170, 9189), (59, 9156), (187, 8516), (571, 8516), (1083, 9156), (2107, 9156), (4155, 9156), (58, 9157), (186, 8517), (570, 8517), (1082, 9157), (2106, 9157), (4154, 9157), (3210, 8549), (8242, 3980), (3594, 8549), (7182, 9201), (11338, 5041), (3087, 13296), (3082, 13297), (3150, 13233), (114, 3980), (15438, 945), (11342, 5041), (15, 16368), (10, 16369), (14, 16369), (47, 16336), (78, 13233), (1138, 908), (2095, 14288)]
private def lf_4 : List (Nat × Nat) := [(12366, 945), (8270, 5041), (1039, 15344), (1034, 15345), (1038, 15345), (1071, 15312), (1102, 13233), (2162, 1932), (13390, 945), (9294, 5041), (58, 961), (62, 961), (1082, 961), (2106, 961), (4154, 961), (8250, 961), (186, 257), (12374, 3369), (3242, 12625), (12382, 289), (186, 321), (186, 833), (12382, 3361), (12382, 2337), (186, 12609), (186, 8513), (178, 3341), (3082, 961), (3086, 961), (178, 3405), (178, 3340), (178, 3917)]
private def lf_5 : List (Nat × Nat) := [(178, 15693), (178, 11597), (55, 4040), (63, 960), (63, 4032), (63, 3008), (63, 13248), (63, 9152), (4122, 961), (4126, 961), (4242, 3437), (4626, 3437), (5146, 961), (6170, 961), (4119, 4072), (4127, 992), (4127, 4064), (4127, 3040), (4179, 4012), (4307, 3372), (4691, 3372), (4187, 932), (4187, 4004), (4187, 2980), (59, 960), (1146, 901), (2170, 901), (59, 13248), (59, 9152), (3082, 993), (3086, 993), (51, 4044)]
private def lf_6 : List (Nat × Nat) := [(51, 16332), (51, 12236), (126, 385), (118, 3465), (3087, 12720), (4190, 417), (59, 384), (126, 3457), (126, 2433), (3087, 12704), (4190, 8609), (1034, 993), (1038, 993), (51, 1996), (51, 14284), (51, 10188), (114, 3981), (1039, 13296), (1039, 992), (1067, 13268), (4186, 933), (122, 3973), (122, 2949), (43, 16336), (51, 972), (2063, 14320), (51, 13260), (8235, 8144), (1067, 13264), (3087, 992), (1067, 15312), (1546, 481)]
private def lf_7 : List (Nat × Nat) := [(522, 15857), (5203, 940), (1075, 972), (5203, 2988), (1075, 13260), (1075, 9164), (114, 909), (15, 13296), (15, 992), (15, 960), (15, 15344), (15, 13280), (15, 9184), (5211, 932), (4186, 4005), (5211, 2980), (6227, 1964), (2099, 1996), (2099, 14284), (2099, 10188), (10, 15345), (14, 15345), (6227, 940), (2099, 972), (2099, 13260), (2099, 9164), (114, 1933), (2091, 13268), (6235, 932), (2091, 964), (2091, 14292), (4186, 2981)]
private def lf_8 : List (Nat × Nat) := [(2091, 13252), (2091, 9156), (2091, 14288), (122, 1925), (12374, 3497), (3119, 4496), (12382, 417), (63, 384), (12382, 3489), (12382, 2465), (63, 4480), (12499, 3372), (12883, 3500), (12379, 932), (12379, 4004), (12379, 2980), (35, 16348), (6, 993), (99, 8092), (514, 15869), (3107, 13276), (2083, 14300), (8227, 8156), (18, 4077), (30, 993), (26, 993), (4131, 4060), (146, 3437), (530, 3565), (1050, 993), (2074, 993), (4131, 12252)]
private def lf_9 : List (Nat × Nat) := [(23, 4072), (31, 992), (31, 960), (31, 4064), (31, 3040), (31, 13280), (31, 9184), (13395, 940), (13395, 2988), (13403, 932), (13403, 2980), (14419, 1964), (6, 15345), (2147, 6044), (10275, 6108), (14419, 940), (14427, 932), (122, 4996), (30, 3041), (26, 3041), (6179, 2012), (1050, 3041), (2074, 961), (6179, 10204), (12883, 3372), (3594, 481), (538, 481), (1546, 14833), (522, 14833), (538, 2529), (126, 8577), (12314, 961)]
private def lf_10 : List (Nat × Nat) := [(12318, 961), (63, 8576), (12818, 3437), (13338, 961), (14362, 961), (63, 12672), (570, 385), (3626, 12753), (570, 449), (570, 384), (570, 12737), (570, 8641), (562, 3469), (562, 3533), (562, 3468), (562, 15821), (562, 11725), (30, 13281), (26, 13281), (94, 13217), (530, 3437), (1050, 13281), (2074, 13281), (8286, 5025), (58, 13249), (62, 13249), (31, 13216), (31, 16288), (31, 15264), (3082, 13281), (3086, 13281), (3146, 13217)]
private def lf_11 : List (Nat × Nat) := [(55, 16328), (11338, 5025), (3087, 13216), (1082, 13249), (2106, 13249), (7, 13280), (6, 13281), (98, 3996), (70, 13217), (3170, 924), (2146, 1948), (4194, 3996), (8290, 3996), (3087, 13280), (3150, 13217), (11342, 5025), (122, 13185), (12306, 4077), (114, 16268), (3178, 13200), (122, 13184), (122, 16256), (122, 15232), (7, 16368), (6, 16369), (39, 16336), (2087, 14288), (7266, 924), (11362, 924), (78, 13217), (8270, 5025), (63, 16320)]
private def lf_12 : List (Nat × Nat) := [(58, 16321), (62, 16321), (7, 15344), (39, 15312), (6242, 1948), (10338, 1948), (1102, 13217), (9294, 5025), (63, 15296), (58, 15297), (62, 15297), (1082, 15297), (18, 12269), (30, 9185), (26, 9185), (94, 9121), (1050, 9185), (2074, 9185), (58, 9153), (62, 9153), (31, 9120), (31, 12192), (31, 11168), (4122, 9185), (4126, 9185), (4190, 9121), (5146, 9185), (6170, 9185), (4127, 9120), (1082, 9153), (2106, 9153), (4154, 9153)]
private def lf_13 : List (Nat × Nat) := [(7, 9120), (6, 9185), (162, 15709), (70, 9121), (3234, 12637), (2210, 13661), (4258, 3356), (8354, 7452), (186, 9025), (3087, 9120), (3082, 9185), (3086, 9185), (3150, 9121), (178, 12109), (55, 12232), (63, 12224), (63, 11200), (15, 9120), (78, 16305), (1039, 9120), (1102, 15281), (126, 9089), (12314, 449), (12318, 449), (63, 9088), (13338, 449), (14362, 449), (63, 13184), (3594, 8673), (546, 15709), (130, 16253), (3618, 12637)]
private def lf_14 : List (Nat × Nat) := [(2594, 13661), (4642, 3356), (8738, 7452), (8226, 8092), (11298, 5020), (10274, 6044), (12322, 3996), (8242, 8076), (122, 9089), (114, 12172), (122, 9088), (122, 12160), (122, 11136), (8218, 449), (4242, 11629), (4626, 11629), (8210, 4077)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 190 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 190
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

private def g_s1 : Graph := extend g_0 9 4

private def g_s2 : Graph := extend g_s1 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 1 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 16376) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 16377) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39) (b := 16344) sub' (by decide)
  · exact good_sound (a := 70) (b := 13233) sub' (by decide)
  · exact good_sound (a := 130) (b := 15741) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 514) (b := 15741) sub' (by decide)
  · exact good_sound (a := 3111) (b := 13272) sub' (by decide)
  · exact good_sound (a := 2087) (b := 14296) sub' (by decide)
  · exact good_sound (a := 12358) (b := 945) sub' (by decide)
  · exact good_sound (a := 8262) (b := 5041) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 23 (extend g_s1 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 24 (extend g_s1 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 25 (extend g_s1 6 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12370) (b := 4013) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 3119) (b := 13264) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 3119) (b := 13264) sub' (by decide)
  · exact good_sound (a := 3119) (b := 13264) sub' (by decide)
  · exact good_sound (a := 3119) (b := 13264) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_2
  · exact sound deg 2 25 _ sub' cert_3
  · exact good_sound (a := 3119) (b := 13264) sub' (by decide)
  · exact good_sound (a := 3119) (b := 13264) sub' (by decide)

private def g_s3 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 27 (extend g_s3 5 7) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 31 (extend g_s4 12 0) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 33 (extend g_s5 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 35 (extend g_s5 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 51 (extend g_s5 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 54 (extend g_s5 0 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 4179) (b := 4012) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 33 _ sub' cert_6
  · exact good_sound (a := 4179) (b := 4012) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_7
  · exact good_sound (a := 4179) (b := 4012) sub' (by decide)
  · exact good_sound (a := 4307) (b := 3372) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4691) (b := 3372) sub' (by decide)
  · exact sound deg 4 51 _ sub' cert_8
  · exact sound deg 5 54 _ sub' cert_9
  · exact good_sound (a := 4179) (b := 4012) sub' (by decide)
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)

private def g_s6 : Graph := extend g_s4 12 8

private def g_s7 : Graph := extend g_s6 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 62 (extend g_s7 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 64 (extend g_s7 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 75 (extend g_s7 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 78 (extend g_s7 0 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 62 _ sub' cert_10
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact sound deg 6 64 _ sub' cert_11
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact good_sound (a := 12499) (b := 3372) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12883) (b := 3500) sub' (by decide)
  · exact sound deg 4 75 _ sub' cert_12
  · exact sound deg 6 78 _ sub' cert_13
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)

private def g_s8 : Graph := extend g_s6 7 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 88 (extend g_s8 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 90 (extend g_s8 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 101 (extend g_s8 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 104 (extend g_s8 0 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 88 _ sub' cert_14
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact sound deg 6 90 _ sub' cert_15
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact good_sound (a := 12499) (b := 3372) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12883) (b := 3372) sub' (by decide)
  · exact sound deg 4 101 _ sub' cert_16
  · exact sound deg 6 104 _ sub' cert_17
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)
  · exact good_sound (a := 12371) (b := 4012) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 113 (extend g_s6 7 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 12374) (b := 3497) sub' (by decide)
  · exact good_sound (a := 3119) (b := 4496) sub' (by decide)
  · exact good_sound (a := 12382) (b := 417) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 63) (b := 384) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12382) (b := 3489) sub' (by decide)
  · exact good_sound (a := 12382) (b := 2465) sub' (by decide)
  · exact good_sound (a := 63) (b := 4480) sub' (by decide)
  · exact sound deg 2 113 _ sub' cert_18

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 31 _ sub' cert_5
  · exact good_sound (a := 4122) (b := 961) sub' (by decide)
  · exact good_sound (a := 4126) (b := 961) sub' (by decide)
  · exact good_sound (a := 4122) (b := 961) sub' (by decide)
  · exact good_sound (a := 4122) (b := 961) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 4242) (b := 3437) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4626) (b := 3437) sub' (by decide)
  · exact good_sound (a := 5146) (b := 961) sub' (by decide)
  · exact good_sound (a := 6170) (b := 961) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 114 (extend g_s3 5 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 58) (b := 961) sub' (by decide)
  · exact good_sound (a := 62) (b := 961) sub' (by decide)
  · exact good_sound (a := 58) (b := 961) sub' (by decide)
  · exact good_sound (a := 58) (b := 961) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 27 _ sub' cert_4
  · exact node_4 deg sub'
  · exact sound deg 4 114 _ sub' cert_19
  · exact good_sound (a := 1082) (b := 961) sub' (by decide)
  · exact good_sound (a := 2106) (b := 961) sub' (by decide)
  · exact good_sound (a := 4154) (b := 961) sub' (by decide)
  · exact good_sound (a := 8250) (b := 961) sub' (by decide)

private def g_s9 : Graph := extend g_0 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 118 (extend g_s9 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 119 (extend g_s9 4 8) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 118 _ sub' cert_20
  · exact good_sound (a := 18) (b := 16365) sub' (by decide)
  · exact good_sound (a := 30) (b := 13281) sub' (by decide)
  · exact good_sound (a := 26) (b := 13281) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 94) (b := 13217) sub' (by decide)
  · exact good_sound (a := 146) (b := 3437) sub' (by decide)
  · exact sound deg 6 119 _ sub' cert_21
  · exact good_sound (a := 530) (b := 3437) sub' (by decide)
  · exact good_sound (a := 1050) (b := 13281) sub' (by decide)
  · exact good_sound (a := 2074) (b := 13281) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8286) (b := 5025) sub' (by decide)

private def g_s10 : Graph := extend g_0 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 134 (extend g_s10 4 0) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 4 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 136 (extend g_s11 12 0) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 12 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 5 138 (extend g_s12 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 5 142 (extend g_s12 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 5 156 (extend g_s12 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 5 160 (extend g_s12 5 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 58) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 58) (b := 9153) sub' (by decide)
  · exact good_sound (a := 58) (b := 9153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 138 _ sub' cert_24
  · exact sound deg 5 142 _ sub' cert_25
  · exact sound deg 5 156 _ sub' cert_26
  · exact good_sound (a := 1082) (b := 9153) sub' (by decide)
  · exact good_sound (a := 2106) (b := 9153) sub' (by decide)
  · exact good_sound (a := 4154) (b := 9153) sub' (by decide)
  · exact sound deg 5 160 _ sub' cert_27

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 136 _ sub' cert_23
  · exact good_sound (a := 4122) (b := 9185) sub' (by decide)
  · exact good_sound (a := 4126) (b := 9185) sub' (by decide)
  · exact good_sound (a := 4122) (b := 9185) sub' (by decide)
  · exact good_sound (a := 4122) (b := 9185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4190) (b := 9121) sub' (by decide)
  · exact good_sound (a := 4242) (b := 3437) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 4626) (b := 3437) sub' (by decide)
  · exact good_sound (a := 5146) (b := 9185) sub' (by decide)
  · exact good_sound (a := 6170) (b := 9185) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private def g_s13 : Graph := extend g_s10 4 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 4 165 (extend g_s13 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 6 168 (extend g_s13 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 4 183 (extend g_s13 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 5 186 (extend g_s13 5 13) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 58) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 58) (b := 9153) sub' (by decide)
  · exact good_sound (a := 58) (b := 9153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 165 _ sub' cert_28
  · exact sound deg 6 168 _ sub' cert_29
  · exact sound deg 4 183 _ sub' cert_30
  · exact good_sound (a := 1082) (b := 9153) sub' (by decide)
  · exact good_sound (a := 2106) (b := 9153) sub' (by decide)
  · exact good_sound (a := 4154) (b := 9153) sub' (by decide)
  · exact sound deg 5 186 _ sub' cert_31

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 134 _ sub' cert_22
  · exact good_sound (a := 18) (b := 12269) sub' (by decide)
  · exact good_sound (a := 30) (b := 9185) sub' (by decide)
  · exact good_sound (a := 26) (b := 9185) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 94) (b := 9121) sub' (by decide)
  · exact good_sound (a := 146) (b := 3437) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 530) (b := 3437) sub' (by decide)
  · exact good_sound (a := 1050) (b := 9185) sub' (by decide)
  · exact good_sound (a := 2074) (b := 9185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_13 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 12382) (b := 929) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 63) (b := 896) sub' (by decide)
  · exact good_sound (a := 63) (b := 896) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12382) (b := 4001) sub' (by decide)
  · exact good_sound (a := 12382) (b := 2977) sub' (by decide)
  · exact node_9 deg sub'
  · exact node_10 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29812

theorem PEqualNP.Outside.L_lib_29812 : let N : List (List ℕ) := [[2, 8], [3, 4], [1, 3], [4, 10], [5, 12], [0, 6], [0, 2], [1, 9], [2, 7], [1, 2], [4, 11], [4, 5], [5, 13], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29812.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
