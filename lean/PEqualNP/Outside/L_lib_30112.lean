import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30112

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [1, 46, 174, 68, 174, 0, 0, 175, 176, 113, 174, 174, 155, 0]), (8, [177, 0, 0, 178, 179, 180, 2, 177, 0, 181, 182, 183, 184, 185]), (5, [0, 186, 187, 187, 187, 0, 0, 3, 29, 188, 187, 187, 187, 187]), (0, [0, 0, 4, 189, 190, 191, 192, 0, 193, 194, 195, 196, 197, 198]), (7, [199, 0, 5, 200, 201, 202, 13, 0, 0, 203, 204, 205, 206, 207]), (12, [208, 208, 209, 208, 0, 0, 210, 6, 211, 208, 209, 209, 0, 212]), (3, [213, 213, 214, 0, 0, 7, 215, 10, 216, 213, 214, 214, 0, 217]), (9, [218, 218, 0, 0, 219, 220, 221, 8, 222, 0, 223, 224, 225, 226]), (6, [0, 0, 227, 227, 227, 227, 0, 228, 229, 9, 227, 227, 227, 227]), (1, [230, 0, 0, 231, 232, 233, 234, 235, 236, 0, 237, 238, 239, 240]), (9, [218, 218, 0, 0, 219, 220, 221, 11, 222, 0, 223, 224, 241, 226]), (6, [0, 0, 227, 227, 227, 227, 0, 242, 229, 12, 227, 227, 227, 227]), (1, [230, 0, 0, 243, 232, 233, 234, 235, 236, 0, 237, 238, 239, 240]), (12, [208, 208, 244, 208, 0, 0, 210, 14, 245, 208, 244, 244, 0, 212]), (3, [213, 213, 246, 0, 0, 15, 215, 22, 247, 213, 246, 246, 0, 217]), (4, [16, 248, 249, 250, 0, 0, 19, 251, 252, 253, 249, 249, 254, 0]), (6, [0, 0, 255, 17, 255, 256, 0, 228, 257, 18, 255, 255, 258, 255]), (9, [259, 259, 0, 0, 260, 261, 221, 227, 262, 0, 263, 264, 265, 266]), (1, [230, 0, 0, 267, 268, 233, 234, 235, 236, 0, 269, 270, 271, 240]), (6, [0, 0, 255, 20, 255, 256, 0, 228, 257, 21, 255, 255, 258, 255]), (9, [259, 259, 0, 0, 272, 261, 221, 227, 262, 0, 273, 274, 275, 266]), (1, [230, 0, 0, 267, 232, 233, 234, 235, 236, 0, 237, 238, 276, 240]), (4, [23, 248, 277, 250, 0, 0, 26, 278, 279, 253, 277, 277, 280, 0]), (6, [0, 0, 281, 24, 281, 281, 0, 242, 282, 25, 281, 281, 283, 281]), (9, [259, 259, 0, 0, 260, 261, 221, 227, 262, 0, 263, 264, 284, 266]), (1, [230, 0, 0, 243, 268, 233, 234, 235, 236, 0, 269, 270, 285, 240]), (6, [0, 0, 281, 27, 281, 281, 0, 242, 282, 28, 281, 281, 283, 281]), (9, [259, 259, 0, 0, 272, 261, 221, 227, 262, 0, 273, 274, 286, 266]), (1, [230, 0, 0, 243, 232, 233, 234, 235, 236, 0, 237, 238, 239, 240]), (7, [287, 0, 30, 200, 288, 202, 289, 0, 0, 203, 290, 291, 206, 292]), (12, [293, 293, 209, 293, 0, 0, 294, 295, 31, 293, 209, 209, 0, 296]), (0, [0, 0, 32, 189, 297, 298, 299, 0, 39, 194, 300, 301, 197, 302])]
private def br_1 : List (Nat × List Nat) := [(3, [303, 303, 214, 0, 0, 33, 304, 305, 36, 303, 214, 214, 0, 306]), (9, [307, 307, 0, 0, 308, 309, 310, 311, 34, 0, 312, 313, 314, 315]), (6, [0, 0, 316, 316, 316, 316, 0, 262, 257, 35, 316, 316, 316, 316]), (1, [317, 0, 0, 318, 319, 320, 321, 322, 323, 0, 324, 325, 326, 327]), (9, [307, 307, 0, 0, 308, 309, 310, 311, 37, 0, 312, 313, 328, 315]), (6, [0, 0, 316, 316, 316, 316, 0, 262, 329, 38, 316, 316, 316, 316]), (1, [317, 0, 0, 330, 319, 320, 321, 322, 323, 0, 324, 325, 326, 327]), (3, [303, 303, 214, 0, 0, 40, 304, 305, 43, 303, 214, 214, 0, 306]), (9, [307, 307, 0, 0, 308, 309, 310, 311, 41, 0, 312, 313, 314, 315]), (6, [0, 0, 316, 316, 316, 316, 0, 262, 257, 42, 316, 316, 316, 316]), (1, [317, 0, 0, 318, 319, 320, 321, 322, 323, 0, 324, 325, 326, 327]), (9, [307, 307, 0, 0, 308, 309, 310, 311, 44, 0, 312, 313, 328, 315]), (6, [0, 0, 316, 316, 316, 316, 0, 262, 329, 45, 316, 316, 316, 316]), (1, [317, 0, 0, 330, 319, 320, 321, 322, 323, 0, 324, 325, 326, 327]), (6, [0, 0, 331, 47, 331, 54, 0, 242, 329, 60, 331, 331, 63, 331]), (9, [332, 332, 0, 0, 333, 334, 48, 227, 316, 0, 335, 336, 275, 337]), (1, [338, 0, 0, 49, 339, 340, 52, 341, 342, 0, 343, 344, 345, 346]), (5, [0, 50, 347, 347, 347, 0, 0, 221, 310, 51, 347, 347, 347, 347]), (8, [177, 0, 0, 178, 348, 180, 186, 177, 0, 349, 350, 351, 184, 352]), (8, [177, 0, 0, 178, 353, 180, 186, 177, 0, 354, 355, 356, 184, 357]), (5, [0, 53, 358, 358, 358, 0, 0, 234, 321, 359, 358, 358, 358, 358]), (8, [177, 0, 0, 178, 348, 180, 186, 177, 0, 349, 350, 351, 184, 352]), (9, [332, 332, 0, 0, 333, 55, 57, 227, 316, 0, 335, 336, 59, 337]), (12, [360, 360, 361, 361, 0, 0, 56, 220, 309, 360, 361, 361, 0, 362]), (8, [177, 0, 0, 178, 363, 180, 364, 177, 0, 365, 366, 367, 184, 368]), (12, [360, 360, 369, 369, 0, 0, 58, 370, 371, 360, 369, 369, 0, 362]), (8, [177, 0, 0, 178, 363, 180, 364, 177, 0, 354, 366, 367, 184, 368]), (3, [372, 372, 373, 0, 0, 374, 374, 281, 375, 372, 373, 373, 0, 376]), (1, [377, 0, 0, 378, 379, 380, 61, 235, 323, 0, 381, 382, 276, 383]), (5, [0, 62, 358, 358, 358, 0, 0, 234, 321, 359, 358, 358, 358, 358]), (8, [177, 0, 0, 178, 348, 180, 186, 177, 0, 181, 350, 351, 184, 352]), (9, [332, 332, 0, 0, 333, 334, 64, 227, 316, 0, 335, 336, 66, 337])]
private def br_2 : List (Nat × List Nat) := [(3, [384, 384, 385, 0, 0, 386, 65, 387, 388, 384, 385, 385, 0, 389]), (8, [177, 0, 0, 390, 391, 180, 364, 177, 0, 354, 392, 393, 184, 394]), (3, [384, 384, 373, 0, 0, 386, 67, 283, 395, 384, 373, 373, 0, 389]), (8, [177, 0, 0, 396, 391, 180, 364, 177, 0, 397, 392, 393, 184, 394]), (8, [177, 0, 0, 178, 69, 180, 398, 177, 0, 181, 75, 96, 184, 112]), (11, [70, 399, 400, 0, 0, 401, 402, 403, 404, 405, 400, 0, 406, 407]), (9, [408, 408, 0, 0, 71, 409, 410, 411, 412, 0, 413, 414, 415, 73]), (12, [72, 416, 417, 417, 0, 0, 363, 219, 308, 418, 417, 417, 0, 419]), (5, [0, 348, 420, 421, 420, 0, 0, 208, 293, 353, 420, 420, 421, 420]), (5, [0, 348, 422, 422, 422, 0, 0, 423, 424, 353, 422, 422, 422, 74]), (12, [420, 420, 425, 420, 0, 0, 426, 427, 428, 420, 425, 425, 0, 429]), (2, [76, 430, 0, 0, 431, 432, 433, 434, 435, 436, 0, 437, 438, 439]), (11, [440, 77, 400, 0, 0, 441, 442, 403, 404, 82, 400, 0, 443, 95]), (9, [408, 408, 0, 0, 78, 409, 410, 411, 412, 0, 413, 414, 415, 80]), (12, [79, 444, 417, 417, 0, 0, 366, 219, 308, 445, 417, 417, 0, 419]), (5, [0, 350, 420, 421, 420, 0, 0, 208, 293, 355, 420, 420, 421, 420]), (5, [0, 350, 422, 422, 422, 0, 0, 423, 424, 355, 422, 422, 422, 81]), (12, [420, 420, 425, 420, 0, 0, 426, 427, 428, 420, 425, 425, 0, 446]), (1, [447, 0, 0, 448, 449, 450, 451, 452, 453, 0, 83, 89, 454, 455]), (9, [408, 408, 0, 0, 84, 409, 410, 411, 412, 0, 413, 414, 415, 86]), (12, [85, 444, 417, 417, 0, 0, 366, 219, 308, 456, 417, 417, 0, 419]), (5, [0, 350, 420, 421, 420, 0, 0, 208, 293, 457, 420, 420, 421, 420]), (4, [458, 459, 460, 461, 0, 0, 462, 278, 463, 87, 460, 460, 461, 0]), (5, [0, 464, 422, 422, 422, 0, 0, 423, 424, 457, 422, 422, 422, 88]), (12, [420, 420, 425, 420, 0, 0, 426, 427, 428, 420, 425, 425, 0, 465]), (9, [408, 408, 0, 0, 90, 409, 410, 411, 412, 0, 413, 414, 415, 92]), (12, [91, 444, 417, 417, 0, 0, 366, 219, 308, 466, 417, 417, 0, 419]), (5, [0, 350, 420, 421, 420, 0, 0, 208, 293, 467, 420, 420, 421, 420]), (4, [458, 459, 460, 461, 0, 0, 462, 278, 463, 93, 460, 460, 461, 0]), (5, [0, 464, 422, 422, 422, 0, 0, 423, 424, 467, 422, 422, 422, 94]), (12, [420, 420, 425, 420, 0, 0, 426, 427, 428, 420, 425, 425, 0, 468]), (4, [469, 470, 460, 471, 0, 0, 472, 278, 463, 473, 460, 460, 471, 0])]
private def br_3 : List (Nat × List Nat) := [(10, [97, 474, 475, 0, 476, 477, 478, 479, 480, 481, 0, 0, 482, 483]), (2, [98, 484, 0, 0, 485, 486, 487, 434, 435, 488, 0, 105, 489, 490]), (9, [408, 408, 0, 0, 99, 409, 410, 411, 412, 0, 491, 101, 415, 103]), (12, [100, 492, 417, 417, 0, 0, 367, 219, 308, 493, 417, 417, 0, 419]), (5, [0, 351, 420, 421, 420, 0, 0, 208, 293, 356, 420, 420, 421, 420]), (11, [414, 414, 400, 0, 0, 494, 495, 403, 404, 414, 400, 0, 496, 102]), (4, [497, 498, 460, 499, 0, 0, 500, 278, 463, 501, 460, 460, 499, 0]), (5, [0, 351, 422, 422, 422, 0, 0, 423, 424, 356, 422, 422, 422, 104]), (12, [420, 420, 425, 420, 0, 0, 426, 427, 428, 420, 425, 425, 0, 502]), (9, [408, 408, 0, 0, 106, 409, 410, 411, 412, 0, 503, 108, 415, 110]), (12, [107, 492, 417, 417, 0, 0, 367, 219, 308, 493, 417, 417, 0, 419]), (5, [0, 351, 420, 421, 420, 0, 0, 208, 293, 356, 420, 420, 421, 420]), (11, [414, 414, 400, 0, 0, 494, 495, 403, 404, 414, 400, 0, 496, 109]), (4, [497, 498, 460, 499, 0, 0, 500, 278, 463, 501, 460, 460, 499, 0]), (5, [0, 351, 422, 422, 422, 0, 0, 423, 424, 356, 422, 422, 422, 111]), (12, [420, 420, 425, 420, 0, 0, 426, 427, 428, 420, 504, 425, 0, 502]), (12, [505, 506, 507, 507, 0, 0, 368, 505, 505, 508, 507, 507, 0, 505]), (1, [447, 0, 0, 509, 114, 450, 451, 452, 453, 0, 118, 129, 454, 151]), (5, [0, 115, 510, 510, 116, 0, 0, 511, 512, 513, 510, 510, 510, 117]), (8, [177, 0, 0, 178, 348, 180, 186, 177, 0, 181, 350, 351, 184, 352]), (12, [420, 420, 514, 514, 0, 0, 426, 515, 516, 517, 514, 514, 0, 518]), (12, [420, 420, 514, 514, 0, 0, 426, 515, 516, 517, 514, 514, 0, 518]), (11, [519, 519, 400, 0, 0, 520, 521, 403, 404, 119, 400, 0, 522, 125]), (8, [177, 0, 0, 523, 405, 180, 524, 177, 0, 181, 120, 124, 184, 525]), (2, [121, 430, 0, 0, 526, 527, 433, 434, 435, 528, 0, 529, 530, 531]), (9, [532, 122, 0, 0, 533, 534, 123, 532, 532, 0, 532, 532, 535, 533]), (5, [0, 350, 536, 536, 536, 0, 0, 218, 307, 457, 536, 536, 536, 536]), (5, [0, 350, 347, 347, 347, 0, 0, 221, 310, 457, 347, 347, 347, 347]), (10, [537, 537, 475, 0, 476, 538, 539, 479, 480, 481, 0, 0, 540, 483]), (4, [126, 127, 460, 541, 0, 0, 128, 278, 463, 542, 460, 460, 541, 0]), (6, [0, 0, 543, 544, 331, 543, 0, 545, 546, 547, 543, 543, 548, 543]), (6, [0, 0, 543, 544, 331, 543, 0, 545, 546, 547, 543, 543, 548, 543])]
private def br_4 : List (Nat × List Nat) := [(8, [177, 0, 0, 549, 407, 180, 524, 177, 0, 550, 472, 500, 184, 551]), (5, [0, 130, 552, 552, 131, 0, 0, 553, 554, 467, 552, 134, 552, 142]), (8, [177, 0, 0, 178, 348, 180, 186, 177, 0, 181, 350, 351, 184, 352]), (11, [555, 555, 400, 0, 0, 556, 557, 403, 404, 132, 400, 0, 558, 559]), (12, [420, 420, 560, 420, 0, 0, 426, 427, 428, 420, 560, 133, 0, 561]), (9, [536, 536, 0, 0, 417, 361, 347, 562, 563, 0, 564, 565, 566, 567]), (12, [420, 420, 560, 420, 0, 0, 426, 427, 428, 420, 560, 135, 0, 561]), (3, [568, 568, 569, 0, 0, 136, 570, 571, 572, 568, 569, 139, 0, 573]), (8, [177, 0, 0, 574, 575, 180, 188, 177, 0, 576, 137, 138, 184, 507]), (9, [536, 536, 0, 0, 417, 361, 347, 562, 563, 0, 533, 533, 577, 567]), (9, [536, 536, 0, 0, 417, 361, 347, 562, 563, 0, 533, 578, 577, 567]), (8, [177, 0, 0, 178, 575, 180, 188, 177, 0, 181, 140, 141, 184, 507]), (9, [536, 536, 0, 0, 417, 361, 347, 562, 563, 0, 533, 533, 373, 567]), (9, [536, 536, 0, 0, 417, 361, 347, 562, 563, 0, 533, 578, 373, 567]), (12, [420, 420, 560, 420, 0, 0, 426, 427, 428, 420, 560, 143, 0, 579]), (3, [568, 568, 569, 0, 0, 144, 570, 571, 572, 568, 569, 148, 0, 580]), (4, [581, 581, 249, 145, 0, 0, 582, 251, 252, 147, 249, 249, 583, 0]), (11, [555, 555, 584, 0, 0, 585, 557, 586, 587, 146, 584, 0, 588, 585]), (9, [536, 536, 0, 0, 417, 589, 347, 562, 563, 0, 564, 565, 590, 591]), (9, [536, 536, 0, 0, 592, 361, 347, 562, 563, 0, 593, 594, 595, 596]), (8, [177, 0, 0, 178, 575, 180, 188, 177, 0, 181, 149, 150, 184, 507]), (9, [536, 536, 0, 0, 417, 361, 347, 562, 563, 0, 533, 533, 373, 596]), (9, [536, 536, 0, 0, 417, 361, 347, 562, 563, 0, 533, 578, 373, 596]), (5, [0, 152, 597, 597, 597, 0, 0, 598, 599, 600, 597, 597, 597, 153]), (8, [177, 0, 0, 178, 348, 180, 186, 177, 0, 181, 350, 351, 184, 352]), (12, [420, 420, 601, 420, 0, 0, 426, 427, 428, 420, 601, 601, 0, 154]), (8, [177, 0, 0, 178, 429, 180, 188, 177, 0, 181, 446, 502, 184, 602]), (3, [603, 603, 156, 0, 0, 604, 605, 606, 607, 603, 157, 162, 0, 172]), (8, [177, 0, 0, 178, 608, 180, 398, 177, 0, 181, 609, 610, 184, 611]), (8, [177, 0, 0, 178, 608, 180, 398, 177, 0, 181, 158, 610, 184, 611]), (2, [159, 612, 0, 0, 613, 614, 615, 616, 617, 618, 0, 619, 613, 613]), (9, [408, 408, 0, 0, 620, 409, 410, 411, 412, 0, 160, 621, 373, 622])]
private def br_5 : List (Nat × List Nat) := [(11, [413, 413, 400, 0, 0, 623, 624, 403, 404, 413, 400, 0, 443, 161]), (4, [469, 470, 460, 625, 0, 0, 472, 278, 463, 626, 460, 460, 625, 0]), (8, [177, 0, 0, 178, 608, 180, 398, 177, 0, 181, 163, 168, 184, 611]), (2, [164, 627, 0, 0, 628, 629, 630, 631, 632, 633, 0, 437, 628, 628]), (9, [408, 408, 0, 0, 620, 409, 410, 411, 412, 0, 165, 166, 373, 622]), (10, [503, 503, 634, 0, 635, 636, 637, 638, 639, 503, 0, 0, 635, 635]), (11, [414, 414, 400, 0, 0, 494, 495, 403, 404, 414, 400, 0, 443, 167]), (4, [469, 470, 460, 499, 0, 0, 472, 278, 463, 626, 460, 460, 499, 0]), (10, [169, 640, 634, 0, 635, 641, 642, 638, 639, 643, 0, 0, 635, 635]), (9, [408, 408, 0, 0, 620, 409, 410, 411, 412, 0, 503, 170, 373, 622]), (11, [414, 414, 400, 0, 0, 494, 495, 403, 404, 414, 400, 0, 644, 171]), (4, [497, 498, 460, 499, 0, 0, 500, 278, 463, 501, 460, 460, 499, 0]), (8, [177, 0, 0, 178, 645, 180, 398, 177, 0, 181, 646, 647, 184, 173]), (12, [648, 506, 507, 507, 0, 0, 368, 648, 648, 508, 507, 507, 0, 648])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(4651, 11284), (4651, 11668), (4651, 11540), (385, 15998), (4521, 11862), (8593, 7790), (417, 15966), (5033, 11350), (11665, 4718), (10641, 5742), (4513, 11870), (8577, 7806), (449, 15934), (449, 15420), (449, 15932), (4137, 11862), (8209, 8174), (33, 15966), (65, 16318), (321, 16062), (4649, 11350), (11281, 5102), (10257, 6126), (4129, 11870), (8193, 8190), (129, 15998), (4265, 11862), (8337, 7790), (161, 15966), (4777, 11350), (11409, 4718), (10385, 5742)]
private def lf_1 : List (Nat × Nat) := [(4257, 11870), (8321, 7806), (4619, 11700), (449, 7180), (4683, 11700), (4875, 11444), (12811, 3508), (523, 11700), (449, 3084), (587, 11700), (779, 11444), (8715, 3508), (515, 15804), (563, 7564), (547, 7564), (579, 15804), (771, 15548), (3635, 4492), (2611, 5516), (12819, 3500), (8707, 7612), (643, 15484), (555, 11732), (643, 15740), (3, 16380), (43, 12244), (51, 8140), (35, 16348), (67, 15804), (131, 15996), (259, 16124), (3123, 5068)]
private def lf_2 : List (Nat × Nat) := [(2099, 6092), (4131, 12252), (8195, 8188), (4643, 3468), (4651, 11732), (139, 11892), (193, 7180), (193, 7950), (193, 3084), (193, 3854), (193, 7710), (555, 3092), (193, 7196), (555, 3476), (555, 3348), (193, 7708), (555, 7572), (555, 11348), (4747, 11380), (555, 11604), (555, 15828), (515, 15868), (531, 7660), (547, 15836), (771, 15612), (3603, 4588), (2579, 5612), (4627, 3564), (8707, 7676), (43, 11860), (19, 8172), (3091, 5100)]
private def lf_3 : List (Nat × Nat) := [(2067, 6124), (4115, 4076), (563, 7628), (3635, 4556), (2611, 5580), (4643, 11356), (4131, 11868), (651, 3092), (4651, 3476), (651, 3348), (651, 7188), (651, 11380), (651, 11636), (651, 15476), (4627, 3532), (4115, 4044), (4643, 11740), (129, 16254), (8337, 8046), (193, 16190), (11409, 4974), (10385, 5998), (8321, 8062), (4619, 11572), (4683, 11572), (4747, 11572), (12811, 3380), (49, 8014), (33, 16222), (65, 16190), (3121, 4942), (2097, 5966)]
private def lf_4 : List (Nat × Nat) := [(8193, 8062), (523, 11572), (587, 11572), (651, 11572), (8715, 3380), (515, 15676), (563, 7436), (547, 7436), (579, 15676), (643, 15676), (3635, 4364), (2611, 5388), (12819, 3372), (8707, 7484), (771, 15484), (3, 16252), (43, 12116), (51, 8012), (35, 16220), (67, 15676), (131, 16252), (259, 15996), (3123, 4940), (2099, 5964), (4131, 12124), (8195, 8060), (4643, 3340), (4651, 11604), (267, 11892), (4651, 11348), (515, 15484), (8723, 7276)]
private def lf_5 : List (Nat × Nat) := [(547, 15452), (11795, 4204), (10771, 5228), (8707, 7292), (3, 15484), (8211, 7276), (35, 15452), (131, 15484), (259, 15484), (11283, 4204), (10259, 5228), (4131, 11356), (8195, 7292), (579, 15420), (8657, 7726), (961, 15422), (11729, 4654), (10705, 5678), (8641, 7742), (8657, 7724), (961, 15390), (11729, 4652), (10705, 5676), (8641, 7740), (67, 15420), (67, 15932), (4619, 11380), (547, 7180), (12811, 3188), (433, 7758), (449, 15902), (929, 15454)]
private def lf_6 : List (Nat × Nat) := [(3505, 4686), (2481, 5710), (8609, 7758), (579, 7180), (579, 7564), (579, 7436), (523, 11380), (4643, 3084), (12819, 3180), (779, 11380), (8715, 3188), (3, 15996), (4139, 11860), (8211, 7788), (35, 15964), (11283, 4716), (10259, 5740), (8195, 7804), (523, 15476), (579, 3084), (555, 15444), (579, 3468), (579, 3340), (8715, 7284), (457, 11798), (433, 3662), (3505, 590), (2481, 1614), (8609, 3662), (779, 15476), (457, 15894), (969, 11286)]
private def lf_7 : List (Nat × Nat) := [(449, 15388), (433, 3590), (571, 3076), (8601, 3686), (433, 3654), (571, 3460), (571, 3332), (433, 3588), (8601, 7782), (433, 11846), (515, 15388), (547, 15388), (579, 15388), (643, 15388), (771, 15388), (3587, 12316), (2563, 13340), (4643, 11292), (433, 7694), (563, 7180), (433, 7692), (563, 15372), (4619, 11316), (8787, 7212), (8771, 7228), (8771, 7612), (8771, 7484), (8739, 7180), (4683, 11316), (4747, 11316), (4875, 11316), (433, 15950)]
private def lf_8 : List (Nat × Nat) := [(1465, 518), (5545, 8790), (9625, 614), (1465, 582), (571, 388), (571, 260), (1465, 516), (5545, 10838), (9625, 4710), (1465, 8774), (3457, 12926), (3489, 12894), (3521, 12316), (7585, 8798), (3505, 4622), (3505, 4620), (3505, 12878), (3, 15900), (59, 3588), (51, 3588), (35, 15900), (67, 15900), (131, 15900), (259, 15900), (4131, 11804), (8227, 3588), (3123, 4620), (11347, 4652), (3473, 12910), (12193, 4126), (4651, 3092), (8739, 7196)]
private def lf_9 : List (Nat × Nat) := [(12193, 4190), (4651, 3348), (12241, 4142), (3123, 12300), (2099, 5644), (10323, 5676), (2099, 13324), (3473, 4718), (11681, 4638), (11681, 4124), (11681, 4702), (11681, 4636), (2489, 1542), (571, 1028), (6569, 9814), (10649, 1638), (2489, 1606), (571, 1412), (571, 1284), (2489, 1540), (10649, 5734), (2489, 9798), (2489, 518), (6569, 8790), (10649, 614), (2489, 582), (2489, 516), (10649, 4710), (2489, 8774), (1539, 12316), (2481, 5646), (2481, 5644)]
private def lf_10 : List (Nat × Nat) := [(2595, 13340), (2627, 13340), (6691, 9244), (2449, 5742), (10657, 5662), (10787, 5148), (10657, 5726), (2961, 5230), (2481, 13902), (1539, 14364), (5643, 10292), (12681, 3702), (8609, 7694), (8609, 7180), (8609, 7692), (4139, 11796), (8275, 7212), (8275, 7596), (8275, 7468), (8275, 7724), (51, 7180), (51, 7564), (51, 7436), (51, 7692), (51, 15884), (3075, 12828), (3107, 12828), (3139, 12828), (7203, 8732), (441, 3588), (449, 15900), (8609, 3588)]
private def lf_11 : List (Nat × Nat) := [(5163, 8724), (10137, 102), (1083, 516), (1083, 2564), (10137, 4198), (1083, 8708), (3969, 12414), (12177, 4206), (4001, 12382), (8097, 8286), (515, 15420), (1027, 12828), (1059, 12828), (1091, 12828), (5155, 8732), (11299, 4124), (11299, 4636), (539, 11364), (3091, 4204), (539, 11748), (539, 11620), (3091, 4716), (539, 15460), (441, 11846), (953, 11334), (8609, 7774), (10323, 5164), (10323, 5548), (10323, 5420), (2051, 13884), (2083, 13852), (2115, 13884)]
private def lf_12 : List (Nat × Nat) := [(6179, 9756), (10307, 5180), (2099, 5132), (12811, 3124), (643, 15420), (771, 15420), (3587, 12348), (2563, 13372), (6659, 9276), (8707, 7228), (523, 11316), (2099, 1036), (587, 11316), (651, 11316), (779, 11316), (8715, 3124), (425, 11862), (433, 7180), (937, 11350), (12819, 3116), (11153, 5230), (2099, 13836), (2099, 9740), (2067, 13868), (2131, 13868), (555, 7188), (539, 3076), (539, 11300), (539, 3460), (539, 3332), (539, 15396), (547, 7196)]
private def lf_13 : List (Nat × Nat) := [(4643, 3100), (8707, 7196), (531, 15404), (3603, 12332), (2579, 13356), (4627, 11308), (8707, 7180), (8259, 7228), (8259, 7612), (8259, 7484), (8259, 7740), (8227, 7180), (13193, 3190), (523, 15380), (555, 15380), (587, 15380), (651, 15380), (779, 15380), (433, 3084), (3505, 12), (2481, 1036), (8609, 3084), (1417, 518), (1547, 12308), (1417, 614), (1417, 582), (1547, 388), (1547, 260), (1417, 516), (1547, 14356), (563, 3084), (2611, 1036)]
private def lf_14 : List (Nat × Nat) := [(8739, 3084), (3619, 12316), (3651, 12316), (11811, 4124), (3985, 4206), (3465, 518), (2571, 12308), (3465, 614), (3465, 582), (2571, 388), (2571, 260), (3465, 516), (2571, 1028), (2571, 13332), (1571, 14364), (1603, 14364), (2571, 1412), (2571, 1284), (2441, 1542), (2441, 1638), (2441, 1606), (2441, 1540), (6561, 9822), (433, 11854), (3505, 8782), (2481, 9806), (12673, 3710)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 174 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 174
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

private def g_s1 : Graph := extend g_0 13 0

private def g_s2 : Graph := extend g_s1 8 6

private def g_s3 : Graph := extend g_s2 5 7

private def g_s4 : Graph := extend g_s3 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 5 (extend g_s4 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 13 (extend g_s4 7 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 15998) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_0
  · exact good_sound (a := 4265) (b := 11862) sub' (by decide)
  · exact good_sound (a := 8337) (b := 7790) sub' (by decide)
  · exact good_sound (a := 161) (b := 15966) sub' (by decide)
  · exact sound deg 6 13 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4777) (b := 11350) sub' (by decide)
  · exact good_sound (a := 11409) (b := 4718) sub' (by decide)
  · exact good_sound (a := 10385) (b := 5742) sub' (by decide)
  · exact good_sound (a := 4257) (b := 11870) sub' (by decide)
  · exact good_sound (a := 8321) (b := 7806) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 4137) (b := 11862) sub' (by decide)
  · exact good_sound (a := 8209) (b := 8174) sub' (by decide)
  · exact good_sound (a := 33) (b := 15966) sub' (by decide)
  · exact good_sound (a := 65) (b := 16318) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 321) (b := 16062) sub' (by decide)
  · exact good_sound (a := 4649) (b := 11350) sub' (by decide)
  · exact good_sound (a := 11281) (b := 5102) sub' (by decide)
  · exact good_sound (a := 10257) (b := 6126) sub' (by decide)
  · exact good_sound (a := 4129) (b := 11870) sub' (by decide)
  · exact good_sound (a := 8193) (b := 8190) sub' (by decide)

private def g_s5 : Graph := extend g_s2 5 8

private def g_s6 : Graph := extend g_s5 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 31 (extend g_s6 12 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4619) (b := 11572) sub' (by decide)
  · exact good_sound (a := 4619) (b := 11572) sub' (by decide)
  · exact good_sound (a := 449) (b := 7180) sub' (by decide)
  · exact good_sound (a := 4619) (b := 11572) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4683) (b := 11572) sub' (by decide)
  · exact good_sound (a := 4747) (b := 11572) sub' (by decide)
  · exact sound deg 6 31 _ sub' cert_2
  · exact good_sound (a := 4619) (b := 11572) sub' (by decide)
  · exact good_sound (a := 449) (b := 7180) sub' (by decide)
  · exact good_sound (a := 449) (b := 7180) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12811) (b := 3380) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 4265) (b := 11862) sub' (by decide)
  · exact good_sound (a := 8337) (b := 8046) sub' (by decide)
  · exact good_sound (a := 161) (b := 15966) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4777) (b := 11350) sub' (by decide)
  · exact good_sound (a := 11409) (b := 4974) sub' (by decide)
  · exact good_sound (a := 10385) (b := 5998) sub' (by decide)
  · exact good_sound (a := 4257) (b := 11870) sub' (by decide)
  · exact good_sound (a := 8321) (b := 8062) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 449) (b := 15934) sub' (by decide)
  · exact good_sound (a := 449) (b := 15420) sub' (by decide)
  · exact good_sound (a := 449) (b := 15420) sub' (by decide)
  · exact good_sound (a := 449) (b := 15420) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact node_5 deg sub'
  · exact good_sound (a := 449) (b := 15932) sub' (by decide)
  · exact good_sound (a := 449) (b := 15420) sub' (by decide)
  · exact good_sound (a := 449) (b := 15420) sub' (by decide)
  · exact good_sound (a := 449) (b := 15420) sub' (by decide)
  · exact good_sound (a := 449) (b := 15420) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4521) (b := 11862) sub' (by decide)
  · exact good_sound (a := 8593) (b := 7790) sub' (by decide)
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5033) (b := 11350) sub' (by decide)
  · exact good_sound (a := 11665) (b := 4718) sub' (by decide)
  · exact good_sound (a := 10641) (b := 5742) sub' (by decide)
  · exact good_sound (a := 4513) (b := 11870) sub' (by decide)
  · exact good_sound (a := 8577) (b := 7806) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 46 (extend g_0 13 1) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_0 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 69 (extend g_s7 8 4) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 8 10

private def g_s9 : Graph := extend g_s8 2 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 77 (extend g_s9 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 82 (extend g_s9 11 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 95 (extend g_s9 11 13) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3457) (b := 12926) sub' (by decide)
  · exact sound deg 4 77 _ sub' cert_5
  · exact good_sound (a := 571) (b := 3076) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3489) (b := 12894) sub' (by decide)
  · exact good_sound (a := 3521) (b := 12316) sub' (by decide)
  · exact good_sound (a := 571) (b := 3460) sub' (by decide)
  · exact good_sound (a := 571) (b := 3332) sub' (by decide)
  · exact sound deg 6 82 _ sub' cert_6
  · exact good_sound (a := 571) (b := 3076) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7585) (b := 8798) sub' (by decide)
  · exact sound deg 2 95 _ sub' cert_7

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact good_sound (a := 1465) (b := 518) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5545) (b := 8790) sub' (by decide)
  · exact good_sound (a := 9625) (b := 614) sub' (by decide)
  · exact good_sound (a := 1465) (b := 582) sub' (by decide)
  · exact good_sound (a := 571) (b := 388) sub' (by decide)
  · exact good_sound (a := 571) (b := 260) sub' (by decide)
  · exact good_sound (a := 1465) (b := 516) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5545) (b := 10838) sub' (by decide)
  · exact good_sound (a := 9625) (b := 4710) sub' (by decide)
  · exact good_sound (a := 1465) (b := 8774) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 96 (extend g_s7 8 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 112 (extend g_s7 8 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4521) (b := 11862) sub' (by decide)
  · exact sound deg 5 69 _ sub' cert_4
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact good_sound (a := 449) (b := 15388) sub' (by decide)
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5033) (b := 11350) sub' (by decide)
  · exact node_8 deg sub'
  · exact sound deg 6 96 _ sub' cert_8
  · exact good_sound (a := 4513) (b := 11870) sub' (by decide)
  · exact sound deg 2 112 _ sub' cert_9

private def g_s10 : Graph := extend g_0 13 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 114 (extend g_s10 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 118 (extend g_s10 1 10) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 130 (extend g_s11 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 131 (extend g_s11 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 134 (extend g_s11 5 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 142 (extend g_s11 5 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 130 _ sub' cert_12
  · exact good_sound (a := 10323) (b := 5164) sub' (by decide)
  · exact good_sound (a := 10323) (b := 5164) sub' (by decide)
  · exact sound deg 4 131 _ sub' cert_13
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10323) (b := 5548) sub' (by decide)
  · exact good_sound (a := 10323) (b := 5420) sub' (by decide)
  · exact good_sound (a := 10323) (b := 5676) sub' (by decide)
  · exact good_sound (a := 10323) (b := 5164) sub' (by decide)
  · exact sound deg 5 134 _ sub' cert_14
  · exact good_sound (a := 10323) (b := 5164) sub' (by decide)
  · exact sound deg 6 142 _ sub' cert_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 151 (extend g_s10 1 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 15900) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4139) (b := 11796) sub' (by decide)
  · exact sound deg 3 114 _ sub' cert_10
  · exact good_sound (a := 35) (b := 15900) sub' (by decide)
  · exact good_sound (a := 67) (b := 15900) sub' (by decide)
  · exact good_sound (a := 131) (b := 15900) sub' (by decide)
  · exact good_sound (a := 259) (b := 15900) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 118 _ sub' cert_11
  · exact node_11 deg sub'
  · exact good_sound (a := 4131) (b := 11804) sub' (by decide)
  · exact sound deg 4 151 _ sub' cert_16

private def g_s12 : Graph := extend g_0 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 156 (extend g_s12 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 157 (extend g_s12 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 162 (extend g_s12 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 172 (extend g_s12 3 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 523) (b := 15380) sub' (by decide)
  · exact good_sound (a := 523) (b := 15380) sub' (by decide)
  · exact sound deg 2 156 _ sub' cert_17
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 555) (b := 15380) sub' (by decide)
  · exact good_sound (a := 587) (b := 15380) sub' (by decide)
  · exact good_sound (a := 651) (b := 15380) sub' (by decide)
  · exact good_sound (a := 779) (b := 15380) sub' (by decide)
  · exact good_sound (a := 523) (b := 15380) sub' (by decide)
  · exact sound deg 6 157 _ sub' cert_18
  · exact sound deg 6 162 _ sub' cert_19
  · exact absurd (by decide) hn
  · exact sound deg 3 172 _ sub' cert_20

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact sound deg 6 46 _ sub' cert_3
  · exact good_sound (a := 4651) (b := 11284) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 4651) (b := 11284) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4651) (b := 11668) sub' (by decide)
  · exact good_sound (a := 4651) (b := 11540) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4651) (b := 11284) sub' (by decide)
  · exact good_sound (a := 4651) (b := 11284) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30112

theorem PEqualNP.Outside.L_lib_30112 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30112.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
