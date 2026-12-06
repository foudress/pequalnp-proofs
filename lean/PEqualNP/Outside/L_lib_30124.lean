import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30124

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 8 ∧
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
  a.testBit 7 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [193, 0, 1, 194, 35, 195, 43, 0, 0, 71, 123, 160, 196, 197]), (11, [198, 2, 199, 0, 0, 200, 34, 201, 199, 199, 199, 0, 202, 203]), (10, [204, 3, 205, 0, 18, 206, 33, 207, 205, 205, 0, 0, 208, 209]), (4, [210, 4, 211, 15, 0, 0, 0, 212, 211, 211, 211, 211, 16, 213]), (6, [0, 0, 214, 5, 214, 6, 0, 215, 214, 214, 214, 214, 9, 11]), (1, [216, 0, 0, 0, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226]), (1, [216, 0, 0, 0, 217, 7, 219, 220, 227, 222, 223, 224, 8, 226]), (12, [228, 229, 230, 229, 0, 0, 231, 229, 230, 232, 230, 230, 0, 233]), (3, [234, 235, 236, 0, 0, 237, 237, 235, 236, 238, 236, 236, 0, 239]), (1, [216, 0, 0, 0, 217, 218, 219, 220, 240, 222, 223, 224, 10, 226]), (3, [241, 242, 236, 0, 0, 243, 244, 242, 236, 245, 236, 236, 0, 246]), (1, [216, 0, 0, 0, 217, 12, 219, 220, 240, 222, 223, 224, 13, 14]), (12, [228, 229, 230, 229, 0, 0, 231, 229, 230, 232, 230, 230, 0, 247]), (3, [234, 235, 236, 0, 0, 237, 248, 235, 236, 238, 236, 236, 0, 248]), (5, [249, 250, 251, 250, 251, 0, 0, 250, 251, 252, 251, 251, 250, 0]), (1, [253, 0, 0, 0, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263]), (1, [253, 0, 0, 0, 254, 255, 256, 257, 264, 259, 260, 261, 17, 263]), (3, [265, 266, 236, 0, 0, 267, 268, 266, 236, 269, 236, 236, 0, 270]), (4, [271, 19, 211, 30, 0, 0, 0, 272, 211, 211, 211, 211, 31, 273]), (6, [0, 0, 214, 20, 214, 21, 0, 274, 214, 214, 214, 214, 24, 26]), (1, [216, 0, 0, 0, 217, 218, 219, 220, 221, 222, 275, 224, 225, 226]), (1, [216, 0, 0, 0, 217, 22, 219, 220, 227, 222, 275, 224, 23, 226]), (12, [228, 229, 230, 229, 0, 0, 276, 229, 230, 232, 230, 277, 0, 233]), (3, [234, 235, 236, 0, 0, 237, 237, 235, 236, 238, 236, 278, 0, 239]), (1, [216, 0, 0, 0, 217, 218, 219, 220, 240, 222, 275, 224, 25, 226]), (3, [241, 242, 236, 0, 0, 243, 244, 242, 236, 245, 236, 279, 0, 246]), (1, [216, 0, 0, 0, 217, 27, 219, 220, 240, 222, 275, 224, 28, 29]), (12, [228, 229, 230, 229, 0, 0, 276, 229, 230, 232, 230, 277, 0, 247]), (3, [234, 235, 236, 0, 0, 237, 248, 235, 236, 238, 236, 278, 0, 248]), (5, [249, 250, 251, 250, 251, 0, 0, 250, 251, 252, 251, 280, 250, 0]), (1, [253, 0, 0, 0, 254, 255, 256, 257, 258, 259, 281, 261, 262, 263]), (1, [253, 0, 0, 0, 254, 255, 256, 257, 264, 259, 281, 261, 32, 263])]
private def br_1 : List (Nat × List Nat) := [(3, [265, 266, 236, 0, 0, 267, 268, 266, 236, 269, 236, 282, 0, 270]), (4, [210, 283, 211, 283, 0, 0, 0, 212, 211, 211, 211, 211, 283, 213]), (4, [210, 284, 211, 284, 0, 0, 0, 212, 211, 211, 211, 211, 284, 213]), (13, [0, 285, 285, 285, 36, 285, 0, 38, 285, 285, 285, 285, 285, 0]), (12, [286, 287, 288, 287, 0, 0, 289, 287, 288, 290, 288, 288, 0, 37]), (5, [291, 292, 293, 292, 293, 0, 0, 294, 293, 293, 293, 293, 292, 0]), (12, [295, 288, 288, 288, 0, 0, 296, 39, 288, 288, 288, 288, 0, 42]), (0, [0, 0, 297, 40, 297, 297, 297, 0, 297, 297, 297, 297, 41, 297]), (1, [298, 0, 0, 0, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308]), (3, [309, 310, 311, 0, 0, 312, 313, 310, 311, 314, 311, 311, 0, 315]), (5, [291, 292, 316, 292, 316, 0, 0, 294, 316, 316, 316, 316, 292, 0]), (13, [0, 317, 317, 317, 317, 317, 0, 44, 317, 317, 317, 317, 317, 0]), (5, [45, 318, 318, 318, 318, 0, 0, 59, 318, 318, 318, 318, 318, 0]), (4, [46, 319, 320, 319, 0, 0, 0, 47, 320, 320, 320, 320, 319, 58]), (6, [0, 0, 321, 322, 321, 323, 0, 324, 321, 321, 321, 321, 325, 249]), (6, [0, 0, 321, 48, 321, 50, 0, 324, 321, 321, 321, 321, 55, 249]), (1, [216, 0, 0, 0, 217, 326, 49, 220, 327, 222, 328, 329, 330, 331]), (0, [0, 0, 301, 301, 301, 301, 332, 0, 301, 301, 301, 301, 301, 301]), (11, [333, 334, 335, 0, 0, 336, 336, 51, 335, 335, 335, 0, 337, 336]), (12, [228, 229, 338, 229, 0, 0, 52, 229, 338, 232, 338, 338, 0, 339]), (0, [0, 0, 340, 53, 340, 340, 332, 0, 340, 340, 340, 340, 54, 340]), (1, [216, 0, 0, 0, 341, 300, 301, 302, 327, 304, 342, 343, 344, 308]), (3, [234, 310, 345, 0, 0, 312, 313, 310, 345, 314, 345, 345, 0, 315]), (3, [241, 242, 345, 0, 0, 346, 56, 242, 345, 245, 345, 345, 0, 347]), (0, [0, 0, 348, 57, 348, 348, 332, 0, 348, 348, 348, 348, 313, 348]), (1, [216, 0, 0, 0, 341, 326, 301, 302, 327, 304, 349, 350, 351, 308]), (6, [0, 0, 249, 352, 249, 353, 0, 324, 249, 249, 249, 249, 354, 249]), (0, [0, 0, 355, 60, 355, 62, 355, 0, 355, 355, 355, 355, 68, 356]), (1, [61, 0, 0, 0, 299, 357, 301, 302, 327, 304, 305, 306, 358, 308]), (6, [0, 0, 216, 216, 216, 216, 0, 324, 216, 216, 216, 216, 216, 216]), (12, [63, 297, 338, 297, 0, 0, 340, 297, 338, 359, 338, 338, 0, 360]), (3, [64, 361, 345, 0, 0, 66, 348, 361, 345, 362, 345, 345, 0, 363])]
private def br_2 : List (Nat × List Nat) := [(6, [0, 0, 234, 65, 234, 234, 0, 324, 234, 234, 234, 234, 241, 234]), (1, [216, 0, 0, 0, 299, 364, 301, 302, 327, 304, 305, 306, 365, 308]), (6, [0, 0, 366, 67, 366, 228, 0, 324, 366, 366, 366, 366, 367, 368]), (1, [216, 0, 0, 0, 299, 364, 301, 302, 327, 304, 305, 306, 365, 308]), (3, [69, 310, 345, 0, 0, 369, 313, 310, 345, 314, 345, 345, 0, 315]), (6, [0, 0, 234, 70, 234, 234, 0, 324, 234, 234, 234, 234, 241, 234]), (1, [216, 0, 0, 0, 299, 357, 301, 302, 327, 304, 305, 306, 370, 308]), (9, [371, 0, 0, 372, 72, 373, 87, 374, 375, 0, 95, 112, 376, 377]), (4, [378, 73, 211, 85, 0, 0, 0, 379, 380, 380, 381, 382, 86, 383]), (13, [0, 384, 385, 385, 74, 385, 0, 76, 385, 84, 385, 385, 385, 0]), (12, [386, 387, 387, 387, 0, 0, 388, 387, 389, 290, 390, 391, 0, 75]), (5, [392, 393, 293, 394, 395, 0, 0, 396, 395, 395, 397, 398, 394, 0]), (12, [399, 400, 389, 389, 0, 0, 401, 77, 389, 80, 389, 389, 0, 83]), (0, [0, 0, 297, 78, 402, 402, 402, 0, 402, 402, 403, 404, 79, 402]), (11, [405, 406, 406, 0, 0, 407, 408, 406, 335, 335, 406, 0, 409, 410]), (3, [411, 310, 412, 0, 0, 413, 414, 310, 415, 314, 416, 417, 0, 418]), (0, [0, 0, 359, 81, 419, 359, 419, 0, 419, 419, 420, 421, 82, 359]), (11, [405, 406, 406, 0, 0, 407, 408, 406, 335, 335, 406, 0, 422, 410]), (3, [411, 310, 412, 0, 0, 413, 414, 310, 415, 314, 416, 417, 0, 418]), (5, [392, 393, 316, 394, 423, 0, 0, 396, 423, 423, 424, 425, 394, 0]), (11, [426, 427, 427, 0, 0, 428, 429, 427, 335, 335, 427, 0, 430, 431]), (11, [432, 433, 433, 0, 0, 434, 435, 433, 335, 335, 433, 0, 436, 437]), (3, [438, 266, 439, 0, 0, 440, 441, 266, 442, 269, 443, 444, 0, 445]), (13, [0, 446, 447, 447, 447, 447, 0, 88, 447, 92, 447, 447, 447, 0]), (4, [89, 448, 211, 449, 0, 0, 0, 90, 211, 211, 211, 211, 449, 91]), (6, [0, 0, 450, 451, 452, 453, 0, 454, 455, 455, 456, 457, 458, 459]), (0, [0, 0, 332, 460, 419, 461, 462, 0, 462, 462, 420, 421, 463, 464]), (0, [0, 0, 465, 466, 419, 467, 468, 0, 468, 468, 420, 421, 469, 465]), (4, [93, 448, 211, 449, 0, 0, 0, 94, 211, 211, 211, 211, 449, 470]), (6, [0, 0, 214, 451, 471, 453, 0, 454, 455, 455, 472, 473, 458, 459]), (0, [0, 0, 474, 460, 474, 461, 462, 0, 462, 462, 474, 474, 463, 464]), (11, [475, 96, 199, 0, 0, 476, 111, 477, 478, 478, 478, 0, 479, 480])]
private def br_3 : List (Nat × List Nat) := [(4, [481, 97, 211, 108, 0, 0, 0, 482, 381, 381, 381, 381, 109, 483]), (10, [484, 98, 485, 0, 103, 486, 487, 488, 489, 489, 0, 0, 490, 491]), (6, [0, 0, 214, 99, 472, 100, 0, 492, 472, 472, 472, 472, 101, 102]), (2, [493, 494, 0, 0, 495, 496, 497, 494, 498, 498, 0, 499, 500, 501]), (2, [493, 494, 0, 0, 495, 502, 502, 494, 498, 498, 0, 499, 503, 501]), (2, [493, 494, 0, 0, 495, 496, 503, 494, 498, 498, 0, 499, 503, 501]), (2, [493, 494, 0, 0, 495, 502, 504, 494, 498, 498, 0, 499, 503, 504]), (6, [0, 0, 214, 104, 472, 105, 0, 505, 472, 472, 472, 472, 106, 107]), (2, [493, 494, 0, 0, 495, 496, 497, 494, 498, 498, 0, 499, 500, 501]), (2, [493, 494, 0, 0, 495, 502, 502, 494, 498, 498, 0, 499, 503, 501]), (2, [493, 494, 0, 0, 495, 496, 503, 494, 498, 498, 0, 499, 503, 501]), (2, [493, 494, 0, 0, 495, 502, 504, 494, 498, 498, 0, 499, 503, 504]), (2, [506, 507, 0, 0, 508, 509, 510, 507, 498, 498, 0, 511, 512, 513]), (2, [506, 507, 0, 0, 508, 509, 510, 507, 514, 514, 0, 511, 110, 513]), (3, [515, 266, 516, 0, 0, 517, 518, 266, 519, 519, 519, 519, 0, 520]), (4, [481, 521, 211, 522, 0, 0, 0, 482, 381, 381, 381, 381, 522, 483]), (11, [523, 113, 199, 0, 0, 524, 122, 525, 526, 526, 478, 0, 527, 528]), (4, [529, 114, 211, 119, 0, 0, 0, 530, 382, 382, 381, 382, 120, 531]), (6, [0, 0, 214, 115, 473, 116, 0, 532, 473, 473, 472, 473, 117, 118]), (10, [533, 534, 534, 0, 535, 536, 537, 534, 485, 485, 0, 0, 538, 539]), (10, [533, 534, 534, 0, 535, 540, 540, 534, 485, 485, 0, 0, 541, 539]), (10, [533, 534, 534, 0, 535, 536, 541, 534, 485, 485, 0, 0, 541, 539]), (10, [533, 534, 534, 0, 535, 540, 542, 534, 485, 485, 0, 0, 541, 542]), (10, [543, 544, 544, 0, 545, 546, 547, 544, 485, 485, 0, 0, 548, 549]), (3, [550, 266, 551, 0, 0, 552, 553, 266, 554, 269, 555, 121, 0, 556]), (10, [543, 544, 544, 0, 557, 546, 547, 544, 558, 558, 0, 0, 559, 549]), (4, [529, 560, 211, 561, 0, 0, 0, 530, 382, 382, 381, 382, 561, 531]), (11, [562, 124, 199, 0, 0, 563, 159, 564, 199, 199, 199, 0, 565, 566]), (10, [567, 125, 205, 0, 136, 568, 158, 569, 205, 205, 0, 0, 570, 571]), (6, [0, 0, 214, 126, 214, 127, 0, 572, 214, 214, 214, 214, 130, 132]), (1, [216, 0, 0, 0, 573, 218, 574, 220, 575, 222, 223, 224, 225, 226]), (1, [216, 0, 0, 0, 573, 128, 574, 220, 576, 222, 223, 224, 129, 226])]
private def br_4 : List (Nat × List Nat) := [(12, [228, 229, 230, 229, 0, 0, 577, 229, 230, 232, 230, 230, 0, 233]), (3, [234, 235, 578, 0, 0, 579, 580, 235, 578, 238, 578, 578, 0, 239]), (1, [216, 0, 0, 0, 573, 218, 574, 220, 581, 222, 223, 224, 131, 226]), (3, [241, 242, 578, 0, 0, 243, 580, 242, 578, 245, 578, 578, 0, 246]), (1, [216, 0, 0, 0, 573, 133, 574, 220, 581, 222, 223, 224, 134, 135]), (12, [228, 229, 230, 229, 0, 0, 577, 229, 230, 232, 230, 230, 0, 582]), (3, [234, 235, 578, 0, 0, 579, 580, 235, 578, 238, 578, 578, 0, 583]), (5, [249, 250, 251, 250, 251, 0, 0, 250, 251, 252, 251, 251, 250, 0]), (13, [0, 584, 584, 584, 137, 584, 0, 140, 584, 584, 153, 585, 584, 0]), (12, [286, 287, 586, 287, 0, 0, 289, 287, 586, 290, 138, 587, 0, 139]), (1, [588, 0, 0, 0, 589, 230, 590, 591, 592, 593, 594, 595, 596, 597]), (5, [598, 599, 293, 599, 293, 0, 0, 600, 293, 293, 293, 293, 599, 0]), (4, [601, 141, 211, 150, 0, 0, 0, 602, 211, 211, 211, 211, 151, 603]), (12, [604, 586, 586, 586, 0, 0, 605, 142, 586, 586, 146, 606, 0, 149]), (0, [0, 0, 297, 143, 297, 297, 297, 0, 297, 297, 297, 297, 144, 297]), (1, [607, 0, 0, 0, 341, 300, 301, 302, 592, 304, 608, 343, 307, 308]), (1, [607, 0, 0, 0, 341, 300, 301, 302, 592, 304, 608, 343, 145, 308]), (3, [609, 310, 610, 0, 0, 312, 313, 310, 610, 610, 610, 610, 0, 315]), (1, [611, 0, 0, 0, 612, 230, 613, 614, 592, 615, 147, 616, 148, 617]), (0, [0, 0, 332, 608, 332, 608, 332, 0, 332, 332, 332, 332, 608, 608]), (3, [609, 618, 236, 0, 0, 619, 620, 621, 236, 236, 236, 236, 0, 622]), (5, [598, 599, 316, 599, 316, 0, 0, 600, 316, 316, 316, 316, 599, 0]), (1, [253, 0, 0, 0, 623, 255, 256, 257, 624, 259, 281, 261, 262, 625]), (1, [253, 0, 0, 0, 623, 255, 256, 257, 626, 259, 281, 261, 152, 625]), (3, [265, 266, 236, 0, 0, 267, 268, 266, 236, 269, 236, 282, 0, 627]), (12, [286, 287, 586, 287, 0, 0, 289, 287, 586, 290, 154, 587, 0, 157]), (1, [588, 0, 0, 0, 628, 230, 590, 591, 592, 593, 155, 595, 156, 597]), (6, [0, 0, 214, 629, 214, 629, 0, 630, 214, 214, 214, 214, 629, 629]), (3, [631, 632, 578, 0, 0, 633, 634, 632, 578, 635, 578, 636, 0, 637]), (5, [598, 599, 293, 599, 293, 0, 0, 600, 293, 293, 293, 293, 599, 0]), (4, [638, 639, 211, 639, 0, 0, 0, 640, 211, 211, 211, 211, 639, 641]), (4, [638, 642, 211, 642, 0, 0, 0, 640, 211, 211, 211, 211, 642, 641])]
private def br_5 : List (Nat × List Nat) := [(4, [643, 161, 211, 186, 0, 0, 0, 644, 211, 211, 211, 211, 189, 645]), (13, [0, 646, 646, 646, 162, 646, 0, 166, 646, 646, 646, 178, 646, 0]), (11, [647, 163, 335, 0, 0, 648, 649, 650, 335, 335, 335, 0, 651, 652]), (1, [588, 0, 0, 0, 653, 164, 590, 591, 654, 593, 594, 595, 165, 655]), (12, [286, 287, 230, 287, 0, 0, 289, 287, 230, 290, 230, 230, 0, 656]), (3, [631, 632, 236, 0, 0, 657, 634, 632, 236, 635, 236, 236, 0, 658]), (11, [647, 167, 335, 0, 0, 659, 660, 650, 335, 335, 335, 0, 661, 662]), (12, [663, 664, 664, 664, 0, 0, 665, 168, 664, 664, 664, 172, 0, 177]), (0, [0, 0, 297, 169, 297, 297, 297, 0, 297, 297, 297, 297, 170, 297]), (1, [666, 0, 0, 0, 341, 300, 301, 302, 667, 304, 342, 343, 307, 308]), (1, [666, 0, 0, 0, 341, 300, 301, 302, 667, 304, 342, 343, 171, 308]), (3, [668, 310, 610, 0, 0, 312, 313, 310, 610, 610, 610, 610, 0, 315]), (10, [669, 670, 485, 0, 671, 672, 673, 173, 485, 485, 0, 0, 176, 674]), (1, [611, 0, 0, 0, 612, 230, 613, 614, 667, 615, 675, 174, 175, 617]), (0, [0, 0, 343, 343, 343, 343, 343, 0, 343, 343, 343, 332, 343, 343]), (3, [668, 676, 236, 0, 0, 677, 678, 679, 236, 236, 236, 236, 0, 680]), (3, [681, 676, 676, 0, 0, 682, 683, 684, 676, 676, 676, 684, 0, 685]), (5, [686, 687, 316, 687, 316, 0, 0, 688, 316, 316, 316, 316, 687, 0]), (11, [647, 179, 335, 0, 0, 428, 660, 650, 335, 335, 335, 0, 430, 431]), (12, [286, 287, 664, 287, 0, 0, 289, 287, 664, 290, 664, 180, 0, 185]), (10, [669, 670, 485, 0, 671, 672, 673, 181, 485, 485, 0, 0, 184, 674]), (1, [588, 0, 0, 0, 689, 230, 590, 591, 667, 593, 690, 182, 183, 597]), (6, [0, 0, 224, 224, 224, 224, 0, 691, 224, 224, 224, 214, 224, 224]), (3, [631, 632, 236, 0, 0, 692, 634, 632, 236, 635, 236, 236, 0, 693]), (3, [694, 695, 676, 0, 0, 682, 696, 695, 676, 697, 676, 684, 0, 685]), (5, [686, 687, 293, 687, 293, 0, 0, 688, 293, 293, 293, 293, 687, 0]), (10, [698, 699, 485, 0, 700, 701, 702, 187, 485, 485, 0, 0, 703, 704]), (1, [253, 0, 0, 0, 705, 255, 256, 257, 706, 259, 260, 188, 262, 263]), (11, [707, 261, 335, 0, 0, 708, 709, 650, 335, 335, 335, 0, 710, 711]), (3, [265, 266, 712, 0, 0, 267, 268, 266, 712, 269, 712, 190, 0, 270]), (10, [713, 714, 558, 0, 282, 715, 716, 191, 558, 558, 0, 0, 282, 717]), (1, [253, 0, 0, 0, 718, 255, 256, 257, 719, 259, 720, 192, 236, 263])]
private def br_6 : List (Nat × List Nat) := [(11, [707, 261, 199, 0, 0, 708, 709, 650, 199, 199, 199, 0, 721, 711])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5, br_6]

private def lf_0 : List (Nat × Nat) := [(129, 16254), (12457, 3926), (8353, 8030), (12449, 3934), (8321, 8062), (3205, 13178), (218, 3844), (11429, 4954), (3204, 13179), (15525, 858), (11397, 4986), (1157, 13178), (218, 1796), (9381, 4954), (1156, 13179), (13477, 858), (9349, 4986), (3221, 13162), (4330, 3860), (3220, 13163), (11413, 4970), (12459, 3924), (3284, 13099), (131, 16252), (146, 16236), (8355, 8028), (8381, 834), (130, 16252), (220, 770), (642, 15740), (1154, 13180), (2178, 14204)]
private def lf_1 : List (Nat × Nat) := [(12451, 3932), (8323, 8060), (252, 770), (4235, 12148), (4234, 12148), (226, 7948), (11445, 4938), (4746, 11636), (12427, 3956), (139, 12148), (138, 12148), (4242, 3852), (4242, 12140), (650, 11636), (8331, 3956), (253, 770), (139, 16244), (138, 16244), (8363, 8020), (205, 4882), (650, 15732), (8331, 8052), (12429, 866), (4242, 12108), (4267, 12116), (4266, 12116), (8323, 7996), (4778, 11604), (131, 7964), (12461, 850), (226, 7964), (194, 7964)]
private def lf_2 : List (Nat × Nat) := [(130, 7964), (156, 770), (642, 7452), (1154, 4892), (2178, 5916), (4322, 3868), (8323, 7964), (4252, 770), (139, 7956), (138, 7956), (234, 7956), (202, 7956), (650, 7444), (8331, 7956), (1173, 13162), (1172, 13163), (9365, 4970), (1236, 13099), (1170, 13164), (9397, 4938), (6282, 10100), (2186, 10100), (2186, 14196), (6314, 10068), (3202, 4892), (2186, 5908), (1221, 4890), (3269, 4890), (209, 16174), (4235, 12084), (4234, 12084), (8368, 7950)]
private def lf_3 : List (Nat × Nat) := [(4298, 12084), (4746, 11572), (177, 16206), (209, 7982), (12427, 3892), (176, 16207), (8368, 7951), (8368, 8015), (4234, 12149), (8368, 771), (210, 16173), (8354, 8029), (194, 16189), (130, 16253), (8368, 770), (642, 15741), (3282, 13101), (2258, 14125), (4226, 12157), (8322, 8061), (8368, 3855), (138, 16245), (8368, 3854), (8362, 8021), (202, 16181), (650, 15733), (8330, 8053), (12426, 3892), (193, 16190), (193, 7998), (193, 7966), (4267, 3860)]
private def lf_4 : List (Nat × Nat) := [(4267, 3924), (4328, 3863), (224, 7967), (192, 16191), (4320, 3871), (163, 8028), (193, 770), (3218, 13164), (2194, 14188), (4259, 3932), (8322, 8060), (12458, 3925), (224, 3847), (193, 3846), (154, 3844), (154, 12132), (154, 16228), (193, 7950), (12426, 3956), (4298, 12085), (146, 16237), (3202, 13181), (2178, 14205), (4290, 12093), (193, 3854), (171, 8020), (8330, 8052), (202, 12085), (3218, 13165), (2194, 14189), (4242, 3917), (4328, 12055)]
private def lf_5 : List (Nat × Nat) := [(224, 16159), (4320, 12063), (4266, 3925), (4266, 12117), (162, 8029), (4258, 3933), (4746, 11637), (12426, 3957), (138, 12149), (650, 11637), (8330, 3957), (162, 8028), (4227, 12156), (170, 3924), (170, 8020), (170, 12116), (170, 8021), (4258, 3932), (641, 15742), (12969, 3414), (8865, 7518), (640, 15743), (222, 768), (12961, 3422), (8833, 7550), (657, 15726), (656, 15727), (4334, 784), (4334, 3856), (4334, 2832), (8849, 7534), (721, 15662)]
private def lf_6 : List (Nat × Nat) := [(721, 15660), (4239, 9008), (4238, 9008), (4302, 9008), (8880, 7436), (5262, 9008), (6286, 9008), (689, 15694), (721, 7470), (721, 7468), (12431, 816), (688, 15695), (12431, 3888), (12431, 2864), (8880, 7439), (8880, 7438), (8880, 7503), (4238, 9073), (4238, 12145), (4238, 11121), (8880, 3335), (3206, 13177), (11430, 4953), (3270, 13113), (7302, 9081), (11398, 4985), (8880, 3343), (142, 13169), (8366, 4945), (206, 13105), (8880, 3340), (1166, 13169)]
private def lf_7 : List (Nat × Nat) := [(2190, 13169), (8334, 4977), (12462, 849), (12462, 3921), (12462, 2897), (15526, 857), (12430, 816), (12430, 3888), (12430, 2864), (3207, 9008), (3206, 9008), (154, 12068), (3270, 9008), (154, 16164), (154, 12036), (3207, 4888), (3206, 4888), (3302, 4888), (3270, 4888), (7398, 792), (11399, 4888), (143, 4880), (142, 4880), (238, 4880), (206, 4880), (4752, 3340), (1166, 4880), (2190, 4880), (8335, 4880), (705, 15678), (705, 15676), (705, 7454)]
private def lf_8 : List (Nat × Nat) := [(705, 7452), (12458, 3924), (3223, 13160), (12462, 848), (159, 9056), (704, 15679), (159, 832), (12462, 3920), (12462, 2896), (159, 13152), (159, 9024), (3222, 13161), (158, 9057), (158, 833), (158, 13153), (158, 9025), (4330, 12053), (11414, 4969), (8350, 865), (8350, 833), (8350, 4961), (4330, 12052), (12463, 848), (12463, 3920), (12463, 2896), (12970, 3413), (3713, 12670), (11937, 4446), (3712, 12671), (222, 3840), (16033, 350), (11905, 4478)]
private def lf_9 : List (Nat × Nat) := [(3729, 12654), (3728, 12655), (11921, 4462), (1665, 12670), (154, 1796), (1761, 4382), (1729, 4382), (1664, 12671), (158, 1792), (5857, 286), (9857, 4478), (3792, 12591), (135, 16248), (134, 16248), (150, 16232), (8359, 8024), (9913, 326), (154, 772), (2182, 14200), (12455, 3928), (8327, 8056), (154, 9060), (154, 13156), (154, 9028), (1744, 12591), (135, 7960), (134, 7960), (13993, 342), (230, 7960), (198, 7960), (2182, 5912), (4326, 3864)]
private def lf_10 : List (Nat × Nat) := [(8327, 7960), (218, 772), (143, 7952), (142, 7952), (238, 7952), (206, 7952), (4246, 3848), (8335, 7952), (3777, 4382), (3777, 4380), (2689, 13694), (10913, 5470), (2688, 13695), (222, 2816), (15009, 1374), (10881, 5502), (2705, 13678), (2704, 13679), (10897, 5486), (2768, 13615), (1159, 15224), (1158, 15224), (1174, 15208), (9383, 7000), (10937, 1350), (13479, 2904), (9351, 7032), (154, 10084), (154, 14180), (154, 10052), (1159, 6936), (1158, 6936)]
private def lf_11 : List (Nat × Nat) := [(15017, 1366), (1254, 6936), (1222, 6936), (5350, 2840), (9351, 6936), (143, 6928), (142, 6928), (238, 6928), (206, 6928), (6800, 1292), (1166, 6928), (8335, 6928), (1238, 2824), (2186, 1796), (5270, 2824), (2753, 5406), (2753, 5404), (3201, 13182), (11425, 4958), (3200, 13183), (15521, 862), (11393, 4990), (1153, 13182), (9377, 4958), (1152, 13183), (13473, 862), (9345, 4990), (3280, 13103), (13481, 850), (9401, 834), (1240, 770), (1272, 770)]
private def lf_12 : List (Nat × Nat) := [(11441, 4942), (4306, 3852), (9385, 4946), (11441, 846), (1273, 770), (13449, 866), (9353, 4978), (1233, 13102), (1233, 15150), (9392, 4878), (6282, 10036), (131, 16188), (210, 7948), (194, 16188), (130, 16188), (5256, 770), (642, 15676), (3202, 13116), (2178, 14140), (7298, 9020), (8323, 7948), (1201, 13134), (1233, 4910), (1200, 13135), (1169, 13166), (1168, 13167), (9360, 4975), (9392, 4879), (9392, 4943), (9392, 6926), (5256, 771), (1170, 13165)]
private def lf_13 : List (Nat × Nat) := [(1161, 13170), (4226, 3852), (131, 7948), (146, 7948), (194, 7948), (130, 7948), (642, 7436), (2178, 5900), (8322, 7948), (9392, 782), (9384, 4947), (1225, 4882), (1160, 13171), (9352, 4979), (13480, 851), (1176, 770), (8322, 7964), (5272, 770), (8330, 7956), (210, 16172), (3202, 13180), (1232, 13103), (139, 12084), (138, 12084), (4306, 12076), (202, 12084), (650, 11572), (2186, 10036), (4306, 12044), (3217, 13166), (1217, 4894), (3216, 13167)]
private def lf_14 : List (Nat × Nat) := [(11409, 4974), (3265, 4894), (2193, 14190), (2192, 14191), (10385, 5998), (2257, 14126), (2177, 14206), (2273, 5918), (2241, 14142), (2176, 14207), (6369, 1822), (10369, 6014), (6377, 786), (10424, 770), (6377, 8978), (14473, 866), (2281, 4882), (10377, 4978), (10400, 5983), (2241, 5918), (14496, 1887), (10368, 6015), (10416, 5903), (10416, 5902), (10416, 5967), (6280, 771), (6280, 770), (2185, 13170), (6280, 1799), (6280, 1798), (6280, 10103), (6280, 10087)]
private def lf_15 : List (Nat × Nat) := [(6280, 1863), (6280, 10055), (1154, 6924), (10416, 1806), (10408, 4947), (2249, 4882), (2184, 13171), (10376, 4979), (2185, 14198), (10408, 5975), (2249, 5910), (2184, 14199), (10376, 6007), (2225, 14158), (2257, 5934), (2224, 14159), (146, 16172), (1154, 15164), (2256, 14127), (4242, 12076), (4242, 12044), (139, 16180), (138, 16180), (202, 16180), (650, 15668), (2200, 1799), (2200, 1798), (14505, 1878), (2200, 10087), (2200, 1863), (2200, 14183), (2200, 10055)]
private def lf_16 : List (Nat × Nat) := [(14505, 850), (2200, 770), (2179, 5916), (2274, 5916), (2242, 5916), (6370, 1820), (10371, 5916), (6288, 1806), (2184, 1799), (2184, 1798), (2184, 10087), (2184, 1863), (2184, 10055), (210, 3852), (2184, 770), (1154, 6940), (14497, 1886)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 193 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 193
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

private def g_s1 : Graph := extend g_0 7 2

private def g_s2 : Graph := extend g_s1 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 18 (extend g_s2 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 33 (extend g_s2 10 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 13178) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_0
  · exact good_sound (a := 218) (b := 1796) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 18 _ sub' cert_1
  · exact good_sound (a := 9381) (b := 4954) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_2
  · exact good_sound (a := 1156) (b := 13179) sub' (by decide)
  · exact good_sound (a := 218) (b := 1796) sub' (by decide)
  · exact good_sound (a := 218) (b := 1796) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13477) (b := 858) sub' (by decide)
  · exact good_sound (a := 9349) (b := 4986) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 34 (extend g_s1 11 6) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3205) (b := 13178) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11429) (b := 4954) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_3
  · exact good_sound (a := 3204) (b := 13179) sub' (by decide)
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15525) (b := 858) sub' (by decide)
  · exact good_sound (a := 11397) (b := 4986) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 35 (extend g_0 7 4) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 7 6

private def g_s4 : Graph := extend g_s3 13 7

private def g_s5 : Graph := extend g_s4 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 46 (extend g_s5 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 47 (extend g_s5 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 58 (extend g_s5 4 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 46 _ sub' cert_5
  · exact good_sound (a := 193) (b := 7966) sub' (by decide)
  · exact good_sound (a := 4267) (b := 3860) sub' (by decide)
  · exact good_sound (a := 193) (b := 7966) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 47 _ sub' cert_6
  · exact good_sound (a := 4267) (b := 3860) sub' (by decide)
  · exact good_sound (a := 4267) (b := 3860) sub' (by decide)
  · exact good_sound (a := 4267) (b := 3860) sub' (by decide)
  · exact good_sound (a := 4267) (b := 3860) sub' (by decide)
  · exact good_sound (a := 193) (b := 7966) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 59 (extend g_s4 5 7) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 59 _ sub' cert_8
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)
  · exact absurd rfl hne

private def g_s6 : Graph := extend g_0 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 72 (extend g_s6 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 87 (extend g_s6 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 95 (extend g_s6 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 112 (extend g_s6 9 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 15742) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12969) (b := 3414) sub' (by decide)
  · exact sound deg 6 72 _ sub' cert_9
  · exact good_sound (a := 8865) (b := 7518) sub' (by decide)
  · exact sound deg 4 87 _ sub' cert_10
  · exact good_sound (a := 640) (b := 15743) sub' (by decide)
  · exact good_sound (a := 222) (b := 768) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 95 _ sub' cert_11
  · exact sound deg 5 112 _ sub' cert_12
  · exact good_sound (a := 12961) (b := 3422) sub' (by decide)
  · exact good_sound (a := 8833) (b := 7550) sub' (by decide)

private def g_s7 : Graph := extend g_0 7 10

private def g_s8 : Graph := extend g_s7 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 125 (extend g_s8 10 1) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 137 (extend g_s9 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 140 (extend g_s9 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 153 (extend g_s9 13 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1233) (b := 13102) sub' (by decide)
  · exact good_sound (a := 1233) (b := 13102) sub' (by decide)
  · exact good_sound (a := 1233) (b := 13102) sub' (by decide)
  · exact sound deg 3 137 _ sub' cert_14
  · exact good_sound (a := 1233) (b := 13102) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 140 _ sub' cert_15
  · exact good_sound (a := 1233) (b := 13102) sub' (by decide)
  · exact good_sound (a := 1233) (b := 13102) sub' (by decide)
  · exact sound deg 4 153 _ sub' cert_16
  · exact good_sound (a := 1233) (b := 15150) sub' (by decide)
  · exact good_sound (a := 1233) (b := 13102) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 158 (extend g_s8 10 6) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1153) (b := 13182) sub' (by decide)
  · exact sound deg 4 125 _ sub' cert_13
  · exact good_sound (a := 218) (b := 1796) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 9377) (b := 4958) sub' (by decide)
  · exact sound deg 2 158 _ sub' cert_17
  · exact good_sound (a := 1152) (b := 13183) sub' (by decide)
  · exact good_sound (a := 218) (b := 1796) sub' (by decide)
  · exact good_sound (a := 218) (b := 1796) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13473) (b := 862) sub' (by decide)
  · exact good_sound (a := 9345) (b := 4990) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 159 (extend g_s7 11 6) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3201) (b := 13182) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11425) (b := 4958) sub' (by decide)
  · exact sound deg 2 159 _ sub' cert_18
  · exact good_sound (a := 3200) (b := 13183) sub' (by decide)
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact good_sound (a := 218) (b := 3844) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15521) (b := 862) sub' (by decide)
  · exact good_sound (a := 11393) (b := 4990) sub' (by decide)

private def g_s10 : Graph := extend g_0 7 11

private def g_s11 : Graph := extend g_s10 4 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 162 (extend g_s11 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 166 (extend g_s11 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 178 (extend g_s11 13 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact sound deg 4 162 _ sub' cert_19
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 166 _ sub' cert_20
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact sound deg 6 178 _ sub' cert_21
  · exact good_sound (a := 2257) (b := 14126) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 4 186 (extend g_s10 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 5 189 (extend g_s10 4 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2193) (b := 14190) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 4330) (b := 3860) sub' (by decide)
  · exact sound deg 4 186 _ sub' cert_22
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2192) (b := 14191) sub' (by decide)
  · exact good_sound (a := 4330) (b := 3860) sub' (by decide)
  · exact good_sound (a := 4330) (b := 3860) sub' (by decide)
  · exact good_sound (a := 4330) (b := 3860) sub' (by decide)
  · exact good_sound (a := 4330) (b := 3860) sub' (by decide)
  · exact sound deg 5 189 _ sub' cert_23
  · exact good_sound (a := 10385) (b := 5998) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 12457) (b := 3926) sub' (by decide)
  · exact sound deg 5 35 _ sub' cert_4
  · exact good_sound (a := 8353) (b := 8030) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact node_7 deg sub'
  · exact node_10 deg sub'
  · exact good_sound (a := 12449) (b := 3934) sub' (by decide)
  · exact good_sound (a := 8321) (b := 8062) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30124

theorem PEqualNP.Outside.L_lib_30124 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30124.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
