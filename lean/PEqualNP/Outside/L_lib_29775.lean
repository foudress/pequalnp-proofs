import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29775

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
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
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 153, 77, 153, 0, 0, 153, 154, 155, 156, 153, 0, 157, 105, 153]), (3, [2, 158, 23, 0, 0, 34, 158, 159, 160, 161, 158, 0, 162, 55, 158]), (12, [163, 3, 164, 6, 165, 0, 0, 166, 167, 168, 8, 169, 0, 170, 14]), (9, [171, 0, 0, 172, 4, 173, 171, 171, 171, 0, 174, 175, 5, 176, 171]), (2, [177, 178, 0, 0, 0, 179, 178, 180, 181, 177, 178, 182, 183, 184, 178]), (13, [0, 185, 186, 187, 188, 188, 0, 189, 190, 191, 192, 193, 194, 0, 195]), (2, [196, 196, 0, 0, 0, 197, 196, 196, 196, 196, 196, 198, 7, 199, 196]), (13, [0, 200, 201, 202, 188, 188, 0, 203, 204, 191, 205, 193, 194, 0, 206]), (1, [207, 0, 0, 208, 9, 209, 210, 211, 212, 213, 0, 214, 215, 216, 210]), (2, [217, 217, 0, 0, 0, 218, 217, 217, 217, 217, 10, 219, 13, 220, 217]), (9, [178, 0, 0, 221, 178, 178, 222, 178, 223, 0, 11, 224, 225, 178, 222]), (10, [226, 227, 0, 0, 228, 12, 227, 229, 230, 231, 0, 232, 233, 234, 227]), (13, [0, 235, 201, 236, 237, 237, 0, 238, 239, 240, 241, 242, 194, 0, 243]), (13, [0, 244, 201, 202, 188, 188, 0, 245, 246, 247, 205, 193, 194, 0, 248]), (6, [0, 249, 15, 250, 16, 251, 0, 252, 253, 254, 255, 256, 257, 258, 0]), (9, [259, 0, 0, 260, 259, 261, 262, 259, 263, 0, 264, 265, 259, 266, 259]), (9, [262, 0, 0, 260, 17, 261, 262, 262, 262, 0, 264, 265, 18, 267, 19]), (2, [268, 178, 0, 0, 0, 269, 178, 180, 181, 268, 178, 270, 183, 271, 178]), (13, [0, 185, 186, 187, 188, 188, 0, 189, 190, 191, 192, 193, 194, 0, 195]), (13, [0, 272, 201, 273, 237, 237, 0, 274, 204, 191, 275, 242, 194, 0, 20]), (10, [21, 227, 0, 0, 276, 276, 227, 229, 230, 231, 0, 277, 233, 276, 227]), (14, [0, 0, 278, 279, 280, 280, 281, 282, 283, 284, 22, 285, 286, 280, 0]), (1, [287, 0, 0, 288, 289, 289, 210, 211, 212, 213, 0, 290, 215, 289, 210]), (9, [291, 0, 0, 24, 291, 291, 26, 291, 292, 0, 27, 293, 294, 291, 28]), (12, [163, 172, 164, 25, 165, 0, 0, 295, 167, 168, 296, 169, 0, 170, 260]), (2, [196, 221, 0, 0, 0, 197, 221, 297, 298, 196, 221, 198, 299, 199, 221]), (12, [163, 171, 164, 300, 165, 0, 0, 301, 167, 168, 222, 169, 0, 170, 262]), (10, [302, 227, 0, 0, 302, 302, 227, 302, 302, 231, 0, 303, 233, 302, 227]), (12, [163, 171, 164, 300, 165, 0, 0, 301, 167, 168, 222, 169, 0, 170, 29]), (6, [0, 304, 305, 305, 30, 306, 0, 307, 308, 254, 309, 310, 257, 311, 0]), (13, [0, 272, 201, 273, 237, 237, 0, 274, 204, 191, 275, 242, 194, 0, 31]), (10, [32, 227, 0, 0, 276, 276, 227, 229, 230, 231, 0, 277, 233, 276, 227])]
private def br_1 : List (Nat × List Nat) := [(14, [0, 0, 312, 312, 280, 280, 281, 282, 283, 284, 33, 285, 286, 280, 0]), (1, [313, 0, 0, 288, 313, 313, 210, 313, 314, 315, 0, 316, 317, 313, 210]), (12, [163, 35, 164, 38, 165, 0, 0, 166, 167, 168, 40, 318, 0, 170, 46]), (9, [171, 0, 0, 172, 36, 173, 171, 171, 171, 0, 174, 175, 37, 176, 171]), (2, [177, 178, 0, 0, 0, 179, 178, 180, 181, 177, 178, 182, 183, 184, 178]), (13, [0, 185, 186, 187, 188, 188, 0, 189, 190, 191, 192, 319, 194, 0, 195]), (2, [196, 196, 0, 0, 0, 197, 196, 196, 196, 196, 196, 198, 39, 199, 196]), (13, [0, 200, 201, 202, 188, 188, 0, 203, 204, 191, 205, 320, 194, 0, 206]), (1, [207, 0, 0, 208, 41, 209, 210, 211, 212, 213, 0, 214, 215, 216, 210]), (2, [217, 217, 0, 0, 0, 218, 217, 217, 217, 217, 42, 219, 45, 220, 217]), (9, [178, 0, 0, 221, 178, 178, 222, 178, 223, 0, 43, 224, 225, 178, 222]), (10, [226, 227, 0, 0, 228, 44, 227, 229, 230, 231, 0, 321, 233, 234, 227]), (13, [0, 235, 201, 236, 237, 237, 0, 238, 239, 240, 241, 322, 194, 0, 243]), (13, [0, 244, 201, 202, 188, 188, 0, 245, 246, 247, 205, 320, 194, 0, 248]), (6, [0, 249, 47, 250, 48, 251, 0, 252, 253, 254, 255, 256, 257, 258, 0]), (9, [259, 0, 0, 260, 259, 261, 262, 259, 263, 0, 264, 323, 259, 266, 259]), (9, [262, 0, 0, 260, 49, 261, 262, 262, 262, 0, 264, 265, 50, 267, 51]), (2, [268, 178, 0, 0, 0, 269, 178, 180, 181, 268, 178, 270, 183, 271, 178]), (13, [0, 185, 186, 187, 188, 188, 0, 189, 190, 191, 192, 319, 194, 0, 195]), (13, [0, 272, 201, 273, 237, 237, 0, 274, 204, 191, 275, 324, 194, 0, 52]), (10, [53, 227, 0, 0, 276, 276, 227, 229, 230, 231, 0, 325, 233, 276, 227]), (14, [0, 0, 278, 279, 280, 280, 281, 282, 283, 284, 54, 326, 286, 280, 0]), (1, [287, 0, 0, 288, 289, 289, 210, 211, 212, 213, 0, 327, 215, 289, 210]), (12, [163, 56, 164, 59, 165, 0, 0, 166, 167, 168, 61, 328, 0, 170, 67]), (9, [171, 0, 0, 172, 57, 173, 171, 171, 171, 0, 174, 175, 58, 176, 171]), (2, [177, 178, 0, 0, 0, 179, 178, 180, 181, 177, 178, 182, 183, 184, 178]), (5, [329, 330, 331, 332, 333, 0, 0, 334, 335, 336, 337, 338, 339, 0, 340]), (2, [196, 196, 0, 0, 0, 197, 196, 196, 196, 196, 196, 198, 60, 199, 196]), (5, [329, 341, 342, 343, 333, 0, 0, 344, 345, 336, 346, 338, 339, 0, 347]), (1, [207, 0, 0, 208, 62, 209, 210, 211, 212, 213, 0, 214, 215, 216, 210]), (2, [217, 217, 0, 0, 0, 218, 217, 217, 217, 217, 63, 219, 66, 220, 217]), (5, [329, 348, 342, 349, 350, 0, 0, 351, 352, 353, 64, 354, 339, 0, 355])]
private def br_2 : List (Nat × List Nat) := [(9, [356, 0, 0, 357, 178, 178, 356, 356, 356, 0, 65, 358, 337, 359, 356]), (10, [360, 361, 0, 0, 362, 362, 227, 363, 364, 365, 0, 366, 367, 234, 368]), (5, [329, 369, 342, 343, 333, 0, 0, 370, 371, 372, 346, 338, 339, 0, 373]), (6, [0, 249, 68, 250, 69, 251, 0, 252, 253, 254, 255, 256, 257, 258, 0]), (9, [259, 0, 0, 260, 259, 261, 262, 259, 263, 0, 264, 374, 259, 266, 259]), (9, [262, 0, 0, 260, 70, 261, 262, 262, 262, 0, 264, 265, 71, 267, 72]), (2, [268, 178, 0, 0, 0, 269, 178, 180, 181, 268, 178, 270, 183, 271, 178]), (5, [329, 330, 331, 332, 333, 0, 0, 334, 335, 336, 337, 338, 339, 0, 340]), (5, [329, 375, 342, 376, 350, 0, 0, 377, 345, 336, 356, 354, 339, 0, 73]), (13, [0, 272, 201, 273, 237, 237, 0, 274, 204, 191, 275, 324, 194, 0, 74]), (10, [75, 227, 0, 0, 276, 276, 227, 229, 230, 231, 0, 378, 233, 276, 227]), (14, [0, 0, 278, 279, 379, 379, 281, 282, 283, 284, 76, 326, 286, 280, 0]), (1, [287, 0, 0, 288, 289, 289, 210, 211, 212, 213, 0, 327, 215, 289, 210]), (9, [380, 0, 0, 78, 380, 380, 81, 380, 381, 0, 82, 86, 382, 380, 88]), (12, [163, 172, 164, 79, 165, 0, 0, 295, 167, 168, 296, 80, 0, 170, 260]), (2, [196, 221, 0, 0, 0, 197, 221, 297, 298, 196, 221, 383, 299, 199, 221]), (2, [384, 221, 0, 0, 0, 385, 221, 297, 298, 384, 221, 383, 386, 387, 221]), (12, [163, 171, 164, 300, 165, 0, 0, 301, 167, 168, 222, 388, 0, 170, 262]), (10, [389, 227, 0, 0, 389, 389, 227, 389, 389, 231, 0, 83, 233, 389, 227]), (12, [163, 174, 164, 390, 165, 0, 0, 391, 167, 168, 84, 85, 0, 170, 264]), (3, [232, 158, 303, 0, 0, 321, 158, 159, 160, 161, 158, 0, 162, 392, 158]), (2, [384, 393, 0, 0, 0, 385, 393, 394, 395, 384, 384, 396, 397, 387, 393]), (12, [163, 175, 164, 398, 165, 0, 0, 399, 167, 168, 400, 87, 0, 170, 265]), (3, [169, 158, 293, 0, 0, 318, 158, 159, 160, 161, 158, 0, 162, 328, 158]), (12, [163, 171, 164, 300, 165, 0, 0, 301, 167, 168, 222, 388, 0, 170, 89]), (6, [0, 401, 402, 402, 90, 306, 0, 403, 404, 254, 405, 402, 257, 311, 0]), (4, [406, 407, 408, 409, 0, 0, 91, 410, 411, 412, 413, 414, 0, 415, 98]), (13, [0, 272, 416, 273, 237, 237, 0, 274, 417, 92, 275, 324, 194, 0, 94]), (10, [418, 227, 0, 0, 419, 419, 227, 229, 230, 231, 0, 93, 233, 419, 227]), (3, [420, 158, 421, 0, 0, 325, 158, 159, 160, 161, 158, 0, 162, 422, 158]), (10, [95, 227, 0, 0, 276, 276, 227, 229, 230, 231, 0, 97, 233, 276, 227]), (14, [0, 0, 423, 423, 280, 280, 281, 282, 283, 284, 96, 423, 286, 280, 0])]
private def br_3 : List (Nat × List Nat) := [(1, [424, 0, 0, 425, 424, 424, 210, 424, 426, 427, 0, 428, 429, 424, 210]), (3, [277, 158, 277, 0, 0, 325, 158, 159, 160, 161, 158, 0, 162, 422, 158]), (13, [0, 272, 416, 273, 237, 237, 0, 274, 417, 99, 275, 324, 194, 0, 101]), (10, [418, 227, 0, 0, 419, 419, 227, 229, 230, 231, 0, 100, 233, 419, 227]), (3, [420, 158, 421, 0, 0, 325, 158, 159, 160, 161, 158, 0, 162, 422, 158]), (10, [102, 227, 0, 0, 276, 276, 227, 229, 230, 231, 0, 104, 233, 276, 227]), (14, [0, 0, 423, 423, 430, 280, 281, 282, 283, 284, 103, 423, 286, 280, 0]), (1, [424, 0, 0, 425, 424, 424, 210, 424, 426, 427, 0, 428, 429, 424, 210]), (3, [277, 158, 277, 0, 0, 325, 158, 159, 160, 161, 158, 0, 162, 422, 158]), (5, [431, 106, 342, 110, 350, 0, 0, 432, 345, 336, 112, 123, 339, 0, 127]), (9, [375, 0, 0, 433, 107, 109, 375, 375, 375, 0, 434, 435, 330, 436, 375]), (2, [437, 178, 0, 0, 0, 108, 437, 437, 437, 437, 178, 438, 341, 439, 437]), (12, [440, 179, 164, 197, 165, 0, 0, 441, 167, 442, 218, 385, 0, 443, 269]), (12, [163, 173, 164, 444, 165, 0, 0, 445, 167, 168, 446, 447, 0, 170, 261]), (2, [349, 349, 0, 0, 0, 111, 349, 349, 349, 349, 349, 448, 343, 449, 349]), (12, [163, 179, 164, 197, 165, 0, 0, 450, 167, 168, 218, 385, 0, 170, 269]), (1, [451, 0, 0, 452, 113, 119, 451, 451, 451, 451, 0, 453, 454, 455, 451]), (2, [456, 456, 0, 0, 0, 114, 456, 456, 456, 456, 115, 457, 346, 458, 456]), (12, [163, 459, 164, 197, 165, 0, 0, 460, 461, 462, 218, 385, 0, 170, 463]), (9, [356, 0, 0, 357, 178, 178, 356, 356, 356, 0, 116, 464, 337, 359, 356]), (12, [163, 459, 164, 196, 165, 0, 0, 460, 461, 462, 117, 384, 0, 170, 463]), (10, [465, 361, 0, 0, 362, 362, 227, 363, 364, 365, 0, 118, 367, 234, 368]), (3, [466, 466, 466, 0, 0, 321, 466, 466, 466, 466, 158, 0, 467, 366, 466]), (2, [456, 456, 0, 0, 0, 120, 456, 456, 456, 456, 121, 457, 346, 458, 456]), (12, [163, 179, 164, 197, 165, 0, 0, 450, 167, 168, 209, 385, 0, 170, 269]), (9, [356, 0, 0, 357, 178, 178, 356, 356, 356, 0, 122, 464, 337, 359, 356]), (12, [163, 174, 164, 197, 165, 0, 0, 391, 167, 168, 209, 385, 0, 170, 264]), (3, [468, 468, 468, 0, 0, 124, 468, 468, 468, 468, 468, 0, 469, 354, 468]), (2, [470, 470, 0, 0, 0, 125, 470, 470, 470, 470, 470, 126, 471, 472, 470]), (12, [163, 182, 164, 198, 165, 0, 0, 473, 167, 168, 219, 318, 0, 170, 270]), (12, [163, 182, 164, 198, 165, 0, 0, 473, 167, 168, 219, 318, 0, 170, 270]), (6, [0, 474, 128, 475, 129, 152, 0, 476, 477, 478, 479, 480, 257, 481, 0])]
private def br_4 : List (Nat × List Nat) := [(9, [482, 0, 0, 483, 482, 482, 484, 482, 485, 0, 486, 487, 488, 489, 482]), (10, [130, 227, 0, 0, 368, 368, 227, 229, 230, 231, 0, 140, 233, 142, 227]), (14, [0, 0, 490, 491, 379, 379, 281, 492, 493, 494, 131, 495, 286, 132, 0]), (1, [496, 0, 0, 497, 498, 498, 210, 211, 212, 213, 0, 499, 215, 500, 210]), (12, [501, 502, 164, 503, 165, 0, 0, 504, 167, 168, 505, 506, 0, 170, 133]), (4, [507, 508, 408, 509, 0, 0, 134, 510, 411, 412, 511, 512, 0, 415, 137]), (9, [484, 0, 0, 483, 135, 261, 484, 484, 484, 0, 486, 487, 340, 489, 136]), (2, [513, 178, 0, 0, 0, 269, 178, 180, 181, 513, 178, 514, 183, 515, 178]), (13, [0, 272, 516, 517, 518, 518, 0, 274, 519, 418, 275, 520, 521, 0, 522]), (9, [484, 0, 0, 483, 138, 261, 484, 484, 484, 0, 486, 487, 340, 489, 139]), (2, [513, 178, 0, 0, 0, 269, 178, 180, 181, 513, 178, 514, 183, 515, 178]), (13, [0, 272, 516, 517, 518, 518, 0, 274, 519, 418, 275, 520, 521, 0, 522]), (3, [523, 158, 523, 0, 0, 141, 158, 159, 160, 161, 158, 0, 162, 378, 158]), (12, [163, 524, 164, 390, 165, 0, 0, 525, 167, 168, 321, 318, 0, 170, 325]), (14, [0, 0, 490, 526, 379, 379, 281, 492, 493, 494, 143, 527, 286, 144, 0]), (1, [496, 0, 0, 497, 498, 498, 210, 211, 212, 213, 0, 499, 215, 500, 210]), (12, [501, 502, 164, 503, 165, 0, 0, 504, 167, 168, 505, 506, 0, 170, 145]), (4, [507, 508, 408, 509, 0, 0, 146, 510, 411, 412, 511, 512, 0, 415, 149]), (9, [484, 0, 0, 483, 147, 261, 484, 484, 484, 0, 486, 487, 340, 489, 148]), (2, [513, 178, 0, 0, 0, 269, 178, 180, 181, 513, 178, 514, 183, 515, 178]), (13, [0, 272, 416, 273, 528, 528, 0, 274, 417, 529, 530, 324, 531, 0, 532]), (9, [484, 0, 0, 483, 150, 261, 484, 484, 484, 0, 486, 487, 340, 489, 151]), (2, [513, 178, 0, 0, 0, 269, 178, 180, 181, 513, 178, 514, 183, 515, 178]), (13, [0, 272, 416, 273, 528, 528, 0, 274, 417, 529, 530, 324, 531, 0, 532]), (12, [533, 534, 164, 535, 165, 0, 0, 536, 167, 168, 537, 538, 0, 539, 251])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(8629, 19530), (8501, 20170), (8885, 19786), (8629, 20042), (8629, 23626), (8629, 17482), (8501, 18122), (8885, 17738), (8629, 17994), (8629, 21578), (4501, 27754), (4116, 28651), (4112, 28655), (4500, 27754), (4372, 28395), (4628, 28139), (6160, 18383), (12693, 19562), (4118, 17345), (4118, 27625), (4118, 25569), (4118, 28649), (4118, 27617), (4118, 25537), (5146, 17349), (8881, 17478), (5146, 25573), (9009, 17606), (8881, 17734), (5146, 27621), (8881, 21574), (5146, 25541)]
private def lf_1 : List (Nat × Nat) := [(8246, 21441), (8244, 24523), (8248, 21441), (8240, 24527), (8374, 21313), (8500, 24267), (8756, 19915), (9268, 21441), (10288, 22479), (12336, 20431), (24630, 5057), (4120, 18375), (4120, 26599), (4120, 28647), (4120, 26567), (9274, 21445), (8244, 20427), (8248, 22471), (9402, 21317), (8500, 20171), (9272, 21447), (25658, 5061), (5140, 17347), (5140, 27627), (5140, 25571), (8629, 16450), (8501, 17090), (8885, 16706), (8629, 16962), (5140, 27619), (8629, 20546), (5140, 25539)]
private def lf_2 : List (Nat × Nat) := [(5144, 17351), (5144, 25575), (5144, 27623), (5144, 25543), (9145, 17478), (5140, 17345), (9137, 17478), (11185, 17478), (13233, 17478), (5777, 26734), (8629, 17474), (5136, 27631), (8501, 18114), (8885, 17730), (8629, 17986), (7184, 17359), (8629, 21570), (13969, 18542), (8242, 20429), (8248, 18375), (8240, 20431), (8370, 20301), (8498, 20173), (8754, 19917), (9264, 19407), (10288, 18383), (24626, 4045), (8242, 24525), (8370, 24397), (8498, 24269), (8754, 24013), (24626, 8141)]
private def lf_3 : List (Nat × Nat) := [(20885, 11370), (20631, 10344), (20631, 8288), (20757, 12010), (21141, 11626), (20885, 11882), (20631, 11368), (20631, 10336), (8375, 4160), (20631, 8256), (21137, 10348), (20502, 11241), (20502, 9185), (20502, 961), (21393, 10348), (20502, 12265), (20502, 11233), (29585, 2156), (20502, 9153), (21530, 965), (21530, 9189), (21530, 11237), (21530, 9157), (8246, 17345), (8248, 17345), (8374, 17217), (9268, 17345), (25650, 3021), (27698, 973), (24628, 4043), (24632, 1987), (24624, 4047)]
private def lf_4 : List (Nat × Nat) := [(8375, 16448), (8501, 17088), (8375, 17216), (8375, 16960), (26672, 1999), (8375, 20544), (25652, 963), (25652, 3019), (24626, 3021), (26674, 973), (8881, 17486), (9137, 17486), (11185, 17486), (13233, 17486), (4246, 27497), (5140, 27625), (9017, 17606), (8889, 17734), (9145, 21574), (4120, 17345), (4246, 17217), (10161, 16462), (12209, 16462), (25521, 1102), (25521, 76), (21137, 8288), (25393, 1230), (25265, 1358), (25521, 1100), (21137, 10336), (21137, 8256), (9395, 16460)]
private def lf_5 : List (Nat × Nat) := [(8371, 17484), (8627, 17484), (8883, 17484), (10419, 17484), (12467, 17484), (6160, 26607), (10288, 21441), (10288, 22471), (7184, 25583), (10288, 18375), (23441, 8300), (10288, 17345), (23570, 9197), (26672, 1987), (25652, 3011), (6160, 26575), (437, 25674), (54, 21441), (52, 32715), (56, 21441), (48, 32719), (182, 21313), (308, 32459), (564, 28107), (1076, 21441), (2096, 30671), (4144, 28623), (16438, 5057), (1082, 21445), (52, 28619), (56, 22471), (1210, 21317)]
private def lf_6 : List (Nat × Nat) := [(308, 28363), (1080, 21447), (17466, 5061), (50, 28621), (56, 18375), (48, 28623), (178, 28493), (306, 28365), (562, 28109), (2096, 26575), (16434, 12237), (1076, 17345), (1076, 27593), (1076, 19393), (1076, 25537), (1713, 24654), (1074, 27597), (1072, 27599), (1202, 27469), (1330, 27341), (1584, 27087), (3120, 25551), (5168, 27599), (17458, 11213), (50, 32717), (178, 32589), (306, 32461), (562, 32205), (16434, 16333), (23441, 8268), (54, 17345), (56, 17345)]
private def lf_7 : List (Nat × Nat) := [(182, 17217), (19506, 9165), (16432, 12239), (8881, 19534), (9137, 19534), (13233, 19534), (9145, 19526), (6160, 18375), (6160, 26599), (9145, 23622), (6160, 26567), (6160, 17345), (10161, 18510), (4120, 28643), (4246, 28521), (7184, 25551), (10169, 16454), (10041, 16582), (9913, 16710), (10169, 18502), (10169, 22598), (4120, 27617), (4246, 27489), (5140, 27617), (25521, 3150), (25521, 2124), (25393, 3278), (25265, 3406), (25521, 3148), (405, 27754), (22, 17345), (20, 28651)]
private def lf_8 : List (Nat × Nat) := [(24, 17345), (150, 17217), (276, 28395), (532, 28139), (1044, 17345), (2064, 17345), (8597, 19562), (8244, 17345), (8500, 17089), (8756, 17859), (9778, 18893), (8756, 17867), (11826, 16845), (23570, 9165), (9395, 18508), (8371, 19532), (21524, 11243), (8627, 19532), (8883, 19532), (21524, 11235), (12467, 19532), (16400, 12271), (437, 27722), (436, 27722), (54, 27593), (54, 28617), (54, 27585), (54, 25537), (1082, 17349), (1082, 27589), (1082, 25541), (4753, 27758)]
private def lf_9 : List (Nat × Nat) := [(4752, 28015), (4624, 28143), (12945, 19566), (4120, 25569), (4246, 25441), (5140, 25569), (6160, 25569), (56, 28615), (56, 26567), (5274, 25445), (1076, 17347), (1076, 27595), (1076, 27587), (1076, 21443), (1076, 25539), (1080, 17351), (1080, 27591), (1080, 25543), (4114, 28653), (4242, 28525), (4370, 28397), (4626, 28141), (20498, 12269), (1076, 27585), (1713, 26702), (3120, 17359), (3120, 21455), (2096, 18383), (2096, 22479), (2096, 18375), (2096, 22471), (2096, 26567)]
private def lf_10 : List (Nat × Nat) := [(5274, 27493), (16821, 11338), (16567, 10312), (16693, 11978), (17077, 11594), (16821, 11850), (16567, 11336), (16567, 10304), (16567, 8256), (17073, 10316), (16438, 11209), (16438, 961), (17329, 10316), (16438, 12233), (16438, 11201), (21425, 10316), (16438, 9153), (16436, 12235), (16440, 1987), (17076, 11595), (16692, 11979), (16948, 11723), (18480, 1987), (17460, 963), (17460, 11211), (16434, 11213), (17460, 11203), (17460, 9155), (4247, 24640), (4118, 24640), (4120, 26563), (4246, 24640)]
private def lf_11 : List (Nat × Nat) := [(5140, 24640), (6160, 26563), (151, 24640), (22, 24640), (24, 26563), (150, 24640), (1044, 24640), (2064, 26563), (17466, 965), (17466, 11205), (17466, 9157), (8244, 18371), (8248, 18371), (8240, 18371), (8500, 18115), (10288, 18371), (12336, 18371), (24624, 1987), (19506, 973), (7186, 25581), (7314, 25453), (16440, 10179), (18480, 10179), (8240, 17345), (30226, 2541), (9264, 17345), (12336, 17345), (28688, 4079), (4247, 8288), (4118, 8288), (4120, 8288), (4246, 8288)]
private def lf_12 : List (Nat × Nat) := [(5140, 8288), (6160, 8288), (12439, 96)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 153 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 153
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

private def g_s1 : Graph := extend g_0 11 0

private def g_s2 : Graph := extend g_s1 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 3 (extend g_s2 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 6 (extend g_s2 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s2 12 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 15 (extend g_s3 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 16 (extend g_s3 6 4) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 20885) (b := 11370) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_3
  · exact good_sound (a := 20631) (b := 10344) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_4
  · exact good_sound (a := 20631) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20757) (b := 12010) sub' (by decide)
  · exact good_sound (a := 21141) (b := 11626) sub' (by decide)
  · exact good_sound (a := 20885) (b := 11882) sub' (by decide)
  · exact good_sound (a := 20631) (b := 11368) sub' (by decide)
  · exact good_sound (a := 20631) (b := 10336) sub' (by decide)
  · exact good_sound (a := 8375) (b := 4160) sub' (by decide)
  · exact good_sound (a := 20631) (b := 8256) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 27754) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_0
  · exact good_sound (a := 4116) (b := 28651) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_1
  · exact good_sound (a := 4112) (b := 28655) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4500) (b := 27754) sub' (by decide)
  · exact good_sound (a := 4372) (b := 28395) sub' (by decide)
  · exact good_sound (a := 4628) (b := 28139) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 6160) (b := 18383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 19562) sub' (by decide)
  · exact node_3 deg sub'

private def g_s4 : Graph := extend g_s1 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 24 (extend g_s4 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 26 (extend g_s4 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 27 (extend g_s4 9 10) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 9 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 29 (extend g_s5 12 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 27754) sub' (by decide)
  · exact good_sound (a := 4118) (b := 17345) sub' (by decide)
  · exact good_sound (a := 4116) (b := 28651) sub' (by decide)
  · exact good_sound (a := 4120) (b := 17345) sub' (by decide)
  · exact good_sound (a := 4112) (b := 28655) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4246) (b := 17217) sub' (by decide)
  · exact good_sound (a := 4372) (b := 28395) sub' (by decide)
  · exact good_sound (a := 4628) (b := 28139) sub' (by decide)
  · exact good_sound (a := 5140) (b := 17345) sub' (by decide)
  · exact good_sound (a := 6160) (b := 18383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 19562) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_8

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8881) (b := 17486) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 24 _ sub' cert_5
  · exact good_sound (a := 8881) (b := 17486) sub' (by decide)
  · exact good_sound (a := 8881) (b := 17486) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_6
  · exact good_sound (a := 8881) (b := 17486) sub' (by decide)
  · exact good_sound (a := 9137) (b := 17486) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 27 _ sub' cert_7
  · exact good_sound (a := 11185) (b := 17486) sub' (by decide)
  · exact good_sound (a := 13233) (b := 17486) sub' (by decide)
  · exact good_sound (a := 8881) (b := 17486) sub' (by decide)
  · exact node_5 deg sub'

private def g_s6 : Graph := extend g_s1 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 35 (extend g_s6 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 38 (extend g_s6 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 40 (extend g_s6 12 10) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 47 (extend g_s7 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 48 (extend g_s7 6 4) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 20885) (b := 11370) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_12
  · exact good_sound (a := 20631) (b := 10344) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_13
  · exact good_sound (a := 20631) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20757) (b := 12010) sub' (by decide)
  · exact good_sound (a := 21141) (b := 11626) sub' (by decide)
  · exact good_sound (a := 20885) (b := 11882) sub' (by decide)
  · exact good_sound (a := 20631) (b := 11368) sub' (by decide)
  · exact good_sound (a := 20631) (b := 10336) sub' (by decide)
  · exact good_sound (a := 8375) (b := 4160) sub' (by decide)
  · exact good_sound (a := 20631) (b := 8256) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 27754) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_9
  · exact good_sound (a := 4116) (b := 28651) sub' (by decide)
  · exact sound deg 3 38 _ sub' cert_10
  · exact good_sound (a := 4112) (b := 28655) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4500) (b := 27754) sub' (by decide)
  · exact good_sound (a := 4372) (b := 28395) sub' (by decide)
  · exact good_sound (a := 4628) (b := 28139) sub' (by decide)
  · exact sound deg 6 40 _ sub' cert_11
  · exact good_sound (a := 6160) (b := 26607) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 19562) sub' (by decide)
  · exact node_7 deg sub'

private def g_s8 : Graph := extend g_s1 3 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 56 (extend g_s8 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 59 (extend g_s8 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 61 (extend g_s8 12 10) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 68 (extend g_s9 6 2) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 70 (extend g_s10 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 71 (extend g_s10 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 72 (extend g_s10 9 14) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20502) (b := 961) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20502) (b := 11241) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_18
  · exact good_sound (a := 20502) (b := 9185) sub' (by decide)
  · exact good_sound (a := 20502) (b := 961) sub' (by decide)
  · exact good_sound (a := 20502) (b := 961) sub' (by decide)
  · exact good_sound (a := 20502) (b := 961) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20502) (b := 12265) sub' (by decide)
  · exact good_sound (a := 20502) (b := 11233) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_19
  · exact good_sound (a := 20502) (b := 9153) sub' (by decide)
  · exact sound deg 6 72 _ sub' cert_20

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 20885) (b := 11370) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_17
  · exact good_sound (a := 20631) (b := 10344) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 20631) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20757) (b := 12010) sub' (by decide)
  · exact good_sound (a := 21141) (b := 11626) sub' (by decide)
  · exact good_sound (a := 20885) (b := 11882) sub' (by decide)
  · exact good_sound (a := 20631) (b := 11368) sub' (by decide)
  · exact good_sound (a := 20631) (b := 10336) sub' (by decide)
  · exact good_sound (a := 8375) (b := 4160) sub' (by decide)
  · exact good_sound (a := 20631) (b := 8256) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 27754) sub' (by decide)
  · exact sound deg 3 56 _ sub' cert_14
  · exact good_sound (a := 4116) (b := 28651) sub' (by decide)
  · exact sound deg 3 59 _ sub' cert_15
  · exact good_sound (a := 4112) (b := 28655) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4500) (b := 27754) sub' (by decide)
  · exact good_sound (a := 4372) (b := 28395) sub' (by decide)
  · exact good_sound (a := 4628) (b := 28139) sub' (by decide)
  · exact sound deg 6 61 _ sub' cert_16
  · exact good_sound (a := 6160) (b := 26575) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 19562) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 8629) (b := 17482) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 8629) (b := 17482) sub' (by decide)
  · exact good_sound (a := 8501) (b := 18122) sub' (by decide)
  · exact good_sound (a := 8885) (b := 17738) sub' (by decide)
  · exact good_sound (a := 8629) (b := 17994) sub' (by decide)
  · exact good_sound (a := 8629) (b := 17482) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8629) (b := 21578) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 8629) (b := 17482) sub' (by decide)

private def g_s11 : Graph := extend g_0 11 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 78 (extend g_s11 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 81 (extend g_s11 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 82 (extend g_s11 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 86 (extend g_s11 9 11) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 9 14

private def g_s13 : Graph := extend g_s12 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 90 (extend g_s13 6 4) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 25521) (b := 3150) sub' (by decide)
  · exact good_sound (a := 25521) (b := 2124) sub' (by decide)
  · exact good_sound (a := 25521) (b := 2124) sub' (by decide)
  · exact sound deg 6 90 _ sub' cert_25
  · exact good_sound (a := 21137) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25393) (b := 3278) sub' (by decide)
  · exact good_sound (a := 25265) (b := 3406) sub' (by decide)
  · exact good_sound (a := 20885) (b := 11882) sub' (by decide)
  · exact good_sound (a := 25521) (b := 3148) sub' (by decide)
  · exact good_sound (a := 25521) (b := 2124) sub' (by decide)
  · exact good_sound (a := 8375) (b := 4160) sub' (by decide)
  · exact good_sound (a := 21137) (b := 8256) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 27754) sub' (by decide)
  · exact good_sound (a := 4118) (b := 17345) sub' (by decide)
  · exact good_sound (a := 4116) (b := 28651) sub' (by decide)
  · exact good_sound (a := 4120) (b := 17345) sub' (by decide)
  · exact good_sound (a := 4112) (b := 28655) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4246) (b := 17217) sub' (by decide)
  · exact good_sound (a := 4372) (b := 28395) sub' (by decide)
  · exact good_sound (a := 4628) (b := 28139) sub' (by decide)
  · exact good_sound (a := 5140) (b := 17345) sub' (by decide)
  · exact good_sound (a := 6160) (b := 17345) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12693) (b := 19562) sub' (by decide)
  · exact node_13 deg sub'

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8881) (b := 19534) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 78 _ sub' cert_21
  · exact good_sound (a := 8881) (b := 19534) sub' (by decide)
  · exact good_sound (a := 8881) (b := 19534) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_22
  · exact good_sound (a := 8881) (b := 19534) sub' (by decide)
  · exact good_sound (a := 9137) (b := 19534) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 82 _ sub' cert_23
  · exact sound deg 3 86 _ sub' cert_24
  · exact good_sound (a := 13233) (b := 19534) sub' (by decide)
  · exact good_sound (a := 8881) (b := 19534) sub' (by decide)
  · exact node_12 deg sub'

private def g_s14 : Graph := extend g_0 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 4 106 (extend g_s14 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 3 110 (extend g_s14 5 3) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 6 113 (extend g_s15 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 4 119 (extend g_s15 1 5) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1076) (b := 17347) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1076) (b := 27595) sub' (by decide)
  · exact sound deg 6 113 _ sub' cert_28
  · exact sound deg 4 119 _ sub' cert_29
  · exact good_sound (a := 1076) (b := 17347) sub' (by decide)
  · exact good_sound (a := 1076) (b := 17347) sub' (by decide)
  · exact good_sound (a := 1076) (b := 17347) sub' (by decide)
  · exact good_sound (a := 1076) (b := 17347) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1076) (b := 27587) sub' (by decide)
  · exact good_sound (a := 1076) (b := 21443) sub' (by decide)
  · exact good_sound (a := 1076) (b := 25539) sub' (by decide)
  · exact good_sound (a := 1076) (b := 17347) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 4 123 (extend g_s14 5 11) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s14 5 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 128 (extend g_s16 6 2) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 6 130 (extend g_s17 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 3 140 (extend g_s17 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 6 142 (extend g_s17 10 13) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 130 _ sub' cert_32
  · exact good_sound (a := 8629) (b := 17474) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17458) (b := 11213) sub' (by decide)
  · exact good_sound (a := 17458) (b := 11213) sub' (by decide)
  · exact good_sound (a := 8629) (b := 17474) sub' (by decide)
  · exact good_sound (a := 8501) (b := 18114) sub' (by decide)
  · exact good_sound (a := 8885) (b := 17730) sub' (by decide)
  · exact good_sound (a := 8629) (b := 17986) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 140 _ sub' cert_33
  · exact good_sound (a := 8629) (b := 21570) sub' (by decide)
  · exact sound deg 6 142 _ sub' cert_34
  · exact good_sound (a := 8629) (b := 17474) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 152 (extend g_s16 6 5) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16821) (b := 11338) sub' (by decide)
  · exact sound deg 2 128 _ sub' cert_31
  · exact good_sound (a := 16567) (b := 10312) sub' (by decide)
  · exact node_17 deg sub'
  · exact sound deg 2 152 _ sub' cert_35
  · exact absurd rfl hne
  · exact good_sound (a := 16693) (b := 11978) sub' (by decide)
  · exact good_sound (a := 17077) (b := 11594) sub' (by decide)
  · exact good_sound (a := 16821) (b := 11850) sub' (by decide)
  · exact good_sound (a := 16567) (b := 11336) sub' (by decide)
  · exact good_sound (a := 16567) (b := 10304) sub' (by decide)
  · exact good_sound (a := 8375) (b := 4160) sub' (by decide)
  · exact good_sound (a := 16567) (b := 8256) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 437) (b := 27722) sub' (by decide)
  · exact sound deg 4 106 _ sub' cert_26
  · exact good_sound (a := 52) (b := 28619) sub' (by decide)
  · exact sound deg 3 110 _ sub' cert_27
  · exact good_sound (a := 48) (b := 28623) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 436) (b := 27722) sub' (by decide)
  · exact good_sound (a := 308) (b := 28363) sub' (by decide)
  · exact good_sound (a := 564) (b := 28107) sub' (by decide)
  · exact node_15 deg sub'
  · exact sound deg 4 123 _ sub' cert_30
  · exact good_sound (a := 4144) (b := 28623) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_16 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 8629) (b := 19530) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 8629) (b := 19530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8629) (b := 19530) sub' (by decide)
  · exact good_sound (a := 8501) (b := 20170) sub' (by decide)
  · exact good_sound (a := 8885) (b := 19786) sub' (by decide)
  · exact good_sound (a := 8629) (b := 20042) sub' (by decide)
  · exact good_sound (a := 8629) (b := 19530) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8629) (b := 23626) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 8629) (b := 19530) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29775

theorem PEqualNP.Outside.L_lib_29775 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29775.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
