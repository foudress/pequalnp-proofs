import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30047

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 10 ∧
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
  a.testBit 7 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [140, 1, 0, 0, 34, 141, 86, 142, 142, 132, 0, 136, 143, 144, 145]), (6, [0, 0, 146, 147, 147, 147, 0, 2, 148, 149, 147, 147, 147, 147, 147]), (8, [150, 0, 0, 151, 152, 153, 154, 155, 0, 156, 3, 157, 158, 159, 160]), (7, [161, 0, 4, 162, 163, 164, 165, 0, 0, 166, 19, 167, 168, 169, 170]), (0, [0, 0, 5, 171, 171, 171, 171, 0, 172, 173, 171, 171, 171, 171, 171]), (14, [0, 174, 6, 175, 175, 175, 0, 174, 176, 177, 175, 175, 175, 175, 0]), (4, [178, 7, 179, 180, 0, 0, 0, 10, 181, 182, 180, 180, 180, 183, 184]), (9, [185, 186, 0, 0, 187, 8, 188, 186, 189, 0, 190, 191, 9, 192, 193]), (12, [194, 195, 196, 197, 0, 0, 198, 195, 199, 200, 197, 197, 0, 201, 202]), (3, [203, 204, 205, 0, 0, 206, 207, 204, 208, 209, 210, 210, 0, 211, 212]), (13, [11, 213, 15, 214, 214, 214, 0, 213, 215, 216, 214, 214, 214, 0, 0]), (12, [194, 195, 12, 197, 0, 0, 198, 195, 199, 200, 197, 197, 0, 14, 217]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 218, 191, 13, 219, 220]), (3, [203, 204, 205, 0, 0, 206, 207, 204, 208, 209, 210, 210, 0, 211, 221]), (5, [222, 223, 224, 225, 225, 0, 0, 223, 226, 227, 225, 225, 225, 0, 228]), (12, [194, 195, 16, 197, 0, 0, 198, 195, 199, 200, 197, 197, 0, 18, 229]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 218, 191, 17, 230, 231]), (3, [203, 204, 205, 0, 0, 206, 207, 204, 208, 209, 210, 210, 0, 211, 232]), (5, [222, 223, 233, 225, 225, 0, 0, 223, 226, 227, 225, 225, 225, 0, 234]), (0, [0, 0, 20, 171, 171, 171, 171, 0, 172, 173, 171, 171, 171, 171, 171]), (14, [0, 174, 21, 175, 175, 175, 0, 174, 176, 177, 175, 175, 175, 175, 0]), (4, [178, 22, 179, 180, 0, 0, 0, 25, 181, 182, 180, 180, 180, 183, 184]), (9, [185, 186, 0, 0, 187, 23, 188, 186, 189, 0, 235, 191, 24, 236, 237]), (12, [194, 195, 196, 197, 0, 0, 198, 195, 199, 200, 197, 197, 0, 201, 202]), (3, [203, 204, 205, 0, 0, 206, 207, 204, 208, 209, 210, 210, 0, 211, 212]), (13, [26, 213, 30, 214, 214, 214, 0, 213, 215, 216, 214, 214, 214, 0, 0]), (12, [194, 195, 27, 197, 0, 0, 198, 195, 199, 200, 197, 197, 0, 29, 217]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 238, 191, 28, 219, 220]), (3, [203, 204, 205, 0, 0, 206, 207, 204, 208, 209, 210, 210, 0, 211, 221]), (5, [222, 223, 224, 225, 225, 0, 0, 223, 226, 227, 225, 225, 225, 0, 228]), (12, [194, 195, 31, 197, 0, 0, 198, 195, 199, 200, 197, 197, 0, 33, 229]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 238, 191, 32, 230, 231])]
private def br_1 : List (Nat × List Nat) := [(3, [203, 204, 205, 0, 0, 206, 207, 204, 208, 209, 210, 210, 0, 211, 232]), (5, [222, 223, 233, 225, 225, 0, 0, 223, 226, 227, 225, 225, 225, 0, 234]), (0, [0, 0, 35, 239, 51, 239, 55, 0, 59, 240, 239, 239, 239, 239, 239]), (14, [0, 174, 36, 241, 48, 241, 0, 174, 242, 243, 241, 241, 241, 241, 0]), (8, [150, 0, 0, 151, 244, 153, 245, 155, 0, 156, 37, 246, 158, 159, 160]), (7, [161, 0, 38, 162, 247, 164, 248, 0, 0, 166, 43, 249, 168, 169, 170]), (12, [194, 195, 39, 250, 0, 0, 198, 195, 251, 252, 250, 250, 0, 41, 42]), (9, [185, 186, 0, 0, 253, 196, 188, 186, 189, 0, 218, 254, 40, 230, 220]), (3, [203, 204, 255, 0, 0, 256, 207, 204, 257, 258, 259, 259, 0, 260, 261]), (5, [222, 223, 233, 262, 263, 0, 0, 223, 264, 265, 263, 263, 262, 0, 234]), (13, [217, 213, 229, 266, 267, 267, 0, 213, 268, 269, 267, 267, 266, 0, 0]), (12, [194, 195, 44, 250, 0, 0, 198, 195, 251, 252, 250, 250, 0, 46, 47]), (9, [185, 186, 0, 0, 253, 196, 188, 186, 189, 0, 238, 254, 45, 230, 220]), (3, [203, 204, 255, 0, 0, 256, 207, 204, 257, 258, 259, 259, 0, 260, 261]), (5, [222, 223, 233, 262, 263, 0, 0, 223, 264, 265, 263, 263, 262, 0, 234]), (13, [217, 213, 229, 266, 267, 267, 0, 213, 268, 269, 267, 267, 266, 0, 0]), (12, [270, 271, 271, 271, 0, 0, 272, 271, 273, 274, 250, 250, 0, 49, 50]), (5, [222, 223, 233, 262, 263, 0, 0, 223, 275, 265, 263, 263, 262, 0, 276]), (13, [217, 213, 229, 266, 277, 277, 0, 213, 278, 269, 277, 277, 266, 0, 0]), (14, [0, 279, 279, 279, 52, 279, 0, 279, 280, 281, 241, 241, 279, 279, 0]), (12, [270, 282, 282, 282, 0, 0, 283, 282, 284, 285, 250, 250, 0, 53, 54]), (5, [286, 287, 287, 287, 263, 0, 0, 287, 288, 289, 263, 263, 287, 0, 290]), (13, [291, 292, 292, 292, 277, 292, 0, 292, 293, 294, 277, 277, 292, 0, 0]), (14, [0, 279, 279, 279, 56, 279, 0, 279, 280, 281, 241, 241, 279, 279, 0]), (4, [295, 296, 296, 57, 0, 0, 0, 296, 297, 298, 299, 299, 58, 300, 301]), (9, [302, 303, 0, 0, 304, 305, 306, 303, 307, 0, 304, 304, 308, 309, 310]), (3, [311, 312, 312, 0, 0, 313, 314, 312, 315, 316, 259, 259, 0, 317, 318]), (8, [319, 0, 0, 319, 60, 319, 85, 155, 0, 320, 319, 319, 319, 319, 319]), (10, [321, 322, 323, 0, 61, 324, 325, 73, 326, 327, 0, 0, 328, 329, 330]), (11, [331, 332, 333, 0, 0, 334, 335, 62, 336, 337, 338, 0, 339, 340, 341]), (14, [0, 342, 342, 342, 63, 342, 0, 342, 66, 343, 241, 344, 342, 342, 0]), (12, [270, 345, 345, 345, 0, 0, 346, 345, 273, 347, 250, 348, 0, 64, 65])]
private def br_2 : List (Nat × List Nat) := [(5, [349, 350, 350, 350, 263, 0, 0, 350, 264, 351, 263, 352, 350, 0, 353]), (13, [354, 355, 355, 355, 277, 355, 0, 355, 356, 357, 277, 358, 355, 0, 0]), (7, [359, 0, 360, 162, 361, 164, 362, 0, 0, 166, 67, 363, 168, 169, 170]), (12, [364, 345, 345, 345, 0, 0, 346, 345, 68, 347, 250, 348, 0, 71, 72]), (9, [365, 366, 0, 0, 367, 368, 369, 366, 69, 0, 238, 370, 70, 371, 372]), (6, [0, 0, 373, 374, 375, 375, 0, 376, 377, 378, 375, 375, 374, 375, 375]), (3, [379, 380, 380, 0, 0, 381, 382, 380, 383, 384, 259, 385, 0, 386, 387]), (5, [349, 350, 350, 350, 263, 0, 0, 350, 264, 351, 263, 352, 350, 0, 353]), (13, [354, 355, 355, 355, 277, 355, 0, 355, 356, 357, 277, 358, 355, 0, 0]), (11, [331, 332, 333, 0, 0, 334, 335, 74, 336, 337, 338, 0, 339, 340, 341]), (14, [0, 342, 342, 342, 75, 342, 0, 342, 78, 343, 241, 241, 342, 342, 0]), (12, [270, 345, 345, 345, 0, 0, 346, 345, 273, 347, 250, 250, 0, 76, 77]), (5, [349, 350, 350, 350, 263, 0, 0, 350, 264, 351, 263, 263, 350, 0, 353]), (13, [354, 355, 355, 355, 277, 355, 0, 355, 356, 357, 277, 277, 355, 0, 0]), (7, [359, 0, 360, 162, 361, 164, 362, 0, 0, 166, 79, 363, 168, 169, 170]), (12, [364, 345, 345, 345, 0, 0, 346, 345, 80, 347, 250, 250, 0, 83, 84]), (9, [365, 366, 0, 0, 367, 368, 369, 366, 81, 0, 238, 370, 82, 371, 372]), (6, [0, 0, 373, 374, 375, 375, 0, 376, 377, 378, 375, 375, 374, 375, 375]), (3, [379, 380, 380, 0, 0, 381, 382, 380, 383, 384, 259, 259, 0, 386, 387]), (5, [349, 350, 350, 350, 263, 0, 0, 350, 264, 351, 263, 263, 350, 0, 353]), (13, [354, 355, 355, 355, 277, 355, 0, 355, 356, 357, 277, 277, 355, 0, 0]), (4, [388, 389, 389, 390, 0, 0, 0, 389, 391, 392, 299, 299, 390, 393, 394]), (0, [0, 0, 87, 395, 395, 395, 111, 0, 112, 396, 395, 395, 395, 395, 395]), (4, [178, 397, 179, 398, 0, 0, 0, 88, 391, 399, 398, 398, 398, 183, 184]), (8, [150, 0, 0, 151, 400, 153, 89, 155, 0, 156, 90, 401, 158, 159, 160]), (14, [0, 174, 245, 402, 402, 402, 0, 174, 242, 403, 402, 402, 402, 402, 0]), (13, [91, 213, 101, 404, 404, 404, 0, 213, 405, 406, 404, 404, 404, 0, 0]), (14, [0, 174, 92, 402, 402, 402, 0, 174, 407, 403, 402, 402, 402, 402, 0]), (7, [161, 0, 93, 408, 409, 410, 248, 0, 0, 411, 97, 412, 413, 414, 170]), (12, [194, 195, 94, 415, 0, 0, 198, 195, 416, 417, 415, 415, 0, 96, 217]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 218, 191, 95, 219, 220]), (3, [203, 204, 418, 0, 0, 206, 207, 204, 419, 420, 421, 421, 0, 211, 221])]
private def br_3 : List (Nat × List Nat) := [(5, [222, 223, 224, 422, 422, 0, 0, 223, 423, 424, 422, 422, 422, 0, 228]), (12, [194, 195, 98, 415, 0, 0, 198, 195, 416, 417, 415, 415, 0, 100, 217]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 238, 191, 99, 219, 220]), (3, [203, 204, 418, 0, 0, 206, 207, 204, 419, 420, 421, 421, 0, 211, 221]), (5, [222, 223, 224, 422, 422, 0, 0, 223, 423, 424, 422, 422, 422, 0, 228]), (14, [0, 174, 102, 402, 402, 402, 0, 174, 407, 403, 402, 402, 402, 402, 0]), (7, [161, 0, 103, 162, 409, 164, 248, 0, 0, 166, 107, 412, 168, 169, 170]), (12, [194, 195, 104, 415, 0, 0, 198, 195, 416, 417, 415, 415, 0, 106, 229]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 218, 191, 105, 230, 231]), (3, [203, 204, 418, 0, 0, 206, 207, 204, 419, 420, 421, 421, 0, 211, 232]), (5, [222, 223, 233, 422, 422, 0, 0, 223, 423, 424, 422, 422, 422, 0, 234]), (12, [194, 195, 108, 415, 0, 0, 198, 195, 416, 417, 415, 415, 0, 110, 229]), (9, [185, 186, 0, 0, 187, 196, 188, 186, 189, 0, 238, 191, 109, 230, 231]), (3, [203, 204, 418, 0, 0, 206, 207, 204, 419, 420, 421, 421, 0, 211, 232]), (5, [222, 223, 233, 422, 422, 0, 0, 223, 423, 424, 422, 422, 422, 0, 234]), (14, [0, 279, 279, 402, 402, 402, 0, 279, 280, 403, 402, 402, 402, 402, 0]), (8, [425, 0, 0, 425, 425, 425, 113, 155, 0, 426, 425, 425, 425, 425, 425]), (14, [0, 342, 342, 402, 402, 402, 0, 342, 114, 403, 402, 402, 402, 402, 0]), (7, [359, 0, 427, 162, 361, 164, 362, 0, 0, 166, 115, 428, 168, 169, 170]), (4, [388, 397, 179, 398, 0, 0, 0, 116, 391, 399, 398, 398, 398, 393, 394]), (11, [429, 430, 431, 0, 0, 432, 429, 117, 429, 433, 434, 0, 435, 436, 437]), (10, [438, 439, 440, 0, 118, 441, 438, 125, 438, 442, 0, 0, 443, 444, 445]), (13, [119, 355, 355, 404, 404, 404, 0, 355, 122, 406, 404, 404, 404, 0, 0]), (12, [446, 345, 345, 415, 0, 0, 447, 345, 120, 417, 415, 415, 0, 121, 448]), (6, [0, 0, 449, 450, 375, 375, 0, 154, 451, 452, 375, 375, 453, 375, 375]), (5, [454, 350, 350, 422, 422, 0, 0, 350, 455, 424, 422, 422, 422, 0, 456]), (12, [446, 345, 345, 415, 0, 0, 447, 345, 123, 417, 415, 415, 0, 124, 457]), (6, [0, 0, 449, 450, 375, 375, 0, 154, 377, 452, 375, 375, 453, 375, 375]), (5, [454, 350, 350, 422, 422, 0, 0, 350, 458, 424, 422, 422, 422, 0, 459]), (13, [126, 355, 355, 404, 404, 404, 0, 355, 129, 406, 404, 404, 404, 0, 0]), (12, [446, 345, 345, 415, 0, 0, 447, 345, 127, 417, 415, 415, 0, 128, 448]), (6, [0, 0, 449, 450, 375, 375, 0, 154, 451, 452, 375, 375, 453, 375, 375])]
private def br_4 : List (Nat × List Nat) := [(5, [454, 350, 350, 422, 422, 0, 0, 350, 455, 424, 422, 422, 422, 0, 456]), (12, [446, 345, 345, 415, 0, 0, 447, 345, 130, 417, 415, 415, 0, 131, 457]), (6, [0, 0, 449, 450, 375, 375, 0, 154, 377, 452, 375, 375, 453, 375, 375]), (5, [454, 350, 350, 422, 422, 0, 0, 350, 458, 424, 422, 422, 422, 0, 459]), (1, [460, 0, 0, 460, 460, 460, 460, 133, 134, 0, 460, 460, 460, 460, 460]), (0, [0, 0, 461, 462, 462, 462, 462, 0, 463, 461, 462, 462, 462, 462, 462]), (0, [0, 0, 464, 465, 465, 465, 465, 0, 135, 464, 465, 465, 465, 465, 465]), (8, [466, 0, 0, 466, 466, 466, 466, 155, 0, 156, 466, 466, 466, 466, 466]), (11, [467, 137, 333, 0, 0, 468, 138, 469, 336, 139, 338, 0, 470, 471, 472]), (6, [0, 0, 146, 473, 473, 473, 0, 474, 148, 475, 473, 476, 473, 473, 473]), (4, [477, 478, 179, 479, 0, 0, 0, 480, 391, 481, 299, 299, 479, 482, 483]), (1, [484, 0, 0, 485, 486, 487, 488, 489, 490, 0, 491, 491, 492, 493, 494])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(389, 32378), (24997, 7770), (388, 32379), (29093, 3674), (24965, 7802), (16773, 15994), (29355, 3156), (134, 31864), (29355, 3412), (134, 32376), (385, 32382), (29097, 3670), (464, 32303), (24993, 7774), (448, 32319), (384, 32383), (29609, 3158), (2512, 30255), (29089, 3678), (24961, 7806), (16769, 15998), (129, 32382), (28841, 3670), (208, 32303), (24737, 7774), (192, 32319), (29353, 3158), (2256, 30255), (28833, 3678), (24705, 7806), (16513, 15998), (134, 31865)]
private def lf_1 : List (Nat × Nat) := [(134, 32121), (134, 32377), (29354, 3157), (134, 31800), (134, 32056), (134, 32312), (4842, 3093), (4842, 3092), (134, 7192), (134, 7448), (134, 7704), (4842, 27669), (4842, 19477), (643, 31804), (642, 31869), (658, 31853), (706, 31805), (898, 31869), (4332, 3602), (2706, 29805), (4332, 28179), (4332, 19987), (4747, 27700), (4746, 27765), (738, 7180), (134, 7176), (4810, 27701), (134, 7432), (134, 7688), (738, 31757), (738, 23565), (651, 27700)]
private def lf_2 : List (Nat × Nat) := [(650, 27765), (4754, 3084), (4754, 27757), (714, 27701), (134, 3336), (134, 3592), (134, 3080), (4754, 27725), (4754, 19533), (12970, 3157), (134, 15416), (134, 15672), (134, 15928), (21194, 11317), (4236, 28275), (8835, 7180), (17027, 7180), (17098, 11317), (13002, 3125), (4778, 3157), (12939, 3124), (134, 7224), (134, 7480), (134, 7736), (12939, 19508), (21131, 11316), (8898, 7180), (17027, 15420), (17035, 11316), (13002, 3124), (13002, 19509), (4588, 3602)]
private def lf_3 : List (Nat × Nat) := [(4588, 28179), (4588, 19987), (4492, 28275), (214, 31785), (214, 32297), (214, 31784), (29610, 3157), (214, 32296), (465, 31788), (449, 31804), (2513, 29740), (209, 31788), (193, 31804), (2257, 29740), (214, 7176), (214, 7432), (214, 7688), (722, 31789), (2770, 29741), (4818, 3084), (4818, 27693), (214, 3336), (214, 3592), (214, 3080), (4818, 27661), (4818, 19469), (214, 7208), (12494, 3120), (12494, 3376), (214, 7720), (214, 15400), (20622, 11312)]
private def lf_4 : List (Nat × Nat) := [(20622, 11568), (214, 15912), (4239, 27696), (4238, 27696), (4302, 27696), (4494, 27696), (4750, 27696), (5034, 3157), (12494, 19504), (20623, 11312), (13226, 3157), (28846, 3153), (29102, 3153), (29358, 3153), (4238, 27761), (4302, 27697), (4494, 27761), (4750, 27761), (12494, 3121), (4270, 3153), (4526, 3153), (4782, 3153), (12494, 19505), (20686, 11313), (12462, 3153), (12718, 3153), (12974, 3153), (405, 32362), (150, 31849), (406, 31849), (662, 31849), (4334, 3088)]
private def lf_5 : List (Nat × Nat) := [(4334, 27664), (4334, 19472), (643, 31800), (642, 31865), (29101, 3666), (738, 7192), (706, 31800), (898, 31865), (4834, 3096), (8898, 7192), (17027, 7192), (143, 31792), (142, 31857), (238, 7184), (206, 31792), (398, 31857), (654, 31857), (8398, 7184), (16527, 7184), (214, 32041), (214, 32553), (730, 1285), (497, 1542), (730, 1028), (730, 25893), (25009, 1606), (730, 1284), (497, 1540), (730, 29989), (730, 25861), (730, 17669), (730, 3333)]
private def lf_6 : List (Nat × Nat) := [(497, 3590), (730, 3076), (730, 27941), (25009, 3654), (730, 3332), (497, 3588), (222, 3072), (730, 32037), (730, 27909), (730, 19717), (28846, 3409), (29358, 3409), (30894, 1361), (4238, 28017), (4302, 27953), (4750, 28017), (6286, 25969), (12494, 3377), (4270, 3409), (4782, 3409), (6318, 1361), (12494, 19761), (20686, 11569), (12462, 3409), (20623, 11568), (12974, 3409), (14510, 1361), (129, 32638), (213, 32554), (209, 32558), (193, 32574), (2176, 30591)]
private def lf_7 : List (Nat × Nat) := [(4239, 27952), (643, 32060), (642, 32125), (722, 32045), (738, 7436), (706, 32061), (2690, 30077), (8898, 7436), (17027, 7436), (898, 31868), (898, 31864), (4494, 27760), (468, 32299), (28847, 3408), (28847, 3920), (143, 27952), (142, 28017), (4818, 27949), (206, 27953), (4818, 3340), (654, 28017), (2190, 25969), (4818, 27917), (4818, 19725), (4842, 3349), (150, 32105), (449, 7192), (4842, 3348), (662, 32105), (4842, 27925), (4842, 19733), (198, 31801)]
private def lf_8 : List (Nat × Nat) := [(198, 32313), (453, 7706), (198, 7192), (198, 7704), (400, 32367), (2448, 30319), (198, 31800), (198, 32312), (198, 15416), (198, 15672), (198, 15928), (198, 32056), (12457, 3670), (144, 32367), (8353, 7774), (12969, 3158), (2192, 30319), (12449, 3678), (8321, 7806), (198, 7176), (198, 7432), (198, 7688), (4754, 3149), (198, 3336), (198, 3592), (198, 3080), (198, 7224), (198, 7480), (198, 7736), (198, 32057), (198, 32569), (197, 32570)]
private def lf_9 : List (Nat × Nat) := [(2257, 30510), (158, 3393), (449, 3590), (666, 3397), (158, 28001), (449, 3588), (198, 3072), (158, 32097), (158, 27969), (158, 19777), (158, 1345), (449, 1542), (666, 1349), (158, 25953), (449, 1540), (158, 30049), (158, 25921), (158, 17729), (4747, 27956), (4810, 27957), (21194, 11573), (5002, 27764), (4552, 28215), (12463, 3408), (5064, 27703), (4548, 28219), (13002, 3381), (12939, 3380), (12939, 19764), (21131, 11572), (13002, 3380), (13002, 19765)]
private def lf_10 : List (Nat × Nat) := [(900, 31867), (130, 32381), (130, 31865), (130, 32637), (386, 32381), (386, 31865), (646, 32121), (2437, 30330), (27045, 5722), (2436, 30331), (31141, 1626), (27013, 5754), (18821, 13946), (2182, 29816), (2516, 30251), (2182, 30328), (28847, 3152), (2453, 30314), (2501, 5658), (2246, 5144), (2452, 30315), (2246, 5656), (27029, 5738), (18837, 13930), (131, 3588), (218, 3588), (210, 3588), (226, 3588), (194, 3588), (130, 3588), (386, 3588), (29101, 3154)]
private def lf_11 : List (Nat × Nat) := [(4306, 3588), (8386, 3588), (16515, 3588)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 140 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 140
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

private def g_s1 : Graph := extend g_0 2 1

private def g_s2 : Graph := extend g_s1 6 7

private def g_s3 : Graph := extend g_s2 8 10

private def g_s4 : Graph := extend g_s3 7 2

private def g_s5 : Graph := extend g_s4 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 6 (extend g_s5 14 2) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29354) (b := 3157) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_0
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29354) (b := 3157) sub' (by decide)
  · exact good_sound (a := 134) (b := 32056) sub' (by decide)
  · exact good_sound (a := 134) (b := 32312) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 134) (b := 32121) sub' (by decide)
  · exact good_sound (a := 134) (b := 32377) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)

private def g_s6 : Graph := extend g_s3 7 10

private def g_s7 : Graph := extend g_s6 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 21 (extend g_s7 14 2) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29354) (b := 3157) sub' (by decide)
  · exact sound deg 6 21 _ sub' cert_1
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29354) (b := 3157) sub' (by decide)
  · exact good_sound (a := 134) (b := 32056) sub' (by decide)
  · exact good_sound (a := 134) (b := 32312) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact good_sound (a := 134) (b := 31800) sub' (by decide)
  · exact absurd rfl hne

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 134) (b := 32121) sub' (by decide)
  · exact good_sound (a := 134) (b := 32377) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)
  · exact good_sound (a := 134) (b := 31865) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 32382) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 28841) (b := 3670) sub' (by decide)
  · exact good_sound (a := 208) (b := 32303) sub' (by decide)
  · exact good_sound (a := 24737) (b := 7774) sub' (by decide)
  · exact good_sound (a := 192) (b := 32319) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 29353) (b := 3158) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2256) (b := 30255) sub' (by decide)
  · exact good_sound (a := 28833) (b := 3678) sub' (by decide)
  · exact good_sound (a := 24705) (b := 7806) sub' (by decide)
  · exact good_sound (a := 16513) (b := 15998) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 32382) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 29097) (b := 3670) sub' (by decide)
  · exact good_sound (a := 464) (b := 32303) sub' (by decide)
  · exact good_sound (a := 24993) (b := 7774) sub' (by decide)
  · exact good_sound (a := 448) (b := 32319) sub' (by decide)
  · exact good_sound (a := 384) (b := 32383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29609) (b := 3158) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2512) (b := 30255) sub' (by decide)
  · exact good_sound (a := 29089) (b := 3678) sub' (by decide)
  · exact good_sound (a := 24961) (b := 7806) sub' (by decide)
  · exact good_sound (a := 16769) (b := 15998) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 29355) (b := 3156) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 29355) (b := 3412) sub' (by decide)
  · exact good_sound (a := 134) (b := 32376) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)
  · exact good_sound (a := 134) (b := 31864) sub' (by decide)

private def g_s8 : Graph := extend g_0 2 4

private def g_s9 : Graph := extend g_s8 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 36 (extend g_s9 14 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 48 (extend g_s9 14 4) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29354) (b := 3157) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_2
  · exact good_sound (a := 214) (b := 31784) sub' (by decide)
  · exact sound deg 3 48 _ sub' cert_3
  · exact good_sound (a := 214) (b := 31784) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29354) (b := 3157) sub' (by decide)
  · exact good_sound (a := 29610) (b := 3157) sub' (by decide)
  · exact good_sound (a := 214) (b := 32296) sub' (by decide)
  · exact good_sound (a := 214) (b := 31784) sub' (by decide)
  · exact good_sound (a := 214) (b := 31784) sub' (by decide)
  · exact good_sound (a := 214) (b := 31784) sub' (by decide)
  · exact good_sound (a := 214) (b := 31784) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 51 (extend g_s8 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 55 (extend g_s8 0 6) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s8 0 8

private def g_s11 : Graph := extend g_s10 8 4

private def g_s12 : Graph := extend g_s11 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 62 (extend g_s12 11 7) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 730) (b := 3333) sub' (by decide)
  · exact good_sound (a := 497) (b := 3590) sub' (by decide)
  · exact good_sound (a := 730) (b := 3076) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 730) (b := 27941) sub' (by decide)
  · exact good_sound (a := 25009) (b := 3654) sub' (by decide)
  · exact sound deg 6 62 _ sub' cert_6
  · exact good_sound (a := 730) (b := 3332) sub' (by decide)
  · exact good_sound (a := 497) (b := 3588) sub' (by decide)
  · exact good_sound (a := 222) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 730) (b := 32037) sub' (by decide)
  · exact good_sound (a := 730) (b := 27909) sub' (by decide)
  · exact good_sound (a := 730) (b := 19717) sub' (by decide)

private def g_s13 : Graph := extend g_s11 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 74 (extend g_s13 11 7) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 730) (b := 3333) sub' (by decide)
  · exact good_sound (a := 497) (b := 3590) sub' (by decide)
  · exact good_sound (a := 730) (b := 3076) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 730) (b := 27941) sub' (by decide)
  · exact good_sound (a := 25009) (b := 3654) sub' (by decide)
  · exact sound deg 6 74 _ sub' cert_7
  · exact good_sound (a := 730) (b := 3332) sub' (by decide)
  · exact good_sound (a := 497) (b := 3588) sub' (by decide)
  · exact good_sound (a := 222) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 730) (b := 32037) sub' (by decide)
  · exact good_sound (a := 730) (b := 27909) sub' (by decide)
  · exact good_sound (a := 730) (b := 19717) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 730) (b := 1285) sub' (by decide)
  · exact good_sound (a := 497) (b := 1542) sub' (by decide)
  · exact good_sound (a := 730) (b := 1028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 730) (b := 25893) sub' (by decide)
  · exact good_sound (a := 25009) (b := 1606) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 730) (b := 1284) sub' (by decide)
  · exact good_sound (a := 497) (b := 1540) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 730) (b := 29989) sub' (by decide)
  · exact good_sound (a := 730) (b := 25861) sub' (by decide)
  · exact good_sound (a := 730) (b := 17669) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 85 (extend g_s10 8 6) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_8
  · exact good_sound (a := 384) (b := 32383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 214) (b := 32553) sub' (by decide)
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)
  · exact good_sound (a := 214) (b := 32041) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 214) (b := 31785) sub' (by decide)
  · exact sound deg 4 51 _ sub' cert_4
  · exact good_sound (a := 214) (b := 31785) sub' (by decide)
  · exact sound deg 4 55 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 214) (b := 32297) sub' (by decide)
  · exact good_sound (a := 214) (b := 31785) sub' (by decide)
  · exact good_sound (a := 214) (b := 31785) sub' (by decide)
  · exact good_sound (a := 214) (b := 31785) sub' (by decide)
  · exact good_sound (a := 214) (b := 31785) sub' (by decide)
  · exact good_sound (a := 214) (b := 31785) sub' (by decide)

private def g_s14 : Graph := extend g_0 2 6

private def g_s15 : Graph := extend g_s14 0 2

private def g_s16 : Graph := extend g_s15 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 89 (extend g_s16 8 6) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 91 (extend g_s17 13 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 101 (extend g_s17 13 2) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 91 _ sub' cert_10
  · exact good_sound (a := 12970) (b := 3157) sub' (by decide)
  · exact sound deg 6 101 _ sub' cert_11
  · exact good_sound (a := 198) (b := 15416) sub' (by decide)
  · exact good_sound (a := 198) (b := 15416) sub' (by decide)
  · exact good_sound (a := 198) (b := 15416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12970) (b := 3157) sub' (by decide)
  · exact good_sound (a := 198) (b := 15672) sub' (by decide)
  · exact good_sound (a := 198) (b := 15928) sub' (by decide)
  · exact good_sound (a := 198) (b := 15416) sub' (by decide)
  · exact good_sound (a := 198) (b := 15416) sub' (by decide)
  · exact good_sound (a := 198) (b := 15416) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 32382) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 29097) (b := 3670) sub' (by decide)
  · exact good_sound (a := 400) (b := 32367) sub' (by decide)
  · exact good_sound (a := 24993) (b := 7774) sub' (by decide)
  · exact sound deg 2 89 _ sub' cert_9
  · exact good_sound (a := 384) (b := 32383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29609) (b := 3158) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 2448) (b := 30319) sub' (by decide)
  · exact good_sound (a := 29089) (b := 3678) sub' (by decide)
  · exact good_sound (a := 24961) (b := 7806) sub' (by decide)
  · exact good_sound (a := 16769) (b := 15998) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4842) (b := 3093) sub' (by decide)
  · exact good_sound (a := 453) (b := 7706) sub' (by decide)
  · exact good_sound (a := 4842) (b := 3092) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 4842) (b := 3348) sub' (by decide)
  · exact good_sound (a := 198) (b := 7704) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact good_sound (a := 4842) (b := 27669) sub' (by decide)
  · exact good_sound (a := 4842) (b := 19477) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 111 (extend g_s14 0 6) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s14 0 8

private def g_s19 : Graph := extend g_s18 8 6

private def g_s20 : Graph := extend g_s19 14 8

private def g_s21 : Graph := extend g_s20 7 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 116 (extend g_s21 4 7) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4842) (b := 3349) sub' (by decide)
  · exact good_sound (a := 453) (b := 7706) sub' (by decide)
  · exact good_sound (a := 4842) (b := 3092) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 116 _ sub' cert_13
  · exact good_sound (a := 4842) (b := 3348) sub' (by decide)
  · exact good_sound (a := 198) (b := 7704) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact good_sound (a := 198) (b := 7192) sub' (by decide)
  · exact good_sound (a := 4842) (b := 27925) sub' (by decide)
  · exact good_sound (a := 4842) (b := 19733) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 32638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 197) (b := 32570) sub' (by decide)
  · exact good_sound (a := 28841) (b := 3670) sub' (by decide)
  · exact good_sound (a := 209) (b := 32558) sub' (by decide)
  · exact good_sound (a := 24737) (b := 7774) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 29353) (b := 3158) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 2257) (b := 30510) sub' (by decide)
  · exact good_sound (a := 28833) (b := 3678) sub' (by decide)
  · exact good_sound (a := 24705) (b := 7806) sub' (by decide)
  · exact good_sound (a := 16513) (b := 15998) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 28846) (b := 3409) sub' (by decide)
  · exact good_sound (a := 28846) (b := 3409) sub' (by decide)
  · exact good_sound (a := 198) (b := 31800) sub' (by decide)
  · exact good_sound (a := 198) (b := 31800) sub' (by decide)
  · exact good_sound (a := 198) (b := 31800) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 28846) (b := 3409) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 198) (b := 32312) sub' (by decide)
  · exact good_sound (a := 198) (b := 31800) sub' (by decide)
  · exact good_sound (a := 198) (b := 31800) sub' (by decide)
  · exact good_sound (a := 198) (b := 31800) sub' (by decide)
  · exact good_sound (a := 198) (b := 31800) sub' (by decide)
  · exact absurd rfl hne

private theorem node_18 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 384) (b := 32383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 198) (b := 32569) sub' (by decide)
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)
  · exact good_sound (a := 198) (b := 32057) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)
  · exact sound deg 2 111 _ sub' cert_12
  · exact absurd (by decide) hn
  · exact node_18 deg sub'
  · exact good_sound (a := 198) (b := 32313) sub' (by decide)
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)
  · exact good_sound (a := 198) (b := 31801) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 132 (extend g_0 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 136 (extend g_0 2 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 32378) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 24997) (b := 7770) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 388) (b := 32379) sub' (by decide)
  · exact good_sound (a := 388) (b := 32379) sub' (by decide)
  · exact sound deg 4 132 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact sound deg 3 136 _ sub' cert_15
  · exact good_sound (a := 29093) (b := 3674) sub' (by decide)
  · exact good_sound (a := 24965) (b := 7802) sub' (by decide)
  · exact good_sound (a := 16773) (b := 15994) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30047

theorem PEqualNP.Outside.L_lib_30047 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30047.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
