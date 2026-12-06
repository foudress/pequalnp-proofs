import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30410

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 13], [5, 6], [6, 15], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 10 ∧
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
  a.testBit 7 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 134, 2, 0, 0, 0, 135, 28, 117, 136, 137, 137, 138, 139, 132, 133]), (15, [0, 140, 141, 142, 141, 142, 0, 141, 141, 143, 142, 142, 144, 145, 142, 0]), (9, [146, 0, 0, 147, 148, 149, 150, 151, 151, 0, 3, 152, 153, 154, 155, 156]), (11, [157, 158, 0, 0, 159, 160, 161, 4, 162, 163, 164, 0, 165, 166, 167, 168]), (1, [169, 0, 0, 5, 170, 171, 172, 173, 174, 175, 0, 176, 177, 178, 179, 180]), (8, [181, 6, 0, 182, 183, 184, 185, 186, 0, 0, 17, 187, 188, 189, 190, 191]), (10, [192, 193, 0, 7, 194, 195, 196, 12, 197, 198, 0, 0, 199, 200, 201, 202]), (13, [203, 8, 204, 9, 204, 0, 0, 205, 206, 207, 204, 204, 204, 0, 208, 209]), (6, [0, 0, 210, 211, 210, 211, 0, 212, 213, 214, 211, 211, 210, 210, 211, 211]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 221, 222, 10, 11, 223, 224]), (4, [225, 226, 227, 228, 0, 0, 229, 230, 231, 232, 228, 228, 0, 233, 234, 235]), (12, [236, 237, 238, 239, 239, 0, 240, 241, 242, 243, 239, 239, 0, 0, 244, 245]), (13, [203, 13, 204, 14, 204, 0, 0, 205, 206, 207, 204, 204, 204, 0, 208, 209]), (6, [0, 0, 210, 211, 210, 211, 0, 212, 213, 214, 211, 211, 210, 210, 211, 211]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 221, 221, 15, 16, 223, 224]), (4, [225, 226, 227, 228, 0, 0, 229, 230, 231, 232, 228, 228, 0, 233, 234, 235]), (12, [236, 237, 238, 239, 239, 0, 240, 241, 242, 243, 239, 239, 0, 0, 244, 245]), (10, [192, 193, 0, 18, 194, 195, 196, 23, 197, 198, 0, 0, 199, 200, 201, 202]), (13, [203, 19, 204, 20, 204, 0, 0, 205, 206, 207, 204, 204, 204, 0, 208, 209]), (6, [0, 0, 210, 211, 210, 211, 0, 212, 213, 214, 211, 211, 210, 210, 211, 211]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 221, 222, 21, 22, 223, 224]), (4, [225, 226, 227, 228, 0, 0, 229, 230, 231, 232, 228, 228, 0, 233, 234, 235]), (12, [236, 237, 238, 239, 239, 0, 240, 241, 242, 243, 239, 239, 0, 0, 244, 245]), (13, [203, 24, 204, 25, 204, 0, 0, 205, 206, 207, 204, 204, 204, 0, 208, 209]), (6, [0, 0, 210, 211, 210, 211, 0, 212, 213, 214, 211, 211, 210, 210, 211, 211]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 221, 221, 26, 27, 223, 224]), (4, [225, 226, 227, 228, 0, 0, 229, 230, 231, 232, 228, 228, 0, 233, 234, 235]), (12, [236, 237, 238, 239, 239, 0, 240, 241, 242, 243, 239, 239, 0, 0, 244, 245]), (10, [192, 193, 0, 29, 194, 195, 196, 53, 104, 246, 0, 0, 199, 200, 201, 202]), (11, [157, 158, 0, 0, 159, 160, 161, 30, 46, 247, 164, 0, 165, 166, 167, 168]), (13, [203, 31, 205, 32, 205, 0, 0, 205, 205, 248, 38, 249, 205, 0, 208, 209]), (6, [0, 0, 212, 211, 212, 211, 0, 212, 212, 250, 211, 211, 212, 212, 211, 211])]
private def br_1 : List (Nat × List Nat) := [(9, [146, 0, 0, 251, 33, 252, 253, 151, 151, 0, 34, 254, 255, 256, 257, 156]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 258, 222, 259, 260, 223, 224]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 35, 222, 36, 37, 223, 224]), (1, [261, 0, 0, 262, 263, 264, 265, 266, 267, 268, 0, 269, 270, 271, 272, 273]), (4, [225, 226, 230, 228, 0, 0, 229, 230, 231, 232, 228, 228, 0, 233, 234, 235]), (12, [236, 237, 241, 239, 239, 0, 240, 241, 242, 243, 239, 239, 0, 0, 244, 245]), (1, [261, 0, 0, 274, 39, 264, 265, 266, 267, 268, 0, 269, 40, 42, 272, 273]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 263, 222, 275, 276, 223, 224]), (2, [215, 216, 0, 0, 0, 217, 218, 216, 219, 220, 270, 222, 41, 277, 223, 224]), (4, [278, 226, 279, 228, 0, 0, 229, 280, 281, 282, 228, 228, 0, 233, 283, 284]), (0, [0, 0, 285, 286, 285, 286, 43, 0, 287, 288, 286, 286, 285, 45, 286, 286]), (12, [289, 290, 290, 291, 290, 0, 44, 290, 292, 293, 291, 294, 0, 0, 295, 296]), (15, [0, 297, 298, 299, 298, 299, 0, 297, 300, 301, 299, 299, 298, 302, 299, 0]), (12, [289, 303, 303, 291, 303, 0, 304, 303, 305, 306, 291, 307, 0, 0, 295, 296]), (7, [308, 0, 309, 310, 311, 312, 313, 0, 0, 47, 48, 314, 315, 316, 317, 318]), (8, [181, 319, 0, 320, 321, 322, 323, 186, 0, 0, 324, 324, 325, 326, 327, 191]), (13, [203, 49, 205, 50, 205, 0, 0, 205, 205, 248, 52, 249, 205, 0, 208, 209]), (6, [0, 0, 212, 211, 212, 211, 0, 212, 212, 250, 211, 211, 212, 212, 211, 211]), (9, [146, 0, 0, 251, 51, 252, 253, 151, 162, 0, 162, 162, 255, 256, 257, 156]), (2, [328, 329, 0, 0, 0, 330, 331, 329, 219, 220, 258, 222, 259, 260, 332, 333]), (9, [146, 0, 0, 251, 334, 252, 253, 151, 162, 0, 162, 162, 335, 336, 257, 156]), (11, [157, 158, 0, 0, 159, 160, 161, 54, 97, 247, 164, 0, 165, 166, 167, 168]), (9, [146, 0, 0, 251, 55, 337, 56, 151, 151, 0, 57, 254, 95, 96, 338, 156]), (2, [339, 340, 0, 0, 0, 341, 342, 343, 343, 344, 258, 258, 259, 260, 345, 346]), (13, [203, 347, 205, 253, 205, 0, 0, 205, 205, 248, 253, 253, 205, 0, 208, 209]), (0, [0, 0, 58, 286, 67, 286, 70, 0, 348, 349, 286, 286, 82, 86, 286, 286]), (1, [59, 0, 0, 350, 351, 60, 352, 353, 354, 355, 0, 356, 357, 285, 62, 65]), (6, [0, 0, 358, 358, 358, 358, 0, 212, 359, 360, 358, 358, 358, 358, 358, 358]), (13, [361, 61, 264, 264, 264, 0, 0, 205, 362, 363, 264, 264, 264, 0, 364, 365]), (6, [0, 0, 366, 211, 366, 211, 0, 212, 213, 214, 211, 211, 366, 366, 211, 211]), (5, [367, 368, 369, 370, 369, 0, 0, 63, 371, 372, 370, 370, 369, 369, 0, 373]), (13, [374, 64, 272, 272, 272, 0, 0, 205, 375, 376, 272, 272, 272, 0, 208, 377])]
private def br_2 : List (Nat × List Nat) := [(6, [0, 0, 378, 211, 378, 211, 0, 212, 213, 214, 211, 211, 378, 378, 211, 211]), (6, [0, 0, 379, 379, 379, 379, 0, 212, 380, 381, 379, 379, 379, 379, 379, 66]), (13, [382, 211, 211, 273, 211, 0, 0, 211, 383, 384, 273, 273, 211, 0, 208, 209]), (2, [339, 385, 0, 0, 0, 341, 386, 385, 387, 388, 68, 69, 389, 390, 345, 346]), (1, [391, 0, 0, 350, 263, 392, 352, 353, 354, 355, 0, 356, 270, 285, 393, 394]), (1, [391, 0, 0, 350, 263, 392, 352, 353, 354, 355, 0, 356, 270, 285, 393, 394]), (13, [203, 395, 395, 71, 395, 0, 0, 395, 396, 397, 75, 81, 395, 0, 208, 209]), (1, [261, 0, 0, 350, 72, 264, 265, 353, 354, 355, 0, 356, 398, 399, 272, 273]), (2, [215, 385, 0, 0, 0, 217, 218, 385, 387, 388, 263, 263, 73, 74, 223, 224]), (4, [225, 400, 401, 228, 0, 0, 229, 400, 402, 403, 228, 228, 0, 233, 234, 235]), (12, [236, 290, 290, 239, 290, 0, 240, 290, 292, 293, 239, 239, 0, 0, 244, 245]), (1, [261, 0, 0, 350, 76, 264, 265, 353, 354, 355, 0, 356, 77, 79, 272, 273]), (2, [215, 385, 0, 0, 0, 217, 218, 385, 387, 388, 263, 263, 275, 276, 223, 224]), (2, [215, 385, 0, 0, 0, 217, 218, 385, 387, 388, 270, 270, 78, 277, 223, 224]), (4, [278, 401, 401, 228, 0, 0, 229, 401, 402, 403, 228, 228, 0, 233, 283, 284]), (12, [289, 290, 290, 291, 290, 0, 80, 290, 292, 293, 291, 291, 0, 0, 295, 296]), (15, [0, 297, 298, 299, 298, 299, 0, 297, 404, 405, 299, 299, 298, 302, 299, 0]), (1, [261, 0, 0, 350, 406, 264, 265, 353, 354, 355, 0, 356, 407, 408, 272, 273]), (2, [339, 385, 0, 0, 0, 341, 386, 385, 387, 388, 83, 84, 85, 390, 345, 346]), (1, [391, 0, 0, 350, 263, 392, 352, 353, 354, 355, 0, 356, 270, 285, 393, 394]), (1, [391, 0, 0, 350, 263, 392, 352, 353, 354, 355, 0, 356, 270, 285, 393, 394]), (4, [225, 409, 409, 228, 0, 0, 410, 409, 411, 412, 228, 228, 0, 413, 234, 235]), (12, [236, 303, 303, 87, 303, 0, 304, 303, 305, 306, 90, 94, 0, 0, 244, 245]), (1, [414, 0, 0, 350, 88, 415, 352, 353, 354, 355, 0, 356, 416, 291, 417, 418]), (2, [419, 385, 0, 0, 0, 420, 386, 385, 387, 388, 263, 263, 89, 239, 421, 422]), (4, [225, 400, 423, 228, 0, 0, 424, 400, 425, 426, 228, 228, 0, 427, 234, 235]), (1, [414, 0, 0, 350, 91, 415, 352, 353, 354, 355, 0, 356, 92, 291, 417, 418]), (2, [419, 385, 0, 0, 0, 420, 386, 385, 387, 388, 263, 263, 428, 239, 421, 422]), (2, [419, 385, 0, 0, 0, 420, 386, 385, 387, 388, 270, 270, 93, 239, 421, 422]), (4, [278, 423, 423, 228, 0, 0, 424, 423, 425, 426, 228, 228, 0, 427, 283, 284]), (1, [414, 0, 0, 350, 429, 415, 352, 353, 354, 355, 0, 356, 430, 291, 417, 418]), (4, [225, 431, 230, 432, 0, 0, 433, 230, 230, 434, 432, 432, 0, 435, 234, 235])]
private def br_3 : List (Nat × List Nat) := [(12, [236, 436, 241, 437, 241, 0, 438, 241, 241, 439, 437, 437, 0, 0, 244, 245]), (7, [308, 0, 309, 310, 311, 312, 313, 0, 0, 98, 99, 314, 315, 316, 317, 318]), (8, [181, 319, 0, 320, 321, 322, 323, 186, 0, 0, 324, 324, 325, 326, 327, 191]), (9, [146, 0, 0, 251, 100, 337, 101, 151, 162, 0, 162, 162, 102, 103, 338, 156]), (2, [339, 340, 0, 0, 0, 341, 342, 343, 343, 344, 258, 258, 259, 260, 345, 346]), (6, [0, 0, 212, 440, 441, 442, 0, 212, 443, 443, 443, 443, 444, 445, 446, 447]), (4, [225, 431, 230, 432, 0, 0, 433, 230, 230, 434, 432, 432, 0, 435, 234, 235]), (6, [0, 0, 212, 448, 441, 445, 0, 212, 445, 445, 445, 445, 444, 445, 445, 445]), (7, [308, 0, 449, 310, 450, 451, 452, 0, 0, 105, 106, 453, 454, 455, 456, 318]), (8, [181, 457, 0, 320, 458, 322, 459, 186, 0, 0, 460, 461, 462, 463, 327, 191]), (11, [157, 158, 0, 0, 159, 160, 161, 107, 112, 247, 164, 0, 165, 166, 167, 168]), (9, [146, 0, 0, 251, 108, 337, 109, 151, 197, 0, 197, 254, 110, 111, 338, 156]), (2, [339, 340, 0, 0, 0, 341, 342, 343, 343, 344, 258, 258, 259, 260, 345, 346]), (6, [0, 0, 212, 440, 464, 465, 0, 212, 466, 466, 466, 467, 468, 469, 470, 471]), (4, [225, 431, 230, 432, 0, 0, 433, 230, 230, 434, 432, 432, 0, 435, 234, 235]), (6, [0, 0, 212, 448, 464, 469, 0, 212, 469, 469, 469, 472, 468, 469, 469, 469]), (9, [146, 0, 0, 251, 113, 337, 114, 151, 162, 0, 162, 162, 115, 116, 338, 156]), (2, [339, 340, 0, 0, 0, 341, 342, 343, 343, 344, 258, 258, 259, 260, 345, 346]), (6, [0, 0, 212, 440, 441, 442, 0, 212, 443, 443, 443, 443, 444, 445, 446, 447]), (4, [225, 431, 230, 432, 0, 0, 433, 230, 230, 434, 432, 432, 0, 435, 234, 235]), (6, [0, 0, 212, 448, 441, 445, 0, 212, 445, 445, 445, 445, 444, 445, 445, 445]), (7, [308, 0, 473, 474, 475, 476, 477, 0, 0, 118, 119, 478, 479, 480, 481, 318]), (9, [146, 0, 0, 482, 483, 337, 484, 485, 482, 0, 482, 482, 486, 487, 338, 156]), (11, [157, 158, 0, 0, 159, 160, 161, 120, 125, 247, 488, 0, 165, 166, 167, 168]), (1, [489, 0, 0, 121, 490, 491, 492, 493, 124, 494, 0, 495, 496, 497, 498, 499]), (6, [0, 0, 210, 122, 210, 500, 0, 212, 501, 502, 210, 210, 210, 210, 500, 500]), (9, [146, 0, 0, 482, 123, 337, 503, 151, 482, 0, 482, 482, 504, 505, 338, 156]), (2, [506, 507, 0, 0, 0, 508, 342, 507, 509, 510, 221, 221, 259, 260, 511, 512]), (6, [0, 0, 513, 513, 513, 513, 0, 212, 212, 250, 513, 513, 513, 513, 513, 513]), (1, [489, 0, 0, 126, 490, 491, 492, 493, 129, 494, 0, 130, 496, 497, 498, 499]), (6, [0, 0, 501, 127, 501, 500, 0, 212, 501, 501, 501, 501, 501, 501, 500, 500]), (9, [146, 0, 0, 482, 128, 337, 503, 151, 514, 0, 514, 514, 504, 505, 338, 156])]
private def br_4 : List (Nat × List Nat) := [(2, [506, 507, 0, 0, 0, 508, 342, 507, 509, 510, 515, 515, 259, 260, 511, 512]), (6, [0, 0, 513, 513, 513, 513, 0, 212, 212, 250, 513, 513, 513, 513, 513, 513]), (6, [0, 0, 516, 517, 516, 518, 0, 212, 519, 520, 516, 131, 516, 516, 518, 518]), (9, [146, 0, 0, 482, 521, 337, 522, 151, 514, 0, 514, 514, 523, 524, 338, 156]), (5, [525, 368, 526, 370, 526, 0, 0, 526, 526, 527, 370, 370, 528, 529, 0, 530]), (14, [531, 532, 533, 534, 533, 534, 0, 533, 533, 535, 534, 534, 536, 537, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(501, 3082), (49589, 3146), (501, 3594), (246, 3080), (49589, 15434), (49589, 11338), (12757, 52266), (49588, 3083), (12502, 52264), (50100, 3083), (53684, 3083), (57780, 3083), (897, 64638), (50089, 15446), (1009, 3084), (993, 3084), (961, 3084), (896, 64639), (52137, 13398), (5089, 3084), (9185, 3084), (17345, 3084), (33665, 31870), (396, 3075), (396, 3074), (396, 64627), (396, 52323), (396, 3139), (142, 3840), (142, 3584), (142, 3072), (396, 64611)]
private def lf_1 : List (Nat × Nat) := [(396, 60515), (396, 52291), (396, 35907), (131, 3084), (242, 3084), (226, 3084), (194, 3084), (130, 3084), (898, 3084), (642, 3084), (2178, 1036), (4322, 3084), (8386, 3084), (16578, 3084), (32899, 3084), (385, 64638), (49577, 15446), (497, 3084), (481, 3084), (449, 3084), (384, 64639), (2432, 62591), (4577, 3084), (8673, 3084), (16833, 3084), (33153, 31870), (396, 1027), (396, 1026), (396, 62579), (396, 50275), (396, 1091), (142, 1792)]
private def lf_2 : List (Nat × Nat) := [(142, 1536), (396, 62563), (396, 58467), (396, 50243), (396, 33859), (12693, 52330), (234, 15380), (12692, 52331), (234, 16148), (234, 15892), (61845, 3178), (45461, 19562), (49323, 15444), (12438, 52328), (12756, 52267), (12438, 53096), (12438, 52840), (135, 15384), (134, 15384), (230, 15384), (198, 15384), (390, 15384), (646, 15384), (250, 3076), (2182, 13336), (16582, 15384), (32903, 15384), (405, 52330), (4581, 3098), (234, 3092), (4326, 3096), (53669, 3162)]
private def lf_3 : List (Nat × Nat) := [(404, 52331), (4326, 3864), (4326, 3608), (4326, 11288), (49557, 3178), (33173, 19562), (4501, 52330), (8677, 7194), (234, 7188), (8390, 7192), (57765, 7258), (4500, 52331), (8390, 7960), (8390, 7704), (53653, 3178), (37269, 19562), (396, 1538), (396, 3586), (13204, 52331), (14740, 50283), (13268, 52267), (904, 64631), (993, 15388), (961, 15388), (2944, 62591), (13192, 52343), (9096, 56439), (17345, 15388), (1009, 3076), (50097, 15430), (50097, 11334), (131, 15388)]
private def lf_4 : List (Nat × Nat) := [(138, 3076), (242, 3076), (226, 15388), (194, 15388), (130, 15388), (898, 15388), (642, 15388), (2178, 13340), (4322, 3076), (8330, 3076), (16578, 15388), (32899, 15388), (138, 15380), (242, 15364), (242, 11268), (4322, 11268), (405, 64618), (4322, 3100), (404, 64619), (4322, 3868), (4322, 3612), (49557, 15466), (33173, 31850), (8386, 56381), (12502, 52265), (8386, 57149), (8386, 56893), (4501, 60522), (4246, 52329), (8386, 7196), (4502, 52329), (4758, 52329)]
private def lf_5 : List (Nat × Nat) := [(6294, 50281), (53653, 11370), (37269, 27754), (57506, 7261), (8386, 56380), (4310, 52264), (8386, 57148), (8386, 56892), (4310, 60456), (4246, 60521), (4310, 60457), (4502, 60521), (4758, 60521), (6294, 58473), (129, 65406), (140, 3842), (136, 65399), (241, 3842), (225, 3842), (193, 3842), (2184, 62583), (4321, 3842), (8417, 3842), (16577, 3842), (32897, 32638), (652, 3330), (392, 64631), (652, 64883), (49569, 15454), (652, 3395), (142, 3328), (652, 64867)]
private def lf_6 : List (Nat × Nat) := [(652, 60771), (49537, 15486), (135, 16152), (134, 16152), (230, 16152), (198, 16152), (16582, 16152), (32903, 16152), (142, 16144), (142, 16128), (142, 12032), (50081, 15454), (50049, 15486), (389, 64634), (1009, 3078), (49573, 15450), (50097, 3142), (388, 64635), (900, 64635), (49541, 15482), (33157, 31866), (961, 15390), (12502, 53033), (12502, 52777), (138, 64629), (12498, 52269), (194, 64573), (130, 64637), (898, 64637), (642, 64637), (2178, 62589), (12482, 52285)]
private def lf_7 : List (Nat × Nat) := [(131, 64636), (131, 65404), (131, 65148), (226, 15389), (226, 16156), (226, 15900), (226, 64541), (226, 48157), (49315, 15452), (16578, 15421), (12757, 3114), (16578, 15420), (12502, 3112), (12502, 3880), (12502, 3624), (16578, 48189), (16578, 15389), (16578, 16156), (16578, 15900), (16578, 48157), (49283, 15484), (32899, 31868), (32899, 32636), (32899, 32380), (12439, 52328), (12694, 52328), (12950, 52328), (134, 64633), (198, 64569), (390, 64633), (646, 64633), (12486, 52281)]
private def lf_8 : List (Nat × Nat) := [(8390, 56377), (131, 3076), (226, 3076), (16578, 3076), (32899, 3076), (12438, 52329), (12694, 52329), (12950, 52329), (12426, 52341), (8330, 56437), (146, 64621), (150, 52329), (406, 52329), (662, 52329), (4310, 53032), (4310, 52776), (14482, 50285), (14466, 50301), (10370, 54397), (150, 64617), (214, 64553), (406, 64617), (662, 64617), (8406, 56361), (131, 7196), (226, 7196), (4234, 60533), (16578, 7196), (32899, 7196), (135, 7192), (230, 7192), (16582, 7192)]
private def lf_9 : List (Nat × Nat) := [(32903, 7192), (150, 60521), (214, 60457), (406, 60521), (662, 60521), (53669, 11354), (242, 7172), (6290, 58477), (6274, 58493), (5089, 3102), (5089, 3100), (54177, 3166), (916, 52331), (54177, 11358), (9185, 7198), (9185, 7196), (58273, 7262), (5012, 52331), (968, 64567), (142, 65392), (142, 53088), (142, 3904), (142, 65376), (142, 61280), (142, 53056), (142, 36672), (9160, 56375), (140, 1794), (241, 1794), (225, 1794), (193, 1794), (2184, 63351)]
private def lf_10 : List (Nat × Nat) := [(4321, 1794), (8417, 1794), (16577, 1794), (652, 1282), (652, 62835), (652, 1347), (142, 1280), (2440, 62583), (652, 62819), (652, 58723), (142, 63344), (142, 51040), (142, 1856), (3008, 62527), (142, 63328), (142, 59232), (142, 51008), (142, 34624), (11200, 54335), (245, 3850), (49321, 15446), (241, 3854), (225, 3854), (193, 3854), (51369, 13398), (4321, 3854), (8417, 3854), (16577, 3854), (246, 3848), (753, 3340), (705, 3340), (640, 64895)]
private def lf_11 : List (Nat × Nat) := [(4833, 3340), (8929, 3340), (398, 3072), (131, 3852), (242, 3852), (226, 3852), (194, 3852), (130, 3852), (642, 3340), (2178, 1804), (4322, 3852), (8386, 3852), (16578, 3852), (32899, 3852), (906, 64628), (49323, 16212), (49323, 15956), (49335, 3912), (49335, 16200), (49335, 12104), (135, 65400), (134, 65400), (49319, 16216), (390, 64632), (646, 64632), (49287, 16248), (32903, 32632), (898, 64636), (254, 3840), (250, 3844), (51371, 13396), (2946, 62588)]
private def lf_12 : List (Nat × Nat) := [(2954, 62580), (51371, 14164), (51371, 13908), (49327, 16208), (49343, 3904), (49343, 16192), (49343, 12096), (437, 52298), (436, 52299), (948, 52299), (4532, 52299), (8628, 52299), (33205, 19530), (16821, 35914), (12757, 19498), (16820, 35915), (12502, 19496), (17332, 35915), (20916, 35915), (25012, 35915)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 134 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 134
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 3 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 2

private def g_s2 : Graph := extend g_s1 9 10

private def g_s3 : Graph := extend g_s2 11 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 1 3) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 242) (b := 3084) sub' (by decide)
  · exact good_sound (a := 226) (b := 3084) sub' (by decide)
  · exact good_sound (a := 194) (b := 3084) sub' (by decide)
  · exact good_sound (a := 130) (b := 3084) sub' (by decide)
  · exact good_sound (a := 898) (b := 3084) sub' (by decide)
  · exact good_sound (a := 642) (b := 3084) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2178) (b := 1036) sub' (by decide)
  · exact good_sound (a := 4322) (b := 3084) sub' (by decide)
  · exact good_sound (a := 8386) (b := 3084) sub' (by decide)
  · exact good_sound (a := 16578) (b := 3084) sub' (by decide)
  · exact good_sound (a := 32899) (b := 3084) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 396) (b := 3075) sub' (by decide)
  · exact good_sound (a := 396) (b := 3074) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 396) (b := 64627) sub' (by decide)
  · exact good_sound (a := 396) (b := 52323) sub' (by decide)
  · exact good_sound (a := 396) (b := 3139) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 142) (b := 3840) sub' (by decide)
  · exact good_sound (a := 142) (b := 3584) sub' (by decide)
  · exact good_sound (a := 142) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 396) (b := 64611) sub' (by decide)
  · exact good_sound (a := 396) (b := 60515) sub' (by decide)
  · exact good_sound (a := 396) (b := 52291) sub' (by decide)
  · exact good_sound (a := 396) (b := 35907) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 50089) (b := 15446) sub' (by decide)
  · exact good_sound (a := 1009) (b := 3084) sub' (by decide)
  · exact good_sound (a := 993) (b := 3084) sub' (by decide)
  · exact good_sound (a := 961) (b := 3084) sub' (by decide)
  · exact good_sound (a := 896) (b := 64639) sub' (by decide)
  · exact good_sound (a := 896) (b := 64639) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 52137) (b := 13398) sub' (by decide)
  · exact good_sound (a := 5089) (b := 3084) sub' (by decide)
  · exact good_sound (a := 9185) (b := 3084) sub' (by decide)
  · exact good_sound (a := 17345) (b := 3084) sub' (by decide)
  · exact good_sound (a := 33665) (b := 31870) sub' (by decide)

private def g_s4 : Graph := extend g_0 3 7

private def g_s5 : Graph := extend g_s4 10 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 30 (extend g_s5 11 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 46 (extend g_s5 11 8) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 396) (b := 3075) sub' (by decide)
  · exact good_sound (a := 396) (b := 3074) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 396) (b := 64627) sub' (by decide)
  · exact good_sound (a := 396) (b := 52323) sub' (by decide)
  · exact good_sound (a := 396) (b := 3139) sub' (by decide)
  · exact sound deg 6 30 _ sub' cert_2
  · exact sound deg 5 46 _ sub' cert_3
  · exact good_sound (a := 396) (b := 3586) sub' (by decide)
  · exact good_sound (a := 142) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 396) (b := 64611) sub' (by decide)
  · exact good_sound (a := 396) (b := 60515) sub' (by decide)
  · exact good_sound (a := 396) (b := 52291) sub' (by decide)
  · exact good_sound (a := 396) (b := 35907) sub' (by decide)

private def g_s6 : Graph := extend g_s4 10 7

private def g_s7 : Graph := extend g_s6 11 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 55 (extend g_s7 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 56 (extend g_s7 9 6) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 58 (extend g_s8 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 67 (extend g_s8 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 70 (extend g_s8 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 82 (extend g_s8 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 86 (extend g_s8 0 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 58 _ sub' cert_6
  · exact good_sound (a := 12502) (b := 52265) sub' (by decide)
  · exact sound deg 3 67 _ sub' cert_7
  · exact good_sound (a := 12502) (b := 52265) sub' (by decide)
  · exact sound deg 5 70 _ sub' cert_8
  · exact absurd (by decide) hn
  · exact good_sound (a := 12502) (b := 53033) sub' (by decide)
  · exact good_sound (a := 12502) (b := 52777) sub' (by decide)
  · exact good_sound (a := 12502) (b := 52265) sub' (by decide)
  · exact good_sound (a := 12502) (b := 52265) sub' (by decide)
  · exact sound deg 3 82 _ sub' cert_9
  · exact sound deg 5 86 _ sub' cert_10
  · exact good_sound (a := 12502) (b := 52265) sub' (by decide)
  · exact good_sound (a := 12502) (b := 52265) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 95 (extend g_s7 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 96 (extend g_s7 9 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 904) (b := 64631) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_4
  · exact good_sound (a := 50081) (b := 15454) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_5
  · exact good_sound (a := 896) (b := 64639) sub' (by decide)
  · exact good_sound (a := 896) (b := 64639) sub' (by decide)
  · exact absurd rfl hne
  · exact node_8 deg sub'
  · exact good_sound (a := 2944) (b := 62591) sub' (by decide)
  · exact sound deg 2 95 _ sub' cert_11
  · exact sound deg 2 96 _ sub' cert_12
  · exact good_sound (a := 50049) (b := 15486) sub' (by decide)
  · exact good_sound (a := 33665) (b := 31870) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 97 (extend g_s6 11 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 396) (b := 3075) sub' (by decide)
  · exact good_sound (a := 396) (b := 3074) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 396) (b := 64627) sub' (by decide)
  · exact good_sound (a := 396) (b := 52323) sub' (by decide)
  · exact good_sound (a := 396) (b := 3139) sub' (by decide)
  · exact node_7 deg sub'
  · exact sound deg 4 97 _ sub' cert_13
  · exact good_sound (a := 396) (b := 3586) sub' (by decide)
  · exact good_sound (a := 142) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 396) (b := 64611) sub' (by decide)
  · exact good_sound (a := 396) (b := 60515) sub' (by decide)
  · exact good_sound (a := 396) (b := 52291) sub' (by decide)
  · exact good_sound (a := 396) (b := 35907) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 104 (extend g_s4 10 8) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 396) (b := 1027) sub' (by decide)
  · exact good_sound (a := 396) (b := 1026) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 396) (b := 62579) sub' (by decide)
  · exact good_sound (a := 396) (b := 50275) sub' (by decide)
  · exact good_sound (a := 396) (b := 1091) sub' (by decide)
  · exact node_6 deg sub'
  · exact sound deg 5 104 _ sub' cert_14
  · exact good_sound (a := 396) (b := 1538) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 396) (b := 62563) sub' (by decide)
  · exact good_sound (a := 396) (b := 58467) sub' (by decide)
  · exact good_sound (a := 396) (b := 50243) sub' (by decide)
  · exact good_sound (a := 396) (b := 33859) sub' (by decide)

private def g_s9 : Graph := extend g_0 3 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 118 (extend g_s9 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 119 (extend g_s9 7 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 65406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 245) (b := 3850) sub' (by decide)
  · exact good_sound (a := 49321) (b := 15446) sub' (by decide)
  · exact good_sound (a := 241) (b := 3854) sub' (by decide)
  · exact good_sound (a := 225) (b := 3854) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 118 _ sub' cert_15
  · exact sound deg 6 119 _ sub' cert_16
  · exact good_sound (a := 51369) (b := 13398) sub' (by decide)
  · exact good_sound (a := 4321) (b := 3854) sub' (by decide)
  · exact good_sound (a := 8417) (b := 3854) sub' (by decide)
  · exact good_sound (a := 16577) (b := 3854) sub' (by decide)
  · exact good_sound (a := 32897) (b := 32638) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 132 (extend g_0 3 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 133 (extend g_0 3 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 501) (b := 3082) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49589) (b := 3146) sub' (by decide)
  · exact node_4 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 501) (b := 3594) sub' (by decide)
  · exact good_sound (a := 246) (b := 3080) sub' (by decide)
  · exact good_sound (a := 246) (b := 3080) sub' (by decide)
  · exact good_sound (a := 49589) (b := 15434) sub' (by decide)
  · exact good_sound (a := 49589) (b := 11338) sub' (by decide)
  · exact sound deg 2 132 _ sub' cert_17
  · exact sound deg 2 133 _ sub' cert_18

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30410

theorem PEqualNP.Outside.L_lib_30410 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 13], [5, 6], [6, 15], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30410.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
