import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29809

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 6], [3, 4], [1, 3], [4, 10], [5, 11], [7, 12], [2, 8], [0, 2], [1, 9], [1, 2], [4, 5], [5, 7], [7, 13], [0, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 7 ∧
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
  a.testBit 1 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [150, 0, 1, 0, 0, 151, 152, 2, 153, 154, 155, 149, 156, 157]), (9, [158, 0, 0, 159, 160, 161, 158, 158, 158, 0, 162, 163, 164, 165]), (4, [166, 167, 3, 114, 0, 0, 168, 115, 169, 170, 147, 0, 171, 172]), (8, [173, 0, 4, 174, 63, 175, 173, 173, 0, 0, 176, 177, 178, 179]), (9, [180, 0, 0, 181, 5, 182, 180, 180, 180, 0, 183, 184, 185, 186]), (6, [187, 6, 0, 188, 28, 189, 0, 187, 0, 41, 190, 191, 192, 193]), (7, [0, 7, 0, 194, 195, 196, 197, 0, 198, 199, 200, 201, 202, 203]), (11, [204, 205, 8, 26, 205, 0, 206, 0, 207, 208, 27, 0, 209, 210]), (0, [0, 9, 0, 211, 13, 212, 0, 213, 18, 22, 214, 215, 216, 217]), (10, [10, 218, 219, 218, 0, 0, 220, 221, 222, 223, 0, 224, 11, 12]), (13, [0, 225, 226, 225, 227, 225, 228, 0, 229, 230, 225, 231, 225, 0]), (5, [232, 233, 234, 233, 235, 0, 236, 0, 237, 238, 233, 239, 0, 240]), (12, [241, 242, 243, 242, 244, 242, 245, 0, 246, 247, 242, 248, 0, 0]), (13, [0, 225, 226, 225, 14, 225, 249, 0, 250, 251, 225, 17, 225, 0]), (10, [227, 218, 219, 218, 0, 0, 252, 227, 253, 254, 0, 224, 15, 16]), (5, [232, 233, 234, 233, 235, 0, 255, 0, 256, 257, 233, 239, 0, 258]), (12, [241, 242, 243, 242, 244, 242, 259, 0, 260, 261, 242, 248, 0, 0]), (10, [231, 218, 219, 218, 0, 0, 252, 221, 253, 254, 0, 224, 262, 263]), (10, [19, 218, 219, 218, 0, 0, 264, 265, 266, 267, 0, 224, 20, 21]), (13, [0, 225, 226, 225, 227, 225, 268, 0, 229, 230, 225, 231, 225, 0]), (5, [269, 233, 234, 233, 235, 0, 270, 0, 237, 238, 233, 239, 0, 271]), (12, [272, 242, 243, 242, 244, 242, 273, 0, 246, 247, 242, 248, 0, 0]), (10, [23, 218, 219, 218, 0, 0, 274, 265, 275, 267, 0, 224, 24, 25]), (13, [0, 225, 226, 225, 227, 225, 276, 0, 277, 230, 225, 231, 225, 0]), (5, [269, 233, 234, 233, 235, 0, 278, 0, 279, 238, 233, 239, 0, 271]), (12, [272, 242, 243, 242, 244, 242, 280, 0, 281, 247, 242, 248, 0, 0]), (2, [282, 0, 0, 0, 283, 284, 282, 282, 282, 282, 285, 286, 287, 288]), (3, [289, 290, 291, 0, 0, 292, 289, 293, 294, 295, 0, 296, 297, 298]), (7, [0, 29, 0, 194, 195, 196, 197, 0, 198, 199, 200, 201, 202, 203]), (11, [204, 205, 30, 39, 205, 0, 206, 0, 207, 208, 40, 0, 209, 210]), (13, [0, 225, 226, 225, 31, 225, 34, 0, 299, 300, 225, 38, 225, 0]), (10, [227, 218, 219, 218, 0, 0, 227, 227, 301, 302, 0, 224, 32, 33])]
private def br_1 : List (Nat × List Nat) := [(5, [269, 233, 234, 233, 235, 0, 236, 0, 303, 304, 233, 239, 0, 258]), (12, [272, 242, 243, 242, 244, 242, 245, 0, 305, 306, 242, 248, 0, 0]), (0, [0, 35, 0, 211, 307, 212, 0, 213, 308, 309, 214, 215, 216, 217]), (10, [228, 218, 219, 218, 0, 0, 220, 221, 301, 302, 0, 224, 36, 37]), (5, [310, 233, 234, 233, 235, 0, 236, 0, 303, 304, 233, 239, 0, 240]), (12, [311, 242, 243, 242, 244, 242, 245, 0, 305, 306, 242, 248, 0, 0]), (10, [231, 218, 219, 218, 0, 0, 231, 231, 301, 302, 0, 224, 262, 263]), (2, [282, 0, 0, 0, 312, 284, 282, 282, 282, 282, 285, 286, 287, 288]), (3, [289, 290, 291, 0, 0, 292, 289, 293, 313, 314, 0, 296, 297, 298]), (7, [0, 42, 0, 194, 195, 196, 197, 0, 198, 199, 200, 201, 202, 203]), (11, [315, 205, 43, 61, 205, 0, 316, 0, 317, 208, 62, 0, 318, 319]), (0, [0, 44, 0, 211, 48, 212, 0, 213, 53, 57, 214, 215, 216, 217]), (10, [45, 218, 219, 218, 0, 0, 220, 221, 320, 223, 0, 224, 46, 47]), (13, [0, 225, 226, 225, 227, 225, 321, 0, 322, 230, 225, 231, 225, 0]), (5, [232, 233, 234, 233, 235, 0, 323, 0, 324, 238, 233, 239, 0, 240]), (12, [241, 242, 243, 242, 244, 242, 325, 0, 326, 247, 242, 248, 0, 0]), (13, [0, 225, 226, 225, 49, 225, 307, 0, 322, 251, 225, 52, 225, 0]), (10, [227, 218, 219, 218, 0, 0, 327, 227, 320, 254, 0, 224, 50, 51]), (5, [232, 233, 234, 233, 235, 0, 328, 0, 324, 257, 233, 239, 0, 258]), (12, [241, 242, 243, 242, 244, 242, 329, 0, 326, 261, 242, 248, 0, 0]), (10, [231, 218, 219, 218, 0, 0, 327, 221, 320, 254, 0, 224, 262, 263]), (10, [54, 218, 219, 218, 0, 0, 330, 331, 320, 332, 0, 224, 55, 56]), (13, [0, 225, 226, 225, 227, 225, 308, 0, 322, 230, 225, 231, 225, 0]), (5, [333, 233, 234, 233, 235, 0, 334, 0, 324, 238, 233, 239, 0, 335]), (12, [336, 242, 243, 242, 244, 242, 337, 0, 326, 247, 242, 248, 0, 0]), (10, [58, 218, 219, 218, 0, 0, 338, 339, 320, 340, 0, 224, 59, 60]), (13, [0, 225, 226, 225, 227, 225, 309, 0, 322, 230, 225, 231, 225, 0]), (5, [341, 233, 234, 233, 235, 0, 342, 0, 324, 238, 233, 239, 0, 343]), (12, [344, 242, 243, 242, 244, 242, 345, 0, 326, 247, 242, 248, 0, 0]), (2, [282, 0, 0, 0, 312, 284, 282, 282, 282, 282, 285, 346, 287, 288]), (3, [289, 290, 291, 0, 0, 292, 289, 347, 348, 349, 0, 350, 297, 298]), (9, [180, 0, 0, 181, 64, 182, 180, 180, 180, 0, 183, 184, 185, 186])]
private def br_2 : List (Nat × List Nat) := [(6, [187, 65, 0, 188, 88, 189, 0, 187, 0, 101, 190, 191, 192, 193]), (7, [0, 66, 0, 194, 195, 196, 197, 0, 198, 199, 200, 201, 202, 203]), (11, [204, 205, 67, 86, 205, 0, 206, 0, 207, 351, 87, 0, 209, 210]), (0, [0, 68, 0, 211, 72, 212, 0, 213, 77, 81, 214, 215, 216, 217]), (10, [69, 218, 219, 218, 0, 0, 220, 221, 222, 352, 0, 224, 70, 71]), (13, [0, 225, 226, 225, 227, 225, 228, 0, 229, 353, 225, 231, 225, 0]), (5, [232, 233, 234, 233, 235, 0, 236, 0, 237, 354, 233, 239, 0, 240]), (12, [241, 242, 243, 242, 244, 242, 245, 0, 246, 355, 242, 248, 0, 0]), (13, [0, 225, 226, 225, 73, 225, 249, 0, 250, 353, 225, 76, 225, 0]), (10, [227, 218, 219, 218, 0, 0, 252, 227, 253, 352, 0, 224, 74, 75]), (5, [232, 233, 234, 233, 235, 0, 255, 0, 256, 354, 233, 239, 0, 258]), (12, [241, 242, 243, 242, 244, 242, 259, 0, 260, 355, 242, 248, 0, 0]), (10, [231, 218, 219, 218, 0, 0, 252, 221, 253, 352, 0, 224, 262, 263]), (10, [78, 218, 219, 218, 0, 0, 264, 265, 266, 352, 0, 224, 79, 80]), (13, [0, 225, 226, 225, 227, 225, 268, 0, 229, 353, 225, 231, 225, 0]), (5, [269, 233, 234, 233, 235, 0, 270, 0, 237, 354, 233, 239, 0, 271]), (12, [272, 242, 243, 242, 244, 242, 273, 0, 246, 355, 242, 248, 0, 0]), (13, [0, 225, 226, 225, 82, 225, 276, 0, 277, 353, 225, 85, 225, 0]), (10, [227, 218, 219, 218, 0, 0, 274, 227, 275, 352, 0, 224, 83, 84]), (5, [269, 233, 234, 233, 235, 0, 278, 0, 279, 354, 233, 239, 0, 258]), (12, [272, 242, 243, 242, 244, 242, 280, 0, 281, 355, 242, 248, 0, 0]), (10, [231, 218, 219, 218, 0, 0, 274, 231, 275, 352, 0, 224, 262, 263]), (2, [282, 0, 0, 0, 283, 284, 282, 282, 282, 282, 285, 286, 287, 288]), (3, [289, 290, 291, 0, 0, 292, 289, 293, 294, 356, 0, 296, 297, 298]), (7, [0, 89, 0, 194, 195, 196, 197, 0, 198, 199, 200, 201, 202, 203]), (11, [204, 205, 90, 99, 205, 0, 206, 0, 207, 351, 100, 0, 209, 210]), (13, [0, 225, 226, 225, 91, 225, 94, 0, 299, 353, 225, 98, 225, 0]), (10, [227, 218, 219, 218, 0, 0, 227, 227, 301, 352, 0, 224, 92, 93]), (5, [269, 233, 234, 233, 235, 0, 236, 0, 303, 354, 233, 239, 0, 258]), (12, [272, 242, 243, 242, 244, 242, 245, 0, 305, 355, 242, 248, 0, 0]), (0, [0, 95, 0, 211, 307, 212, 0, 213, 308, 309, 214, 215, 216, 217]), (10, [228, 218, 219, 218, 0, 0, 220, 221, 301, 352, 0, 224, 96, 97])]
private def br_3 : List (Nat × List Nat) := [(5, [310, 233, 234, 233, 235, 0, 236, 0, 303, 354, 233, 239, 0, 240]), (12, [311, 242, 243, 242, 244, 242, 245, 0, 305, 355, 242, 248, 0, 0]), (10, [231, 218, 219, 218, 0, 0, 231, 231, 301, 352, 0, 224, 262, 263]), (2, [282, 0, 0, 0, 312, 284, 282, 282, 282, 282, 285, 286, 287, 288]), (3, [289, 290, 291, 0, 0, 292, 289, 293, 313, 356, 0, 296, 297, 298]), (7, [0, 102, 0, 194, 195, 196, 197, 0, 198, 199, 200, 201, 202, 203]), (11, [315, 205, 103, 112, 205, 0, 316, 0, 317, 351, 113, 0, 318, 319]), (13, [0, 225, 226, 225, 104, 225, 107, 0, 322, 353, 225, 111, 225, 0]), (10, [227, 218, 219, 218, 0, 0, 227, 227, 320, 352, 0, 224, 105, 106]), (5, [357, 233, 234, 233, 235, 0, 323, 0, 324, 354, 233, 239, 0, 258]), (12, [358, 242, 243, 242, 244, 242, 325, 0, 326, 355, 242, 248, 0, 0]), (0, [0, 108, 0, 211, 307, 212, 0, 213, 308, 309, 214, 215, 216, 217]), (10, [321, 218, 219, 218, 0, 0, 220, 221, 320, 352, 0, 224, 109, 110]), (5, [310, 233, 234, 233, 235, 0, 323, 0, 324, 354, 233, 239, 0, 240]), (12, [311, 242, 243, 242, 244, 242, 325, 0, 326, 355, 242, 248, 0, 0]), (10, [231, 218, 219, 218, 0, 0, 231, 231, 320, 352, 0, 224, 262, 263]), (2, [282, 0, 0, 0, 312, 284, 282, 282, 282, 282, 285, 346, 287, 288]), (3, [289, 290, 291, 0, 0, 292, 289, 347, 348, 356, 0, 350, 297, 298]), (2, [359, 0, 0, 0, 312, 360, 359, 359, 359, 359, 361, 362, 363, 364]), (10, [116, 123, 365, 365, 0, 0, 125, 365, 129, 340, 0, 366, 134, 140]), (11, [315, 205, 117, 120, 205, 0, 316, 0, 207, 351, 121, 0, 318, 319]), (9, [367, 0, 0, 368, 118, 369, 367, 367, 367, 0, 370, 119, 371, 372]), (13, [0, 225, 226, 225, 227, 225, 321, 0, 229, 373, 225, 374, 225, 0]), (13, [0, 375, 376, 375, 375, 375, 321, 0, 229, 373, 377, 231, 375, 0]), (2, [282, 0, 0, 0, 378, 284, 282, 282, 282, 282, 285, 346, 287, 288]), (2, [379, 0, 0, 0, 378, 380, 379, 381, 379, 382, 122, 346, 383, 384]), (3, [385, 386, 347, 0, 0, 387, 388, 347, 389, 390, 0, 391, 392, 393]), (2, [394, 0, 0, 0, 395, 396, 394, 394, 394, 394, 124, 397, 398, 399]), (3, [385, 386, 347, 0, 0, 387, 388, 347, 389, 390, 0, 391, 392, 393]), (0, [0, 220, 0, 126, 327, 400, 0, 401, 402, 403, 127, 404, 405, 406]), (2, [407, 0, 0, 0, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417]), (2, [407, 0, 0, 0, 408, 409, 418, 419, 420, 421, 128, 422, 416, 417])]
private def br_4 : List (Nat × List Nat) := [(3, [385, 386, 423, 0, 0, 387, 424, 425, 389, 390, 0, 391, 392, 393]), (2, [426, 0, 0, 0, 427, 428, 426, 381, 130, 382, 133, 346, 429, 430]), (6, [431, 431, 0, 431, 431, 431, 0, 432, 0, 131, 433, 434, 431, 431]), (11, [315, 282, 132, 282, 282, 0, 316, 0, 317, 351, 379, 0, 318, 319]), (8, [435, 0, 436, 437, 438, 439, 435, 436, 0, 0, 440, 441, 442, 443]), (3, [385, 386, 347, 0, 0, 387, 388, 347, 389, 390, 0, 391, 392, 393]), (5, [357, 235, 135, 137, 235, 0, 323, 0, 237, 444, 138, 239, 0, 445]), (9, [446, 0, 0, 447, 234, 136, 446, 446, 446, 0, 448, 449, 450, 451]), (11, [315, 452, 369, 452, 452, 0, 316, 0, 207, 351, 453, 0, 318, 319]), (2, [454, 0, 0, 0, 455, 456, 454, 454, 454, 454, 457, 458, 459, 460]), (2, [461, 0, 0, 0, 455, 456, 461, 461, 461, 461, 139, 462, 463, 464]), (3, [385, 386, 465, 0, 0, 387, 388, 465, 389, 390, 0, 391, 392, 393]), (11, [315, 205, 141, 144, 205, 0, 316, 0, 207, 351, 145, 0, 318, 319]), (9, [367, 0, 0, 368, 142, 369, 367, 367, 367, 0, 370, 143, 371, 372]), (12, [358, 242, 243, 242, 244, 242, 325, 0, 246, 466, 242, 467, 0, 0]), (12, [358, 468, 469, 468, 468, 468, 325, 0, 246, 466, 470, 248, 0, 0]), (2, [282, 0, 0, 0, 312, 284, 282, 282, 282, 282, 285, 346, 287, 288]), (2, [379, 0, 0, 0, 312, 380, 379, 381, 379, 382, 146, 346, 383, 384]), (3, [385, 386, 347, 0, 0, 387, 388, 347, 389, 390, 0, 391, 392, 393]), (2, [471, 0, 0, 0, 312, 472, 471, 471, 471, 471, 148, 473, 474, 475]), (3, [385, 386, 476, 0, 0, 387, 388, 476, 389, 390, 0, 391, 392, 393]), (4, [166, 167, 477, 477, 0, 0, 168, 477, 169, 170, 477, 0, 171, 172])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(323, 15548), (12643, 3228), (322, 15549), (258, 15613), (514, 15613), (13667, 2204), (12611, 3260), (8515, 7356), (6, 961), (6, 16377), (6, 15345), (6, 13281), (6, 16369), (6, 15329), (6, 13249), (6, 9153), (339, 13484), (18, 14317), (338, 13485), (274, 13549), (530, 13549), (12627, 1196), (8531, 5292), (30, 449), (22, 13801), (30, 12769), (30, 13793), (30, 14817), (30, 12737), (30, 8641), (30, 961), (22, 14313)]
private def lf_1 : List (Nat × Nat) := [(30, 13281), (30, 14305), (30, 15329), (30, 13249), (30, 9153), (30, 193), (22, 13545), (30, 12513), (30, 13537), (30, 14561), (30, 12481), (30, 8385), (22, 13480), (13359, 2192), (30, 12448), (13359, 3024), (13359, 2960), (13359, 2704), (30, 13472), (30, 14496), (30, 12416), (30, 8320), (2131, 13484), (2066, 14317), (2130, 13485), (2322, 13549), (2578, 13805), (14419, 1196), (10323, 5292), (22, 13481), (30, 12449), (30, 129)]
private def lf_2 : List (Nat × Nat) := [(30, 13473), (30, 14497), (30, 12417), (30, 8321), (1034, 15345), (1038, 15345), (12339, 1996), (12339, 1164), (12339, 1932), (12339, 1676), (3086, 13297), (13354, 3025), (13358, 3025), (12338, 1997), (12402, 1165), (12594, 1229), (12850, 1485), (14386, 1997), (51, 13452), (1066, 3025), (1070, 3025), (50, 14285), (114, 13453), (306, 13517), (562, 13773), (2098, 14285), (8243, 5260), (4147, 9356), (5162, 3025), (5166, 3025), (4146, 10189), (4210, 9357)]
private def lf_3 : List (Nat × Nat) := [(4402, 9421), (4658, 9677), (6194, 10189), (13418, 2193), (13610, 2193), (13866, 2193), (1098, 14513), (1290, 14513), (1546, 14513), (1130, 2193), (1322, 2193), (1578, 2193), (8242, 6093), (5226, 2193), (5418, 2193), (5674, 2193), (15374, 1009), (11278, 5105), (1098, 15281), (12403, 1164), (12403, 1932), (12403, 1676), (13418, 2961), (115, 13452), (1130, 2961), (8307, 5260), (4211, 9356), (5226, 2961), (1098, 15025), (1290, 15025), (13418, 2705), (13610, 2705)]
private def lf_4 : List (Nat × Nat) := [(1130, 2705), (1322, 2705), (5226, 2705), (5418, 2705), (2074, 965), (13419, 2196), (2074, 13285), (2074, 14309), (12411, 2180), (2074, 13253), (2074, 9157), (3090, 973), (10, 16369), (14, 16369), (3090, 13293), (12403, 140), (12403, 908), (12403, 652), (12403, 2188), (3090, 13261), (3090, 9165), (13610, 2257), (13866, 2257), (1290, 14577), (1546, 14577), (1322, 2257), (1578, 2257), (5418, 2257), (5674, 2257), (13422, 2193), (13422, 2961), (13422, 2705)]
private def lf_5 : List (Nat × Nat) := [(51, 14284), (4147, 10188), (13675, 2196), (266, 15601), (522, 15601), (2387, 13484), (2386, 13485), (2322, 14061), (14675, 1196), (10579, 5292), (1290, 15089), (12658, 1165), (13610, 2769), (370, 13453), (1322, 2769), (4466, 9357), (5418, 2769), (1102, 14513), (1134, 2193), (5230, 2193), (1102, 15281), (12595, 1164), (12595, 1676), (307, 13452), (1134, 2961), (8499, 5260), (4403, 9356), (5230, 2961), (1102, 15025), (12851, 1164), (12659, 1676), (563, 13452)]
private def lf_6 : List (Nat × Nat) := [(1134, 2705), (8755, 5260), (4659, 9356), (5230, 2705), (12667, 2180), (12659, 140), (266, 16113), (12659, 652), (12659, 2188), (2578, 13549), (1546, 14833), (13866, 2513), (1578, 2513), (5674, 2513), (522, 15857), (371, 13452), (4467, 9356), (26, 965), (26, 13285), (26, 14309), (26, 15333), (26, 13253), (26, 9157), (12659, 1164), (12659, 3212), (2078, 961), (2070, 14313), (2078, 13281), (2078, 14305), (2078, 13249), (2078, 9153), (12850, 1229)]
private def lf_7 : List (Nat × Nat) := [(15402, 977), (12346, 3009), (12350, 3009), (13370, 3009), (1355, 14516), (3098, 965), (3098, 13285), (12667, 132), (12667, 644), (3098, 13253), (3098, 9157), (331, 15540), (10, 16373), (12651, 3220), (330, 15541), (266, 15605), (522, 15605), (14699, 1172), (12619, 3252), (8523, 7348), (1034, 965), (1034, 15349), (1034, 13285), (1034, 15333), (1034, 13253), (1034, 9157), (1102, 12449), (1102, 129), (12595, 1228), (12851, 1228), (1102, 14497), (1102, 12417)]
private def lf_8 : List (Nat × Nat) := [(1102, 8321), (1354, 133), (13355, 2196), (1354, 12453), (12347, 964), (12347, 132), (12347, 900), (12347, 644), (12347, 1988), (12347, 2180), (1354, 12421), (1354, 8325), (13371, 964), (13371, 132), (13371, 900), (13371, 644), (13371, 2180), (14, 15537), (78, 15537), (13363, 140), (1290, 197), (1290, 14581), (1290, 12517), (1290, 12485), (1290, 8389), (12411, 900), (1290, 193), (13435, 900), (14459, 900), (2078, 449), (12923, 388), (12915, 1420)]
private def lf_9 : List (Nat × Nat) := [(13931, 2452), (2078, 12769), (12923, 1412), (12923, 2436), (2078, 12737), (2078, 8641), (562, 13517), (8563, 5260), (62, 961), (54, 14281), (62, 14273), (62, 3009), (62, 13249), (62, 9153), (2074, 13281), (3098, 13281), (58, 965), (1066, 3029), (13643, 164), (58, 14277), (58, 3013), (58, 13253), (58, 9157), (1082, 965), (1082, 3013), (1082, 13253), (1082, 9157), (1074, 973), (4658, 9421), (7210, 977), (4154, 3009), (4158, 3009)]
private def lf_10 : List (Nat × Nat) := [(5178, 3009), (1050, 965), (1050, 13285), (1050, 15333), (1050, 13253), (1050, 9157), (1042, 973), (14691, 1180)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 150 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 150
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 1 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 7

private def g_s2 : Graph := extend g_s1 4 2

private def g_s3 : Graph := extend g_s2 8 2

private def g_s4 : Graph := extend g_s3 9 4

private def g_s5 : Graph := extend g_s4 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 7 (extend g_s5 7 1) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13480) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2192) sub' (by decide)
  · exact good_sound (a := 30) (b := 12448) sub' (by decide)
  · exact good_sound (a := 13359) (b := 3024) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13359) (b := 2960) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2704) sub' (by decide)
  · exact good_sound (a := 30) (b := 13472) sub' (by decide)
  · exact good_sound (a := 30) (b := 14496) sub' (by decide)
  · exact good_sound (a := 30) (b := 12416) sub' (by decide)
  · exact good_sound (a := 30) (b := 8320) sub' (by decide)

private def g_s6 : Graph := extend g_s4 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 29 (extend g_s6 7 1) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 29 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13480) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2192) sub' (by decide)
  · exact good_sound (a := 30) (b := 12448) sub' (by decide)
  · exact good_sound (a := 13359) (b := 3024) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13359) (b := 2960) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2704) sub' (by decide)
  · exact good_sound (a := 30) (b := 13472) sub' (by decide)
  · exact good_sound (a := 30) (b := 14496) sub' (by decide)
  · exact good_sound (a := 30) (b := 12416) sub' (by decide)
  · exact good_sound (a := 30) (b := 8320) sub' (by decide)

private def g_s7 : Graph := extend g_s4 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 42 (extend g_s7 7 1) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 42 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13480) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2192) sub' (by decide)
  · exact good_sound (a := 30) (b := 12448) sub' (by decide)
  · exact good_sound (a := 13359) (b := 3024) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13359) (b := 2960) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2704) sub' (by decide)
  · exact good_sound (a := 30) (b := 13472) sub' (by decide)
  · exact good_sound (a := 30) (b := 14496) sub' (by decide)
  · exact good_sound (a := 30) (b := 12416) sub' (by decide)
  · exact good_sound (a := 30) (b := 8320) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13545) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 30) (b := 12513) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 30) (b := 13537) sub' (by decide)
  · exact good_sound (a := 30) (b := 14561) sub' (by decide)
  · exact good_sound (a := 30) (b := 12481) sub' (by decide)
  · exact good_sound (a := 30) (b := 8385) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 14313) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 30) (b := 13281) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30) (b := 14305) sub' (by decide)
  · exact good_sound (a := 30) (b := 15329) sub' (by decide)
  · exact good_sound (a := 30) (b := 13249) sub' (by decide)
  · exact good_sound (a := 30) (b := 9153) sub' (by decide)

private def g_s8 : Graph := extend g_s2 8 4

private def g_s9 : Graph := extend g_s8 9 4

private def g_s10 : Graph := extend g_s9 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 66 (extend g_s10 7 1) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 66 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13480) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2192) sub' (by decide)
  · exact good_sound (a := 30) (b := 12448) sub' (by decide)
  · exact good_sound (a := 13359) (b := 3024) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13359) (b := 2960) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2704) sub' (by decide)
  · exact good_sound (a := 30) (b := 13472) sub' (by decide)
  · exact good_sound (a := 30) (b := 14496) sub' (by decide)
  · exact good_sound (a := 30) (b := 12416) sub' (by decide)
  · exact good_sound (a := 30) (b := 8320) sub' (by decide)

private def g_s11 : Graph := extend g_s9 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 89 (extend g_s11 7 1) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 89 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13480) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2192) sub' (by decide)
  · exact good_sound (a := 30) (b := 12448) sub' (by decide)
  · exact good_sound (a := 13359) (b := 3024) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13359) (b := 2960) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2704) sub' (by decide)
  · exact good_sound (a := 30) (b := 13472) sub' (by decide)
  · exact good_sound (a := 30) (b := 14496) sub' (by decide)
  · exact good_sound (a := 30) (b := 12416) sub' (by decide)
  · exact good_sound (a := 30) (b := 8320) sub' (by decide)

private def g_s12 : Graph := extend g_s9 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 102 (extend g_s12 7 1) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 102 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13480) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2192) sub' (by decide)
  · exact good_sound (a := 30) (b := 12448) sub' (by decide)
  · exact good_sound (a := 13359) (b := 3024) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13359) (b := 2960) sub' (by decide)
  · exact good_sound (a := 13359) (b := 2704) sub' (by decide)
  · exact good_sound (a := 30) (b := 13472) sub' (by decide)
  · exact good_sound (a := 30) (b := 14496) sub' (by decide)
  · exact good_sound (a := 30) (b := 12416) sub' (by decide)
  · exact good_sound (a := 30) (b := 8320) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 13545) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 30) (b := 12513) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 30) (b := 13537) sub' (by decide)
  · exact good_sound (a := 30) (b := 14561) sub' (by decide)
  · exact good_sound (a := 30) (b := 12481) sub' (by decide)
  · exact good_sound (a := 30) (b := 8385) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 14313) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 30) (b := 13281) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30) (b := 14305) sub' (by decide)
  · exact good_sound (a := 30) (b := 15329) sub' (by decide)
  · exact good_sound (a := 30) (b := 13249) sub' (by decide)
  · exact good_sound (a := 30) (b := 9153) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 22) (b := 13801) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 30) (b := 12769) sub' (by decide)
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 30) (b := 13793) sub' (by decide)
  · exact good_sound (a := 30) (b := 14817) sub' (by decide)
  · exact good_sound (a := 30) (b := 12737) sub' (by decide)
  · exact good_sound (a := 30) (b := 8641) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 114 (extend g_s1 4 3) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s1 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 116 (extend g_s13 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 123 (extend g_s13 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 125 (extend g_s13 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 129 (extend g_s13 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 134 (extend g_s13 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 140 (extend g_s13 10 13) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 116 _ sub' cert_8
  · exact sound deg 3 123 _ sub' cert_9
  · exact good_sound (a := 12659) (b := 1164) sub' (by decide)
  · exact good_sound (a := 12659) (b := 1164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 125 _ sub' cert_10
  · exact good_sound (a := 12659) (b := 1164) sub' (by decide)
  · exact sound deg 5 129 _ sub' cert_11
  · exact good_sound (a := 12659) (b := 1676) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12659) (b := 3212) sub' (by decide)
  · exact sound deg 4 134 _ sub' cert_12
  · exact sound deg 4 140 _ sub' cert_13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 147 (extend g_s1 4 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 339) (b := 13484) sub' (by decide)
  · exact good_sound (a := 18) (b := 14317) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 2 114 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 338) (b := 13485) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 274) (b := 13549) sub' (by decide)
  · exact good_sound (a := 530) (b := 13549) sub' (by decide)
  · exact sound deg 3 147 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 12627) (b := 1196) sub' (by decide)
  · exact good_sound (a := 8531) (b := 5292) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 149 (extend g_0 1 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 323) (b := 15548) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12643) (b := 3228) sub' (by decide)
  · exact good_sound (a := 322) (b := 15549) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 258) (b := 15613) sub' (by decide)
  · exact good_sound (a := 514) (b := 15613) sub' (by decide)
  · exact good_sound (a := 13667) (b := 2204) sub' (by decide)
  · exact sound deg 2 149 _ sub' cert_15
  · exact good_sound (a := 12611) (b := 3260) sub' (by decide)
  · exact good_sound (a := 8515) (b := 7356) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29809

theorem PEqualNP.Outside.L_lib_29809 : let N : List (List ℕ) := [[2, 6], [3, 4], [1, 3], [4, 10], [5, 11], [7, 12], [2, 8], [0, 2], [1, 9], [1, 2], [4, 5], [5, 7], [7, 13], [0, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29809.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
