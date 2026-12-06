import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30184

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 7 ∧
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
  a.testBit 6 && b.testBit 7 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [175, 0, 0, 176, 1, 177, 2, 178, 0, 179, 180, 181, 174, 182, 183]), (2, [184, 185, 0, 0, 0, 186, 185, 187, 187, 188, 189, 190, 191, 192, 193]), (2, [184, 3, 0, 0, 0, 186, 39, 187, 187, 105, 108, 190, 173, 192, 193]), (0, [0, 0, 4, 194, 195, 196, 197, 0, 198, 199, 200, 201, 202, 203, 204]), (6, [0, 0, 205, 206, 207, 208, 0, 5, 209, 210, 211, 212, 213, 214, 215]), (14, [0, 216, 6, 216, 17, 216, 0, 216, 216, 216, 216, 216, 28, 216, 0]), (7, [217, 0, 7, 218, 219, 220, 12, 0, 0, 221, 222, 223, 224, 225, 226]), (11, [227, 227, 8, 227, 0, 0, 227, 228, 229, 227, 227, 0, 230, 10, 11]), (10, [231, 231, 0, 0, 232, 233, 231, 234, 235, 231, 0, 9, 236, 237, 238]), (3, [239, 239, 240, 0, 0, 241, 239, 240, 242, 239, 239, 0, 243, 244, 245]), (5, [246, 247, 248, 247, 248, 0, 0, 248, 248, 247, 247, 247, 248, 0, 249]), (13, [250, 251, 252, 251, 252, 252, 0, 252, 252, 251, 251, 251, 252, 0, 0]), (11, [227, 227, 13, 227, 0, 0, 227, 228, 228, 227, 227, 0, 230, 15, 16]), (10, [231, 231, 0, 0, 232, 233, 231, 234, 234, 231, 0, 14, 236, 237, 238]), (3, [239, 239, 240, 0, 0, 241, 239, 240, 240, 239, 239, 0, 243, 244, 245]), (5, [246, 247, 248, 247, 248, 0, 0, 248, 248, 247, 247, 247, 248, 0, 249]), (13, [250, 251, 252, 251, 252, 252, 0, 252, 252, 251, 251, 251, 252, 0, 0]), (7, [217, 0, 18, 253, 254, 254, 23, 0, 0, 255, 256, 257, 254, 254, 254]), (11, [227, 227, 19, 227, 0, 0, 227, 228, 229, 227, 227, 0, 230, 21, 22]), (10, [231, 231, 0, 0, 232, 233, 231, 234, 235, 231, 0, 20, 236, 237, 238]), (3, [239, 239, 240, 0, 0, 258, 239, 240, 242, 239, 239, 0, 243, 259, 260]), (5, [246, 247, 248, 247, 248, 0, 0, 248, 248, 247, 247, 247, 248, 0, 249]), (13, [250, 251, 252, 251, 252, 252, 0, 252, 252, 251, 251, 251, 252, 0, 0]), (11, [227, 227, 24, 227, 0, 0, 227, 228, 228, 227, 227, 0, 230, 26, 27]), (10, [231, 231, 0, 0, 232, 233, 231, 234, 234, 231, 0, 25, 236, 237, 238]), (3, [239, 239, 240, 0, 0, 258, 239, 240, 240, 239, 239, 0, 243, 259, 260]), (5, [246, 247, 248, 247, 248, 0, 0, 248, 248, 247, 247, 247, 248, 0, 249]), (13, [250, 251, 252, 251, 252, 252, 0, 252, 252, 251, 251, 251, 252, 0, 0]), (7, [217, 0, 29, 253, 254, 261, 34, 0, 0, 255, 256, 257, 261, 261, 261]), (11, [227, 227, 30, 227, 0, 0, 227, 228, 229, 227, 227, 0, 262, 32, 33]), (10, [231, 231, 0, 0, 232, 233, 231, 234, 235, 231, 0, 31, 263, 237, 238]), (3, [239, 239, 240, 0, 0, 258, 239, 240, 242, 239, 239, 0, 264, 259, 260])]
private def br_1 : List (Nat × List Nat) := [(5, [246, 247, 248, 247, 248, 0, 0, 248, 248, 247, 247, 247, 248, 0, 249]), (12, [265, 266, 267, 266, 267, 0, 0, 267, 267, 266, 266, 266, 0, 268, 269]), (11, [227, 227, 35, 227, 0, 0, 227, 228, 228, 227, 227, 0, 262, 37, 38]), (10, [231, 231, 0, 0, 232, 233, 231, 234, 234, 231, 0, 36, 263, 237, 238]), (3, [239, 239, 240, 0, 0, 258, 239, 240, 240, 239, 239, 0, 264, 259, 260]), (5, [246, 247, 248, 247, 248, 0, 0, 248, 248, 247, 247, 247, 248, 0, 249]), (12, [265, 266, 267, 266, 267, 0, 0, 267, 267, 266, 266, 266, 0, 268, 269]), (12, [265, 40, 267, 62, 267, 0, 0, 267, 267, 72, 75, 83, 0, 270, 271]), (6, [0, 0, 272, 273, 274, 275, 0, 41, 209, 276, 277, 278, 213, 279, 280]), (0, [0, 0, 281, 282, 42, 283, 284, 0, 285, 286, 287, 288, 53, 289, 290]), (7, [219, 0, 43, 218, 219, 219, 48, 0, 0, 221, 222, 223, 219, 219, 219]), (14, [0, 291, 291, 291, 44, 291, 0, 291, 291, 291, 291, 291, 47, 291, 0]), (11, [227, 227, 292, 227, 0, 0, 227, 292, 229, 227, 227, 0, 230, 45, 46]), (5, [246, 293, 248, 293, 248, 0, 0, 248, 248, 293, 293, 293, 248, 0, 249]), (13, [250, 294, 252, 294, 252, 252, 0, 252, 252, 294, 294, 294, 252, 0, 0]), (11, [227, 227, 292, 227, 0, 0, 227, 292, 229, 227, 227, 0, 295, 296, 297]), (14, [0, 291, 291, 291, 49, 291, 0, 291, 291, 291, 291, 291, 52, 291, 0]), (11, [227, 227, 292, 227, 0, 0, 227, 292, 292, 227, 227, 0, 230, 50, 51]), (5, [246, 293, 248, 293, 248, 0, 0, 248, 248, 293, 293, 293, 248, 0, 249]), (13, [250, 294, 252, 294, 252, 252, 0, 252, 252, 294, 294, 294, 252, 0, 0]), (11, [227, 227, 292, 227, 0, 0, 227, 292, 292, 227, 227, 0, 295, 296, 297]), (4, [298, 299, 299, 299, 0, 0, 54, 299, 299, 299, 299, 299, 0, 300, 301]), (14, [0, 302, 302, 302, 302, 302, 0, 302, 302, 302, 302, 302, 55, 302, 0]), (7, [224, 0, 56, 253, 254, 261, 59, 0, 0, 255, 256, 257, 261, 261, 261]), (11, [227, 303, 303, 303, 0, 0, 227, 303, 303, 303, 303, 0, 262, 57, 58]), (5, [246, 304, 304, 304, 304, 0, 0, 304, 304, 304, 304, 304, 248, 0, 249]), (13, [250, 305, 305, 305, 305, 305, 0, 305, 305, 305, 305, 305, 252, 0, 0]), (11, [227, 303, 303, 303, 0, 0, 227, 303, 303, 303, 303, 0, 262, 60, 61]), (5, [246, 304, 304, 304, 304, 0, 0, 304, 304, 304, 304, 304, 248, 0, 249]), (13, [250, 305, 305, 305, 305, 305, 0, 305, 305, 305, 305, 305, 252, 0, 0]), (7, [217, 0, 63, 306, 306, 220, 67, 0, 0, 307, 308, 306, 306, 225, 226]), (10, [309, 309, 0, 0, 310, 311, 309, 64, 312, 309, 0, 313, 314, 315, 316])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 281, 317, 318, 283, 284, 0, 285, 65, 66, 288, 319, 289, 290]), (1, [320, 0, 0, 321, 321, 322, 323, 324, 325, 0, 326, 327, 321, 328, 329]), (9, [330, 330, 0, 331, 331, 332, 330, 333, 334, 0, 0, 335, 331, 336, 337]), (10, [309, 309, 0, 0, 310, 311, 309, 68, 71, 309, 0, 313, 314, 315, 316]), (0, [0, 0, 281, 317, 318, 283, 284, 0, 285, 69, 70, 288, 319, 289, 290]), (1, [320, 0, 0, 321, 321, 322, 323, 324, 324, 0, 326, 327, 321, 328, 329]), (9, [330, 330, 0, 331, 331, 332, 330, 333, 333, 0, 0, 335, 331, 336, 337]), (0, [0, 0, 281, 317, 318, 283, 284, 0, 285, 338, 339, 288, 319, 289, 290]), (1, [340, 0, 0, 341, 342, 343, 323, 73, 74, 0, 344, 345, 346, 347, 348]), (0, [0, 0, 281, 349, 350, 283, 284, 0, 285, 324, 351, 288, 352, 289, 290]), (0, [0, 0, 281, 349, 350, 283, 284, 0, 285, 324, 351, 288, 352, 289, 290]), (7, [217, 0, 76, 308, 308, 220, 79, 0, 0, 307, 308, 308, 308, 225, 226]), (9, [353, 353, 0, 354, 355, 356, 353, 77, 357, 0, 0, 358, 359, 360, 361]), (0, [0, 0, 281, 362, 363, 283, 284, 0, 285, 78, 333, 288, 364, 289, 290]), (1, [365, 0, 0, 366, 326, 367, 323, 324, 368, 0, 326, 369, 326, 370, 371]), (9, [353, 353, 0, 354, 355, 356, 353, 80, 82, 0, 0, 358, 359, 360, 361]), (0, [0, 0, 281, 362, 363, 283, 284, 0, 285, 81, 333, 288, 364, 289, 290]), (1, [365, 0, 0, 366, 326, 367, 323, 324, 324, 0, 326, 369, 326, 370, 371]), (0, [0, 0, 281, 362, 363, 283, 284, 0, 285, 372, 333, 288, 364, 289, 290]), (7, [217, 0, 84, 306, 373, 220, 93, 0, 0, 307, 308, 373, 373, 225, 226]), (3, [374, 374, 85, 0, 0, 375, 374, 89, 376, 374, 374, 0, 264, 377, 378]), (10, [309, 309, 0, 0, 379, 311, 309, 86, 312, 309, 0, 240, 380, 315, 316]), (0, [0, 0, 281, 381, 382, 283, 284, 0, 285, 87, 88, 383, 384, 289, 290]), (1, [320, 0, 0, 321, 385, 322, 323, 324, 325, 0, 326, 386, 387, 328, 329]), (9, [330, 330, 0, 331, 388, 332, 330, 333, 334, 0, 0, 389, 390, 336, 337]), (10, [309, 309, 0, 0, 379, 311, 309, 90, 312, 309, 0, 240, 380, 315, 316]), (0, [0, 0, 281, 317, 382, 283, 284, 0, 285, 91, 92, 383, 384, 289, 290]), (1, [320, 0, 0, 321, 385, 322, 323, 324, 325, 0, 326, 386, 387, 328, 329]), (9, [330, 330, 0, 331, 388, 332, 330, 333, 334, 0, 0, 389, 390, 336, 337]), (3, [374, 374, 94, 0, 0, 375, 374, 99, 104, 374, 374, 0, 264, 377, 378]), (10, [309, 309, 0, 0, 379, 311, 309, 95, 98, 309, 0, 240, 380, 315, 316]), (0, [0, 0, 281, 381, 382, 283, 284, 0, 285, 96, 97, 383, 384, 289, 290])]
private def br_3 : List (Nat × List Nat) := [(1, [320, 0, 0, 321, 385, 322, 323, 324, 324, 0, 326, 386, 387, 328, 329]), (9, [330, 330, 0, 331, 388, 332, 330, 333, 333, 0, 0, 389, 390, 336, 337]), (0, [0, 0, 281, 381, 382, 283, 284, 0, 285, 338, 339, 383, 384, 289, 290]), (10, [309, 309, 0, 0, 379, 311, 309, 100, 103, 309, 0, 240, 380, 315, 316]), (0, [0, 0, 281, 317, 382, 283, 284, 0, 285, 101, 102, 383, 384, 289, 290]), (1, [320, 0, 0, 321, 385, 322, 323, 324, 324, 0, 326, 386, 387, 328, 329]), (9, [330, 330, 0, 331, 388, 332, 330, 333, 333, 0, 0, 389, 390, 336, 337]), (0, [0, 0, 281, 317, 382, 283, 284, 0, 285, 338, 339, 383, 384, 289, 290]), (0, [0, 0, 281, 391, 382, 283, 284, 0, 285, 392, 393, 383, 384, 289, 290]), (0, [0, 0, 106, 194, 195, 196, 197, 0, 198, 107, 200, 201, 202, 203, 204]), (1, [394, 0, 0, 395, 396, 397, 323, 324, 324, 0, 398, 399, 400, 401, 402]), (1, [394, 0, 0, 395, 396, 397, 323, 324, 324, 0, 398, 399, 400, 401, 402]), (9, [403, 403, 0, 404, 405, 406, 403, 109, 172, 0, 0, 407, 408, 409, 410]), (6, [0, 0, 411, 206, 207, 208, 0, 110, 209, 171, 411, 212, 213, 214, 215]), (7, [412, 0, 111, 413, 414, 415, 141, 0, 0, 416, 417, 418, 419, 420, 421]), (0, [0, 0, 333, 194, 195, 196, 197, 0, 198, 112, 333, 201, 202, 203, 204]), (1, [422, 0, 0, 423, 424, 425, 323, 426, 427, 0, 113, 428, 429, 430, 431]), (12, [265, 286, 267, 114, 267, 0, 0, 267, 267, 344, 115, 139, 0, 270, 271]), (10, [432, 432, 0, 0, 310, 311, 432, 433, 312, 309, 0, 313, 314, 315, 316]), (4, [298, 434, 435, 116, 0, 0, 117, 435, 435, 436, 131, 137, 0, 300, 301]), (10, [437, 437, 0, 0, 438, 439, 437, 440, 441, 442, 0, 443, 444, 445, 446]), (14, [0, 447, 118, 447, 123, 447, 0, 447, 447, 126, 447, 447, 448, 447, 0]), (11, [227, 227, 119, 227, 0, 0, 227, 449, 229, 227, 227, 0, 230, 121, 122]), (10, [450, 450, 0, 0, 451, 233, 450, 452, 235, 231, 0, 120, 236, 237, 238]), (3, [239, 239, 453, 0, 0, 454, 239, 453, 242, 239, 239, 0, 243, 455, 456]), (5, [246, 457, 248, 457, 248, 0, 0, 248, 248, 458, 457, 457, 248, 0, 249]), (13, [250, 459, 252, 459, 252, 252, 0, 252, 252, 460, 459, 459, 252, 0, 0]), (10, [450, 450, 0, 0, 438, 124, 450, 452, 235, 231, 0, 125, 236, 461, 462]), (11, [227, 227, 233, 233, 0, 0, 227, 233, 233, 227, 227, 0, 230, 463, 464]), (3, [239, 239, 453, 0, 0, 465, 239, 453, 242, 239, 239, 0, 243, 466, 467]), (11, [468, 468, 127, 468, 0, 0, 468, 449, 469, 470, 468, 0, 471, 129, 130]), (10, [472, 472, 0, 0, 473, 233, 472, 452, 474, 475, 0, 128, 263, 237, 238])]
private def br_4 : List (Nat × List Nat) := [(3, [476, 476, 453, 0, 0, 477, 476, 453, 453, 478, 476, 0, 479, 480, 481]), (5, [246, 457, 248, 457, 248, 0, 0, 248, 248, 458, 457, 457, 248, 0, 482]), (13, [250, 459, 252, 459, 252, 252, 0, 252, 252, 460, 459, 459, 252, 0, 0]), (11, [132, 483, 133, 483, 0, 0, 470, 483, 483, 470, 483, 0, 484, 135, 136]), (14, [0, 485, 227, 485, 227, 227, 0, 227, 227, 468, 485, 485, 227, 227, 0]), (10, [486, 486, 0, 0, 473, 233, 486, 487, 474, 475, 0, 134, 263, 237, 238]), (3, [488, 489, 453, 0, 0, 465, 488, 453, 453, 478, 489, 0, 490, 466, 467]), (5, [246, 491, 248, 491, 248, 0, 0, 248, 248, 458, 491, 491, 248, 0, 492]), (13, [250, 493, 252, 493, 252, 252, 0, 252, 252, 460, 493, 493, 252, 0, 0]), (3, [494, 494, 138, 0, 0, 495, 494, 489, 496, 494, 494, 0, 497, 498, 499]), (10, [437, 437, 0, 0, 379, 439, 437, 500, 441, 442, 0, 453, 444, 445, 446]), (3, [374, 374, 140, 0, 0, 375, 374, 489, 376, 374, 374, 0, 264, 377, 378]), (10, [432, 432, 0, 0, 379, 311, 432, 500, 312, 309, 0, 240, 380, 315, 316]), (0, [0, 0, 333, 194, 195, 196, 197, 0, 198, 142, 333, 201, 202, 203, 204]), (1, [422, 0, 0, 423, 424, 425, 323, 426, 426, 0, 143, 428, 429, 430, 431]), (12, [265, 286, 267, 144, 267, 0, 0, 267, 267, 344, 145, 169, 0, 270, 271]), (10, [432, 432, 0, 0, 310, 311, 432, 433, 433, 309, 0, 313, 314, 315, 316]), (4, [298, 434, 435, 146, 0, 0, 147, 435, 435, 436, 161, 167, 0, 300, 301]), (10, [437, 437, 0, 0, 438, 439, 437, 440, 440, 442, 0, 443, 444, 445, 446]), (14, [0, 447, 148, 447, 153, 447, 0, 447, 447, 156, 447, 447, 448, 447, 0]), (11, [227, 227, 149, 227, 0, 0, 227, 449, 449, 227, 227, 0, 230, 151, 152]), (10, [450, 450, 0, 0, 451, 233, 450, 452, 452, 231, 0, 150, 236, 237, 238]), (3, [239, 239, 453, 0, 0, 454, 239, 453, 453, 239, 239, 0, 243, 455, 456]), (5, [246, 457, 248, 457, 248, 0, 0, 248, 248, 458, 457, 457, 248, 0, 249]), (13, [250, 459, 252, 459, 252, 252, 0, 252, 252, 460, 459, 459, 252, 0, 0]), (10, [450, 450, 0, 0, 438, 154, 450, 452, 452, 231, 0, 155, 236, 461, 462]), (11, [227, 227, 233, 233, 0, 0, 227, 233, 233, 227, 227, 0, 230, 463, 464]), (3, [239, 239, 453, 0, 0, 465, 239, 453, 453, 239, 239, 0, 243, 466, 467]), (11, [468, 468, 157, 468, 0, 0, 468, 449, 449, 470, 468, 0, 471, 159, 160]), (10, [472, 472, 0, 0, 473, 233, 472, 452, 452, 475, 0, 158, 263, 237, 238]), (3, [476, 476, 453, 0, 0, 477, 476, 453, 453, 478, 476, 0, 479, 480, 481]), (5, [246, 457, 248, 457, 248, 0, 0, 248, 248, 458, 457, 457, 248, 0, 482])]
private def br_5 : List (Nat × List Nat) := [(13, [250, 459, 252, 459, 252, 252, 0, 252, 252, 460, 459, 459, 252, 0, 0]), (11, [162, 483, 163, 483, 0, 0, 470, 483, 483, 470, 483, 0, 484, 165, 166]), (14, [0, 485, 227, 485, 227, 227, 0, 227, 227, 468, 485, 485, 227, 227, 0]), (10, [486, 486, 0, 0, 473, 233, 486, 487, 487, 475, 0, 164, 263, 237, 238]), (3, [488, 489, 453, 0, 0, 465, 488, 453, 453, 478, 489, 0, 490, 466, 467]), (5, [246, 491, 248, 491, 248, 0, 0, 248, 248, 458, 491, 491, 248, 0, 492]), (13, [250, 493, 252, 493, 252, 252, 0, 252, 252, 460, 493, 493, 252, 0, 0]), (3, [494, 494, 168, 0, 0, 495, 494, 489, 489, 494, 494, 0, 497, 498, 499]), (10, [437, 437, 0, 0, 379, 439, 437, 500, 500, 442, 0, 453, 444, 445, 446]), (3, [374, 374, 170, 0, 0, 375, 374, 489, 489, 374, 374, 0, 264, 377, 378]), (10, [432, 432, 0, 0, 379, 311, 432, 500, 500, 309, 0, 240, 380, 315, 316]), (1, [422, 0, 0, 423, 424, 425, 501, 502, 502, 0, 503, 428, 429, 430, 431]), (0, [0, 0, 333, 194, 195, 196, 197, 0, 198, 504, 333, 201, 202, 203, 204]), (4, [298, 505, 435, 505, 0, 0, 505, 435, 435, 505, 505, 506, 0, 300, 301]), (4, [298, 507, 435, 508, 0, 0, 507, 435, 435, 509, 510, 511, 0, 300, 301])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(126, 385), (4182, 27049), (4190, 24993), (127, 384), (4182, 28585), (4182, 28073), (4190, 27041), (126, 24961), (126, 16769), (1658, 389), (70, 29105), (5722, 24997), (1659, 388), (582, 29105), (1094, 29105), (5722, 27045), (4166, 25009), (1658, 24965), (1658, 16773), (121, 1926), (113, 1926), (97, 1926), (65, 1926), (321, 1670), (1657, 390), (1145, 902), (2145, 1926), (4161, 1926), (8257, 1926), (16449, 1926), (4180, 28587), (120, 1926)]
private def lf_1 : List (Nat × Nat) := [(112, 1926), (96, 1926), (320, 32447), (1656, 390), (1144, 902), (2144, 1926), (4160, 28607), (8256, 1926), (16448, 1926), (4181, 28586), (70, 129), (70, 30905), (70, 28849), (70, 24737), (70, 32441), (70, 31929), (70, 30897), (70, 28833), (70, 24705), (70, 16513), (3659, 29108), (117, 3978), (3915, 28852), (7755, 25012), (1603, 31164), (1651, 2444), (1635, 2444), (2125, 1922), (1859, 30908), (5699, 27068), (9795, 2444), (17987, 2444)]
private def lf_2 : List (Nat × Nat) := [(1611, 29108), (3683, 396), (7763, 25004), (1867, 28852), (5707, 25012), (3683, 24972), (3683, 16780), (11850, 4533), (4181, 4010), (11851, 4532), (11851, 20916), (20042, 12725), (4181, 12202), (20043, 12724), (71, 30904), (71, 28848), (71, 32440), (71, 31928), (71, 30896), (7762, 25005), (3682, 24973), (3682, 16781), (71, 28832), (7754, 25013), (5699, 2444), (5706, 25013), (3690, 4501), (117, 24458), (3691, 4500), (3691, 29076), (3691, 20884), (3690, 29077)]
private def lf_3 : List (Nat × Nat) := [(3690, 20885), (68, 32699), (2152, 6038), (4176, 28591), (96, 8094), (3688, 4502), (3176, 5014), (2144, 6046), (8256, 8094), (16448, 8094), (69, 8090), (2153, 6038), (97, 8094), (65, 8094), (321, 7838), (3689, 4502), (3177, 5014), (2145, 6046), (8257, 8094), (16449, 8094), (4177, 28590), (113, 3982), (4177, 4014), (4177, 12206), (113, 8078), (113, 32654), (113, 24462), (3690, 405), (4161, 3998), (3690, 24981), (3690, 16789), (4161, 28606)]
private def lf_4 : List (Nat × Nat) := [(4161, 3982), (4161, 4030), (4161, 12222), (71, 6296), (71, 7832), (71, 7320), (1603, 6556), (5714, 27053), (1635, 6556), (1859, 6300), (3683, 4508), (5698, 27069), (9795, 6556), (17987, 6556), (121, 1922), (113, 1922), (4161, 1922), (67, 6556), (581, 6554), (99, 6556), (66, 32701), (581, 386), (323, 6300), (581, 7578), (2147, 4508), (8259, 6556), (16451, 6556), (579, 6556), (1093, 7066), (611, 6556), (1093, 898), (835, 6300)]
private def lf_5 : List (Nat × Nat) := [(2659, 4508), (8771, 6556), (16963, 6556), (1857, 6302), (1345, 6814), (67, 8092), (2155, 6036), (4178, 27053), (99, 8092), (3179, 5012), (2147, 6044), (4162, 27069), (8259, 8092), (16451, 8092), (121, 386), (113, 386), (1093, 386), (4161, 386), (579, 7580), (2667, 5524), (4690, 27053), (611, 7580), (835, 7324), (2659, 5532), (4674, 27069), (8771, 7580), (16963, 7580), (121, 898), (113, 898), (4161, 898), (67, 7580), (2155, 5524)]
private def lf_6 : List (Nat × Nat) := [(99, 7580), (323, 7324), (2147, 5532), (8259, 7580), (16451, 7580), (833, 7326), (71, 6288), (1611, 6548), (1643, 6548), (1867, 6292), (9803, 6548), (17995, 6548), (1651, 396), (5699, 396), (77, 1922), (113, 1934), (2145, 1934), (4161, 1934), (115, 396), (2147, 396), (4163, 396), (627, 396), (2659, 396), (4675, 396), (329, 7830), (1865, 6294), (1353, 6806), (67, 1924), (123, 1924), (115, 1924), (99, 1924), (1147, 900)]
private def lf_7 : List (Nat × Nat) := [(2147, 1924), (4163, 1924), (8259, 1924), (16451, 1924), (579, 1412), (635, 1412), (627, 1412), (611, 1412), (2659, 1412), (4675, 1412), (8771, 1412), (16963, 1412), (1092, 898), (1094, 129), (1094, 30905), (1094, 28849), (1094, 24737), (1095, 640), (4182, 27817), (1094, 30897), (1094, 28833), (1094, 24705), (1094, 16513), (67, 1412), (123, 1412), (115, 1412), (99, 1412), (1605, 386), (323, 1156), (2147, 1412), (4163, 1412), (8259, 1412)]
private def lf_8 : List (Nat × Nat) := [(16451, 1412), (1091, 6556), (637, 1410), (3689, 406), (3691, 404), (3179, 916), (1091, 2460), (2669, 5522), (1635, 2460), (605, 1410), (1859, 2204), (1603, 2460), (3683, 412), (5699, 2460), (9795, 2460), (17987, 2460), (597, 28074), (597, 32170), (597, 3466), (1091, 31164), (1619, 27052), (597, 1410), (3667, 396), (3667, 25004), (3667, 24972), (3667, 16780), (597, 3498), (11339, 5044), (597, 11690), (19531, 13236), (2669, 30098), (2669, 21906)]
private def lf_9 : List (Nat × Nat) := [(1634, 27021), (1634, 18829), (621, 7570), (8781, 7570), (16973, 7570), (3147, 29620), (3403, 29364), (3658, 29109), (7243, 25524), (1091, 31676), (1619, 2444), (1859, 2188), (1603, 2444), (1099, 29620), (3155, 25516), (3155, 908), (5195, 25524), (3155, 25484), (3155, 17292), (11339, 21428), (629, 3466), (629, 7562), (4693, 28074), (1091, 2444), (2637, 1410), (589, 7570), (629, 1418), (4685, 3474), (4693, 3498), (11850, 20917), (4693, 11690), (1611, 2452)]
private def lf_10 : List (Nat × Nat) := [(1643, 2452), (1867, 2196), (5707, 2452), (9803, 2452), (17995, 2452), (589, 1410), (66, 32189), (1604, 386), (4692, 28075), (833, 1158), (1626, 29093), (3674, 29093), (86, 29089), (94, 29089), (606, 29089), (1118, 29089), (2142, 29089)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 175 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 175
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 8 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 6

private def g_s2 : Graph := extend g_s1 2 1

private def g_s3 : Graph := extend g_s2 0 2

private def g_s4 : Graph := extend g_s3 6 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 6 (extend g_s4 14 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 17 (extend g_s4 14 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 28 (extend g_s4 14 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact sound deg 5 6 _ sub' cert_1
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact sound deg 5 17 _ sub' cert_2
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact sound deg 5 28 _ sub' cert_3
  · exact good_sound (a := 4181) (b := 28586) sub' (by decide)
  · exact absurd rfl hne

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4180) (b := 28587) sub' (by decide)
  · exact good_sound (a := 120) (b := 1926) sub' (by decide)
  · exact good_sound (a := 112) (b := 1926) sub' (by decide)
  · exact good_sound (a := 96) (b := 1926) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 320) (b := 32447) sub' (by decide)
  · exact good_sound (a := 1656) (b := 390) sub' (by decide)
  · exact good_sound (a := 1144) (b := 902) sub' (by decide)
  · exact good_sound (a := 2144) (b := 1926) sub' (by decide)
  · exact good_sound (a := 4160) (b := 28607) sub' (by decide)
  · exact good_sound (a := 8256) (b := 1926) sub' (by decide)
  · exact good_sound (a := 16448) (b := 1926) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 121) (b := 1926) sub' (by decide)
  · exact good_sound (a := 113) (b := 1926) sub' (by decide)
  · exact good_sound (a := 97) (b := 1926) sub' (by decide)
  · exact good_sound (a := 65) (b := 1926) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 321) (b := 1670) sub' (by decide)
  · exact good_sound (a := 1657) (b := 390) sub' (by decide)
  · exact good_sound (a := 1145) (b := 902) sub' (by decide)
  · exact good_sound (a := 2145) (b := 1926) sub' (by decide)
  · exact good_sound (a := 4161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 8257) (b := 1926) sub' (by decide)
  · exact good_sound (a := 16449) (b := 1926) sub' (by decide)

private def g_s5 : Graph := extend g_s1 2 6

private def g_s6 : Graph := extend g_s5 12 1

private def g_s7 : Graph := extend g_s6 6 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 42 (extend g_s7 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 53 (extend g_s7 0 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 69) (b := 8090) sub' (by decide)
  · exact good_sound (a := 2153) (b := 6038) sub' (by decide)
  · exact sound deg 5 42 _ sub' cert_4
  · exact good_sound (a := 97) (b := 8094) sub' (by decide)
  · exact good_sound (a := 65) (b := 8094) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 321) (b := 7838) sub' (by decide)
  · exact good_sound (a := 3689) (b := 4502) sub' (by decide)
  · exact good_sound (a := 3177) (b := 5014) sub' (by decide)
  · exact good_sound (a := 2145) (b := 6046) sub' (by decide)
  · exact sound deg 6 53 _ sub' cert_5
  · exact good_sound (a := 8257) (b := 8094) sub' (by decide)
  · exact good_sound (a := 16449) (b := 8094) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 68) (b := 32699) sub' (by decide)
  · exact good_sound (a := 2152) (b := 6038) sub' (by decide)
  · exact good_sound (a := 4176) (b := 28591) sub' (by decide)
  · exact good_sound (a := 96) (b := 8094) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact good_sound (a := 320) (b := 32447) sub' (by decide)
  · exact good_sound (a := 3688) (b := 4502) sub' (by decide)
  · exact good_sound (a := 3176) (b := 5014) sub' (by decide)
  · exact good_sound (a := 2144) (b := 6046) sub' (by decide)
  · exact good_sound (a := 4160) (b := 28607) sub' (by decide)
  · exact good_sound (a := 8256) (b := 8094) sub' (by decide)
  · exact good_sound (a := 16448) (b := 8094) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 62 (extend g_s5 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 72 (extend g_s5 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 75 (extend g_s5 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 83 (extend g_s5 12 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3690) (b := 4501) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact sound deg 5 62 _ sub' cert_6
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact sound deg 3 72 _ sub' cert_7
  · exact sound deg 5 75 _ sub' cert_8
  · exact sound deg 6 83 _ sub' cert_9
  · exact absurd rfl hne
  · exact good_sound (a := 3690) (b := 29077) sub' (by decide)
  · exact good_sound (a := 3690) (b := 20885) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 105 (extend g_s1 2 9) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s1 2 10

private def g_s9 : Graph := extend g_s8 9 7

private def g_s10 : Graph := extend g_s9 6 7

private def g_s11 : Graph := extend g_s10 7 2

private def g_s12 : Graph := extend g_s11 0 9

private def g_s13 : Graph := extend g_s12 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 114 (extend g_s13 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 115 (extend g_s13 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 139 (extend g_s13 12 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3690) (b := 4501) sub' (by decide)
  · exact good_sound (a := 3689) (b := 4502) sub' (by decide)
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact sound deg 2 114 _ sub' cert_11
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact good_sound (a := 3179) (b := 5012) sub' (by decide)
  · exact sound deg 6 115 _ sub' cert_12
  · exact sound deg 3 139 _ sub' cert_13
  · exact absurd rfl hne
  · exact good_sound (a := 3690) (b := 29077) sub' (by decide)
  · exact good_sound (a := 3690) (b := 20885) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 1412) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 123) (b := 1412) sub' (by decide)
  · exact good_sound (a := 115) (b := 1412) sub' (by decide)
  · exact good_sound (a := 99) (b := 1412) sub' (by decide)
  · exact good_sound (a := 66) (b := 32701) sub' (by decide)
  · exact good_sound (a := 1605) (b := 386) sub' (by decide)
  · exact good_sound (a := 323) (b := 1156) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 2147) (b := 1412) sub' (by decide)
  · exact good_sound (a := 4163) (b := 1412) sub' (by decide)
  · exact good_sound (a := 8259) (b := 1412) sub' (by decide)
  · exact good_sound (a := 16451) (b := 1412) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1093) (b := 898) sub' (by decide)
  · exact good_sound (a := 121) (b := 1926) sub' (by decide)
  · exact good_sound (a := 113) (b := 1926) sub' (by decide)
  · exact good_sound (a := 97) (b := 1926) sub' (by decide)
  · exact good_sound (a := 65) (b := 1926) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 321) (b := 1670) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 1093) (b := 898) sub' (by decide)
  · exact good_sound (a := 2145) (b := 1926) sub' (by decide)
  · exact good_sound (a := 4161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 8257) (b := 1926) sub' (by decide)
  · exact good_sound (a := 16449) (b := 1926) sub' (by decide)

private def g_s14 : Graph := extend g_s10 7 6

private def g_s15 : Graph := extend g_s14 0 9

private def g_s16 : Graph := extend g_s15 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 144 (extend g_s16 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 145 (extend g_s16 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 169 (extend g_s16 12 11) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3690) (b := 4501) sub' (by decide)
  · exact good_sound (a := 3689) (b := 4502) sub' (by decide)
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact sound deg 2 144 _ sub' cert_14
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact good_sound (a := 3691) (b := 4500) sub' (by decide)
  · exact good_sound (a := 3179) (b := 5012) sub' (by decide)
  · exact sound deg 6 145 _ sub' cert_15
  · exact sound deg 3 169 _ sub' cert_16
  · exact absurd rfl hne
  · exact good_sound (a := 3690) (b := 29077) sub' (by decide)
  · exact good_sound (a := 3690) (b := 20885) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 1412) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 123) (b := 1412) sub' (by decide)
  · exact good_sound (a := 115) (b := 1412) sub' (by decide)
  · exact good_sound (a := 99) (b := 1412) sub' (by decide)
  · exact good_sound (a := 66) (b := 32701) sub' (by decide)
  · exact good_sound (a := 1605) (b := 386) sub' (by decide)
  · exact good_sound (a := 1605) (b := 386) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 2147) (b := 1412) sub' (by decide)
  · exact good_sound (a := 4163) (b := 1412) sub' (by decide)
  · exact good_sound (a := 8259) (b := 1412) sub' (by decide)
  · exact good_sound (a := 16451) (b := 1412) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1093) (b := 898) sub' (by decide)
  · exact good_sound (a := 121) (b := 1926) sub' (by decide)
  · exact good_sound (a := 113) (b := 1926) sub' (by decide)
  · exact good_sound (a := 97) (b := 1926) sub' (by decide)
  · exact good_sound (a := 65) (b := 1926) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 321) (b := 1670) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 1093) (b := 898) sub' (by decide)
  · exact good_sound (a := 2145) (b := 1926) sub' (by decide)
  · exact good_sound (a := 4161) (b := 1926) sub' (by decide)
  · exact good_sound (a := 8257) (b := 1926) sub' (by decide)
  · exact good_sound (a := 16449) (b := 1926) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1094) (b := 129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 1094) (b := 30905) sub' (by decide)
  · exact good_sound (a := 1094) (b := 28849) sub' (by decide)
  · exact good_sound (a := 1094) (b := 24737) sub' (by decide)
  · exact node_14 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1095) (b := 640) sub' (by decide)
  · exact good_sound (a := 4182) (b := 27817) sub' (by decide)
  · exact good_sound (a := 1094) (b := 30897) sub' (by decide)
  · exact good_sound (a := 1094) (b := 28833) sub' (by decide)
  · exact good_sound (a := 1094) (b := 24705) sub' (by decide)
  · exact good_sound (a := 1094) (b := 16513) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 171 (extend g_s9 6 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1092) (b := 898) sub' (by decide)
  · exact good_sound (a := 120) (b := 1926) sub' (by decide)
  · exact good_sound (a := 112) (b := 1926) sub' (by decide)
  · exact good_sound (a := 96) (b := 1926) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 320) (b := 32447) sub' (by decide)
  · exact sound deg 2 171 _ sub' cert_17
  · exact good_sound (a := 1092) (b := 898) sub' (by decide)
  · exact good_sound (a := 2144) (b := 1926) sub' (by decide)
  · exact good_sound (a := 4160) (b := 28607) sub' (by decide)
  · exact good_sound (a := 8256) (b := 1926) sub' (by decide)
  · exact good_sound (a := 16448) (b := 1926) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 172 (extend g_s8 9 8) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 579) (b := 1412) sub' (by decide)
  · exact good_sound (a := 579) (b := 1412) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 635) (b := 1412) sub' (by decide)
  · exact good_sound (a := 627) (b := 1412) sub' (by decide)
  · exact good_sound (a := 611) (b := 1412) sub' (by decide)
  · exact good_sound (a := 579) (b := 1412) sub' (by decide)
  · exact node_9 deg sub'
  · exact sound deg 2 172 _ sub' cert_18
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2659) (b := 1412) sub' (by decide)
  · exact good_sound (a := 4675) (b := 1412) sub' (by decide)
  · exact good_sound (a := 8771) (b := 1412) sub' (by decide)
  · exact good_sound (a := 16963) (b := 1412) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 173 (extend g_s1 2 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1658) (b := 389) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5722) (b := 24997) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1659) (b := 388) sub' (by decide)
  · exact good_sound (a := 1659) (b := 388) sub' (by decide)
  · exact sound deg 3 105 _ sub' cert_10
  · exact node_8 deg sub'
  · exact good_sound (a := 5722) (b := 27045) sub' (by decide)
  · exact sound deg 2 173 _ sub' cert_19
  · exact good_sound (a := 1658) (b := 24965) sub' (by decide)
  · exact good_sound (a := 1658) (b := 16773) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 174 (extend g_0 8 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4182) (b := 27049) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4190) (b := 24993) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 127) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4182) (b := 28585) sub' (by decide)
  · exact good_sound (a := 4182) (b := 28073) sub' (by decide)
  · exact good_sound (a := 4190) (b := 27041) sub' (by decide)
  · exact sound deg 2 174 _ sub' cert_20
  · exact good_sound (a := 126) (b := 24961) sub' (by decide)
  · exact good_sound (a := 126) (b := 16769) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30184

theorem PEqualNP.Outside.L_lib_30184 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30184.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
