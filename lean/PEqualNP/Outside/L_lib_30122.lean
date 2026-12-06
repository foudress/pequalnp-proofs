import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30122

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [0, 13], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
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
  a.testBit 9 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [155, 1, 156, 0, 0, 157, 112, 158, 159, 156, 0, 160, 113, 114]), (8, [161, 2, 0, 162, 163, 164, 165, 161, 0, 0, 94, 166, 161, 161]), (13, [0, 0, 167, 168, 169, 170, 171, 172, 173, 3, 174, 175, 176, 0]), (12, [0, 4, 177, 178, 179, 180, 181, 182, 183, 47, 184, 185, 0, 0]), (9, [186, 0, 0, 187, 188, 189, 190, 191, 192, 0, 5, 193, 6, 194]), (2, [195, 196, 0, 0, 197, 198, 199, 200, 201, 202, 0, 203, 196, 204]), (7, [205, 0, 7, 206, 207, 208, 209, 0, 0, 24, 41, 210, 205, 205]), (0, [0, 0, 8, 211, 212, 213, 214, 0, 12, 16, 20, 215, 216, 216]), (1, [9, 0, 0, 0, 217, 10, 218, 219, 220, 221, 222, 11, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 227, 228, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 236, 237, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 246, 247, 242, 248, 0, 249, 250]), (1, [13, 0, 0, 0, 251, 14, 252, 253, 220, 221, 222, 15, 254, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 255, 228, 225, 229, 225, 256, 231]), (11, [257, 233, 234, 233, 0, 0, 258, 259, 237, 233, 238, 0, 260, 240]), (3, [261, 242, 243, 0, 0, 262, 263, 264, 247, 242, 248, 0, 265, 250]), (1, [17, 0, 0, 0, 217, 18, 218, 266, 220, 221, 222, 19, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 267, 228, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 268, 237, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 269, 247, 242, 248, 0, 249, 250]), (5, [0, 270, 270, 270, 21, 0, 0, 271, 272, 270, 23, 270, 230, 273]), (2, [274, 275, 0, 0, 22, 276, 277, 278, 279, 280, 0, 281, 274, 282]), (11, [283, 284, 284, 284, 0, 0, 285, 286, 287, 284, 283, 0, 283, 288]), (1, [229, 0, 0, 0, 289, 290, 291, 292, 220, 221, 222, 293, 229, 224]), (0, [0, 0, 25, 211, 212, 213, 214, 0, 29, 33, 37, 215, 216, 216]), (1, [26, 0, 0, 0, 217, 27, 218, 219, 294, 221, 222, 28, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 227, 295, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 236, 296, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 246, 297, 242, 248, 0, 249, 250]), (1, [30, 0, 0, 0, 251, 31, 252, 253, 298, 221, 222, 32, 254, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 255, 299, 225, 229, 225, 256, 231]), (11, [257, 233, 234, 233, 0, 0, 258, 259, 300, 233, 238, 0, 260, 240])]
private def br_1 : List (Nat × List Nat) := [(3, [261, 242, 243, 0, 0, 262, 263, 264, 301, 242, 248, 0, 265, 250]), (1, [34, 0, 0, 0, 217, 35, 218, 266, 302, 221, 222, 36, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 267, 299, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 268, 300, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 269, 301, 242, 248, 0, 249, 250]), (5, [0, 270, 270, 270, 38, 0, 0, 271, 272, 270, 40, 270, 230, 273]), (2, [274, 275, 0, 0, 39, 276, 277, 278, 279, 280, 0, 281, 274, 282]), (11, [283, 284, 284, 284, 0, 0, 285, 286, 287, 284, 283, 0, 283, 288]), (1, [229, 0, 0, 0, 289, 290, 291, 292, 303, 221, 222, 293, 229, 224]), (2, [195, 304, 0, 0, 42, 198, 45, 200, 305, 280, 0, 203, 46, 306]), (5, [0, 307, 307, 307, 43, 0, 0, 44, 308, 307, 309, 307, 310, 311]), (11, [312, 313, 313, 313, 0, 0, 314, 312, 315, 313, 312, 0, 312, 316]), (0, [0, 0, 227, 211, 212, 213, 214, 0, 255, 317, 271, 215, 216, 216]), (4, [318, 319, 320, 319, 0, 0, 0, 321, 322, 319, 323, 324, 325, 326]), (6, [0, 327, 328, 327, 327, 329, 0, 330, 331, 327, 332, 333, 0, 334]), (7, [205, 0, 48, 206, 207, 208, 209, 0, 0, 67, 86, 210, 205, 205]), (9, [186, 0, 0, 187, 188, 189, 190, 191, 192, 0, 49, 193, 50, 194]), (2, [335, 196, 0, 0, 197, 276, 199, 336, 201, 202, 0, 281, 196, 204]), (0, [0, 0, 51, 211, 212, 213, 214, 0, 55, 59, 63, 215, 216, 216]), (1, [52, 0, 0, 0, 217, 53, 218, 219, 220, 221, 222, 54, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 227, 228, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 236, 237, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 246, 247, 242, 248, 0, 249, 250]), (1, [56, 0, 0, 0, 251, 57, 252, 253, 220, 221, 222, 58, 254, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 255, 228, 225, 229, 225, 256, 231]), (11, [257, 233, 234, 233, 0, 0, 258, 259, 237, 233, 238, 0, 260, 240]), (3, [261, 242, 243, 0, 0, 262, 263, 264, 247, 242, 248, 0, 265, 250]), (1, [60, 0, 0, 0, 217, 61, 218, 266, 220, 221, 222, 62, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 267, 228, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 268, 237, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 269, 247, 242, 248, 0, 249, 250]), (5, [0, 270, 270, 270, 64, 0, 0, 271, 272, 270, 66, 270, 230, 273])]
private def br_2 : List (Nat × List Nat) := [(2, [274, 275, 0, 0, 65, 276, 277, 278, 279, 280, 0, 281, 274, 282]), (11, [283, 284, 284, 284, 0, 0, 285, 286, 287, 284, 283, 0, 283, 288]), (1, [229, 0, 0, 0, 289, 290, 291, 292, 220, 221, 222, 293, 229, 224]), (9, [337, 0, 0, 338, 339, 340, 341, 342, 192, 0, 68, 343, 69, 194]), (2, [335, 344, 0, 0, 345, 276, 346, 336, 201, 202, 0, 281, 344, 204]), (0, [0, 0, 70, 211, 212, 213, 214, 0, 74, 78, 82, 215, 216, 216]), (1, [71, 0, 0, 0, 217, 72, 218, 219, 294, 221, 222, 73, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 227, 295, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 236, 296, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 246, 297, 242, 248, 0, 249, 250]), (1, [75, 0, 0, 0, 251, 76, 252, 253, 298, 221, 222, 77, 254, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 255, 299, 225, 229, 225, 256, 231]), (11, [257, 233, 234, 233, 0, 0, 258, 259, 300, 233, 238, 0, 260, 240]), (3, [261, 242, 243, 0, 0, 262, 263, 264, 301, 242, 248, 0, 265, 250]), (1, [79, 0, 0, 0, 217, 80, 218, 266, 302, 221, 222, 81, 223, 224]), (5, [0, 225, 226, 225, 226, 0, 0, 267, 299, 225, 229, 225, 230, 231]), (11, [232, 233, 234, 233, 0, 0, 235, 268, 300, 233, 238, 0, 239, 240]), (3, [241, 242, 243, 0, 0, 244, 245, 269, 301, 242, 248, 0, 249, 250]), (5, [0, 270, 270, 270, 83, 0, 0, 271, 272, 270, 85, 270, 230, 273]), (2, [274, 275, 0, 0, 84, 276, 277, 278, 279, 280, 0, 281, 274, 282]), (11, [283, 284, 284, 284, 0, 0, 285, 286, 287, 284, 283, 0, 283, 288]), (1, [229, 0, 0, 0, 289, 290, 291, 292, 303, 221, 222, 293, 229, 224]), (9, [186, 0, 0, 187, 188, 189, 190, 191, 192, 0, 87, 193, 88, 194]), (2, [195, 304, 0, 0, 345, 198, 346, 200, 305, 280, 0, 203, 344, 306]), (2, [195, 304, 0, 0, 89, 198, 92, 200, 305, 280, 0, 203, 93, 306]), (5, [0, 307, 307, 307, 90, 0, 0, 91, 308, 307, 309, 307, 310, 311]), (11, [312, 313, 313, 313, 0, 0, 314, 312, 315, 313, 312, 0, 312, 316]), (0, [0, 0, 227, 211, 212, 213, 214, 0, 255, 317, 271, 215, 216, 216]), (4, [318, 319, 320, 319, 0, 0, 0, 321, 322, 319, 323, 324, 325, 326]), (6, [0, 327, 328, 327, 327, 329, 0, 330, 331, 327, 332, 333, 0, 334]), (13, [0, 0, 167, 168, 169, 170, 171, 347, 348, 95, 174, 175, 176, 0]), (9, [186, 0, 0, 187, 188, 189, 190, 191, 192, 0, 96, 193, 97, 194])]
private def br_3 : List (Nat × List Nat) := [(2, [195, 349, 0, 0, 197, 198, 199, 200, 201, 280, 0, 203, 196, 350]), (12, [0, 98, 177, 178, 179, 180, 181, 351, 352, 105, 184, 185, 0, 0]), (2, [195, 349, 0, 0, 99, 198, 103, 200, 201, 280, 0, 203, 104, 350]), (4, [353, 354, 354, 100, 0, 0, 0, 355, 356, 354, 357, 101, 102, 358]), (1, [359, 0, 0, 0, 360, 361, 362, 359, 359, 221, 222, 363, 359, 224]), (3, [364, 365, 366, 0, 0, 367, 368, 364, 364, 365, 364, 0, 364, 369]), (6, [0, 370, 370, 370, 371, 370, 0, 372, 373, 370, 374, 370, 0, 375]), (4, [376, 319, 357, 319, 0, 0, 0, 377, 322, 319, 323, 324, 325, 326]), (6, [0, 327, 378, 327, 327, 329, 0, 379, 331, 327, 332, 333, 0, 334]), (2, [195, 349, 0, 0, 106, 198, 110, 200, 201, 280, 0, 203, 111, 350]), (4, [353, 354, 354, 107, 0, 0, 0, 355, 356, 354, 357, 108, 109, 358]), (1, [359, 0, 0, 0, 360, 361, 362, 359, 359, 221, 222, 363, 359, 224]), (3, [364, 365, 366, 0, 0, 367, 368, 364, 364, 365, 364, 0, 364, 369]), (6, [0, 370, 370, 370, 371, 370, 0, 372, 373, 370, 374, 370, 0, 375]), (4, [376, 319, 357, 319, 0, 0, 0, 377, 322, 319, 323, 324, 325, 326]), (6, [0, 327, 378, 327, 327, 329, 0, 379, 331, 327, 332, 333, 0, 334]), (4, [376, 380, 357, 380, 0, 0, 0, 377, 322, 380, 357, 381, 382, 383]), (6, [0, 384, 378, 384, 384, 385, 0, 379, 331, 384, 378, 386, 0, 387]), (12, [0, 388, 177, 389, 390, 391, 392, 182, 183, 115, 184, 393, 0, 0]), (4, [376, 394, 357, 394, 0, 0, 0, 377, 322, 394, 357, 395, 116, 117]), (6, [0, 384, 378, 384, 384, 385, 0, 379, 331, 384, 378, 386, 0, 396]), (6, [0, 384, 378, 384, 384, 385, 0, 379, 331, 384, 378, 386, 0, 118]), (8, [397, 119, 0, 398, 399, 400, 401, 397, 0, 0, 147, 402, 397, 148]), (2, [403, 120, 0, 0, 121, 404, 326, 403, 403, 202, 0, 405, 403, 134]), (13, [0, 0, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 0]), (9, [186, 0, 0, 187, 188, 189, 417, 191, 192, 0, 197, 193, 122, 128]), (5, [0, 418, 123, 418, 418, 0, 0, 126, 127, 418, 309, 419, 310, 231]), (11, [420, 233, 124, 233, 0, 0, 421, 420, 420, 233, 422, 0, 420, 240]), (1, [423, 0, 0, 0, 424, 425, 426, 423, 423, 221, 427, 125, 423, 224]), (3, [428, 242, 428, 0, 0, 429, 430, 428, 428, 242, 431, 0, 428, 250]), (0, [0, 0, 432, 433, 434, 435, 436, 0, 437, 438, 439, 440, 441, 442]), (7, [443, 0, 444, 445, 446, 447, 448, 0, 0, 449, 450, 451, 443, 452])]
private def br_4 : List (Nat × List Nat) := [(5, [0, 418, 129, 418, 418, 0, 0, 132, 133, 418, 309, 419, 310, 231]), (11, [420, 233, 130, 233, 0, 0, 421, 420, 420, 233, 422, 0, 420, 240]), (1, [423, 0, 0, 0, 424, 425, 426, 423, 423, 221, 427, 131, 423, 224]), (3, [428, 242, 428, 0, 0, 429, 430, 428, 428, 242, 431, 0, 428, 250]), (0, [0, 0, 432, 433, 434, 435, 436, 0, 437, 438, 439, 440, 441, 442]), (7, [443, 0, 444, 445, 446, 447, 448, 0, 0, 449, 450, 451, 443, 452]), (9, [186, 0, 0, 187, 188, 189, 417, 191, 192, 0, 196, 193, 135, 141]), (5, [0, 418, 136, 418, 418, 0, 0, 139, 140, 418, 453, 419, 454, 231]), (11, [455, 233, 137, 233, 0, 0, 421, 455, 455, 233, 456, 0, 455, 240]), (1, [423, 0, 0, 0, 424, 425, 426, 423, 423, 221, 427, 138, 423, 224]), (3, [428, 242, 428, 0, 0, 429, 430, 428, 428, 242, 457, 0, 428, 250]), (0, [0, 0, 432, 458, 459, 460, 461, 0, 437, 462, 282, 463, 464, 442]), (7, [465, 0, 444, 466, 467, 468, 469, 0, 0, 470, 306, 471, 465, 452]), (5, [0, 418, 142, 418, 418, 0, 0, 145, 146, 418, 453, 419, 454, 231]), (11, [455, 233, 143, 233, 0, 0, 421, 455, 455, 233, 456, 0, 455, 240]), (1, [423, 0, 0, 0, 424, 425, 426, 423, 423, 221, 427, 144, 423, 224]), (3, [428, 242, 428, 0, 0, 429, 430, 428, 428, 242, 457, 0, 428, 250]), (0, [0, 0, 432, 458, 459, 460, 461, 0, 437, 462, 282, 463, 464, 442]), (7, [465, 0, 444, 466, 467, 468, 469, 0, 0, 470, 306, 471, 465, 452]), (2, [403, 349, 0, 0, 358, 404, 472, 403, 403, 280, 0, 405, 403, 350]), (2, [403, 473, 0, 0, 149, 404, 326, 403, 403, 202, 0, 405, 403, 152]), (5, [0, 474, 474, 474, 474, 0, 0, 150, 151, 474, 475, 476, 310, 231]), (0, [0, 0, 432, 433, 434, 435, 436, 0, 477, 438, 439, 440, 441, 442]), (7, [443, 0, 444, 445, 446, 447, 448, 0, 0, 449, 450, 451, 443, 452]), (5, [0, 474, 474, 474, 474, 0, 0, 153, 154, 474, 475, 476, 454, 231]), (0, [0, 0, 432, 458, 459, 460, 461, 0, 477, 462, 282, 463, 464, 442]), (7, [465, 0, 444, 466, 467, 468, 469, 0, 0, 470, 306, 471, 465, 452])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(1925, 14458), (1540, 14587), (1957, 14426), (1924, 14459), (1796, 14587), (4005, 12378), (1542, 12673), (1542, 14841), (1542, 12785), (1542, 12769), (1542, 12737), (1542, 14833), (2603, 13396), (1542, 14456), (1542, 12400), (1542, 12384), (1542, 12352), (2603, 13780), (2603, 13652), (2607, 13392), (1542, 14448), (1542, 12288), (2603, 5204), (1542, 6264), (1542, 4208), (1542, 4192), (1542, 4160), (2603, 5588), (2603, 5460), (2607, 5200), (1542, 6256), (897, 15486)]
private def lf_1 : List (Nat × Nat) := [(953, 13318), (945, 13318), (929, 15454), (961, 13318), (896, 15487), (768, 15615), (2993, 13318), (8704, 7679), (901, 14458), (1977, 12294), (4009, 12374), (933, 14426), (1977, 12358), (900, 14459), (772, 14587), (516, 14843), (2981, 12378), (8708, 6651), (1542, 12417), (1542, 14585), (1542, 12529), (1542, 12513), (1542, 12481), (1542, 14577), (1542, 14457), (1542, 12401), (1542, 12385), (1542, 12353), (1542, 14449), (1542, 12289), (2605, 12370), (573, 12354)]
private def lf_2 : List (Nat × Nat) := [(642, 15485), (770, 15613), (514, 15869), (1538, 14845), (573, 12290), (8706, 7677), (2602, 13781), (572, 12675), (2730, 13397), (2858, 13525), (1596, 12675), (1621, 14378), (10794, 5589), (2573, 12386), (2570, 13813), (2572, 12771), (1589, 14410), (2698, 13429), (2826, 13557), (3596, 12771), (1589, 14346), (10762, 5621), (525, 14450), (522, 13813), (524, 14835), (557, 14418), (1589, 12362), (650, 13429), (778, 13557), (1548, 14835), (1589, 12298), (8714, 5621)]
private def lf_3 : List (Nat × Nat) := [(2733, 12370), (701, 12354), (642, 15741), (701, 12290), (2730, 13653), (1749, 14378), (2701, 12386), (1717, 14410), (2698, 13685), (1717, 14346), (653, 14450), (685, 14418), (1717, 12362), (650, 13685), (1717, 12298), (573, 12674), (700, 12291), (2700, 12387), (652, 14451), (2606, 13393), (2734, 13393), (2862, 13393), (10798, 5201), (570, 12677), (518, 15481), (677, 14426), (570, 12741), (646, 15481), (774, 15481), (516, 15867), (2725, 12378), (8710, 7289)]
private def lf_4 : List (Nat × Nat) := [(566, 15369), (2574, 13425), (566, 15433), (2702, 13425), (2830, 13425), (10766, 5233), (3628, 12755), (1570, 14813), (1596, 12739), (642, 15481), (3618, 12765), (770, 15485), (2858, 13397), (2826, 13429), (778, 13429), (701, 12546), (828, 12419), (2828, 12515), (780, 14579), (573, 12546), (770, 15481), (518, 15609), (774, 15609), (8710, 7417), (2606, 13521), (2862, 13521), (3626, 12757), (981, 14378), (10798, 5329), (566, 15497), (2574, 13553), (566, 15561)]
private def lf_5 : List (Nat × Nat) := [(2830, 13553), (10766, 5361), (597, 15786), (1685, 14442), (538, 12741), (1556, 14827), (1684, 14443), (1812, 14571), (1562, 12741), (2586, 12741), (965, 14362), (8730, 4549), (602, 12677), (1620, 14763), (634, 12677), (1748, 14379), (1876, 14507), (1658, 12677), (2682, 12677), (8826, 4485), (645, 14458), (644, 14459), (641, 15486), (697, 13318), (689, 13318), (673, 15454), (705, 13318), (640, 15487), (2737, 13318), (1721, 12294), (3753, 12374), (1721, 12358)]
private def lf_6 : List (Nat × Nat) := [(2607, 13776), (2607, 13648), (518, 15865), (8710, 7673), (2607, 5584), (2607, 5456), (917, 14442), (534, 15849), (916, 14443), (788, 14571), (1556, 14571), (8726, 7657), (540, 13699), (2989, 12370), (540, 13795), (540, 13763), (540, 15843), (2582, 13705), (522, 15861), (526, 15857), (2582, 13801), (2582, 13769), (8718, 7665), (2670, 13713), (598, 15785), (980, 14379), (852, 14507), (3690, 12693), (10862, 5521), (1941, 14442), (1940, 14443), (1620, 14507)]
private def lf_7 : List (Nat × Nat) := [(2004, 14379), (538, 13765), (2586, 13765), (1989, 14362), (8730, 5573), (602, 13701), (634, 13701), (2682, 13701), (8826, 5509), (10117, 6266), (9734, 6264), (2607, 4176), (9734, 4192), (575, 4160), (9734, 6256), (538, 13701), (2586, 13701), (10858, 5525), (8734, 4481), (9734, 6649), (9734, 4593), (8734, 4577), (8734, 4545), (8734, 6625), (8730, 4485), (8730, 4581), (8730, 6629), (571, 13316), (518, 14456), (518, 12400), (518, 12384), (518, 12352)]
private def lf_8 : List (Nat × Nat) := [(571, 13700), (571, 13572), (9732, 6651), (518, 15480), (518, 14448), (518, 12288), (961, 15390), (570, 13701), (2618, 13701), (564, 14731), (10826, 5557), (3594, 12789), (2572, 12675), (8722, 7661), (8802, 7565), (8770, 7613), (9730, 6653), (10770, 5517), (10770, 5613), (8778, 5557), (1546, 12789), (698, 13317), (8726, 6249), (2734, 12369), (8734, 4193), (8734, 4161), (698, 13573), (597, 14762), (702, 13313), (8734, 6241), (8734, 4097), (702, 12289)]
private def lf_9 : List (Nat × Nat) := [(8734, 4225), (826, 13445), (8726, 6377), (2862, 12497), (8734, 4321), (8734, 4289), (725, 14634), (830, 13441), (8734, 6369), (830, 12417), (1594, 12677), (2005, 14378), (1588, 14731), (3594, 12677), (1546, 12677), (8710, 6265), (8710, 4209), (8710, 4193), (8710, 4161), (1621, 14762), (8710, 6257), (8710, 4097), (8710, 4225), (8710, 6393), (8710, 4337), (8710, 4321), (8710, 4289), (1749, 14634), (8710, 6385), (8774, 7609), (518, 12673), (574, 12673)]
private def lf_10 : List (Nat × Nat) := [(1598, 12673), (2622, 12673), (702, 12545)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 155 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 155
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

private def g_s1 : Graph := extend g_0 10 1

private def g_s2 : Graph := extend g_s1 8 1

private def g_s3 : Graph := extend g_s2 13 9

private def g_s4 : Graph := extend g_s3 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 5 (extend g_s4 9 10) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 7 (extend g_s5 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 24 (extend g_s5 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 41 (extend g_s5 7 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1542) (b := 12417) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 7 _ sub' cert_1
  · exact good_sound (a := 1542) (b := 14585) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12529) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12513) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12481) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 24 _ sub' cert_2
  · exact sound deg 4 41 _ sub' cert_3
  · exact good_sound (a := 1542) (b := 14577) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12417) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12417) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 953) (b := 13318) sub' (by decide)
  · exact good_sound (a := 945) (b := 13318) sub' (by decide)
  · exact good_sound (a := 929) (b := 15454) sub' (by decide)
  · exact good_sound (a := 961) (b := 13318) sub' (by decide)
  · exact good_sound (a := 896) (b := 15487) sub' (by decide)
  · exact good_sound (a := 768) (b := 15615) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 5 _ sub' cert_0
  · exact good_sound (a := 2993) (b := 13318) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 8704) (b := 7679) sub' (by decide)

private def g_s6 : Graph := extend g_s3 12 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 48 (extend g_s6 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 67 (extend g_s6 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 86 (extend g_s6 7 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1542) (b := 12417) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 48 _ sub' cert_4
  · exact good_sound (a := 1542) (b := 14585) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12529) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12513) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12481) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 67 _ sub' cert_5
  · exact sound deg 5 86 _ sub' cert_6
  · exact good_sound (a := 1542) (b := 14577) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12417) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12417) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 2603) (b := 5204) sub' (by decide)
  · exact good_sound (a := 1542) (b := 6264) sub' (by decide)
  · exact good_sound (a := 1542) (b := 4208) sub' (by decide)
  · exact good_sound (a := 1542) (b := 4192) sub' (by decide)
  · exact good_sound (a := 1542) (b := 4160) sub' (by decide)
  · exact good_sound (a := 2603) (b := 5588) sub' (by decide)
  · exact good_sound (a := 2603) (b := 5460) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2607) (b := 5200) sub' (by decide)
  · exact good_sound (a := 1542) (b := 6256) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2603) (b := 13396) sub' (by decide)
  · exact good_sound (a := 1542) (b := 14456) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12400) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12384) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12352) sub' (by decide)
  · exact good_sound (a := 2603) (b := 13780) sub' (by decide)
  · exact good_sound (a := 2603) (b := 13652) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2607) (b := 13392) sub' (by decide)
  · exact good_sound (a := 1542) (b := 14448) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12288) sub' (by decide)
  · exact absurd rfl hne

private def g_s7 : Graph := extend g_s1 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 95 (extend g_s7 13 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2603) (b := 13396) sub' (by decide)
  · exact good_sound (a := 1542) (b := 14456) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12400) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12384) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12352) sub' (by decide)
  · exact good_sound (a := 2607) (b := 13776) sub' (by decide)
  · exact good_sound (a := 2607) (b := 13648) sub' (by decide)
  · exact sound deg 6 95 _ sub' cert_7
  · exact good_sound (a := 2607) (b := 13392) sub' (by decide)
  · exact good_sound (a := 1542) (b := 14448) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12288) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1542) (b := 12673) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1542) (b := 14841) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12785) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12769) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12737) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12673) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 1542) (b := 14833) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12673) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12673) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 112 (extend g_0 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 113 (extend g_0 10 12) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 10 13

private def g_s9 : Graph := extend g_s8 12 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 116 (extend g_s9 4 12) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 4 13

private def g_s11 : Graph := extend g_s10 6 13

private def g_s12 : Graph := extend g_s11 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 120 (extend g_s12 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 121 (extend g_s12 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 134 (extend g_s12 2 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8730) (b := 4485) sub' (by decide)
  · exact sound deg 2 120 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 121 _ sub' cert_12
  · exact good_sound (a := 8730) (b := 4581) sub' (by decide)
  · exact good_sound (a := 8730) (b := 4549) sub' (by decide)
  · exact good_sound (a := 8730) (b := 4485) sub' (by decide)
  · exact good_sound (a := 8730) (b := 4485) sub' (by decide)
  · exact good_sound (a := 516) (b := 14843) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8730) (b := 6629) sub' (by decide)
  · exact good_sound (a := 8730) (b := 4485) sub' (by decide)
  · exact sound deg 6 134 _ sub' cert_13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 147 (extend g_s11 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 148 (extend g_s11 8 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8734) (b := 4481) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 9734) (b := 6649) sub' (by decide)
  · exact good_sound (a := 9734) (b := 4593) sub' (by decide)
  · exact good_sound (a := 8734) (b := 4577) sub' (by decide)
  · exact good_sound (a := 8734) (b := 4545) sub' (by decide)
  · exact good_sound (a := 8734) (b := 4481) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 147 _ sub' cert_14
  · exact good_sound (a := 8734) (b := 6625) sub' (by decide)
  · exact good_sound (a := 8734) (b := 4481) sub' (by decide)
  · exact sound deg 4 148 _ sub' cert_15

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 602) (b := 13701) sub' (by decide)
  · exact good_sound (a := 1620) (b := 14507) sub' (by decide)
  · exact good_sound (a := 602) (b := 13701) sub' (by decide)
  · exact good_sound (a := 602) (b := 13701) sub' (by decide)
  · exact good_sound (a := 634) (b := 13701) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2004) (b := 14379) sub' (by decide)
  · exact good_sound (a := 1876) (b := 14507) sub' (by decide)
  · exact good_sound (a := 602) (b := 13701) sub' (by decide)
  · exact good_sound (a := 1620) (b := 14507) sub' (by decide)
  · exact good_sound (a := 2682) (b := 13701) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1941) (b := 14442) sub' (by decide)
  · exact good_sound (a := 538) (b := 13701) sub' (by decide)
  · exact good_sound (a := 1556) (b := 14571) sub' (by decide)
  · exact good_sound (a := 538) (b := 13701) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1940) (b := 14443) sub' (by decide)
  · exact good_sound (a := 1812) (b := 14571) sub' (by decide)
  · exact good_sound (a := 538) (b := 13701) sub' (by decide)
  · exact good_sound (a := 1556) (b := 14571) sub' (by decide)
  · exact good_sound (a := 2586) (b := 13701) sub' (by decide)
  · exact sound deg 2 116 _ sub' cert_10
  · exact node_10 deg sub'

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 10117) (b := 6266) sub' (by decide)
  · exact good_sound (a := 2603) (b := 5204) sub' (by decide)
  · exact good_sound (a := 9734) (b := 6264) sub' (by decide)
  · exact good_sound (a := 2607) (b := 4176) sub' (by decide)
  · exact good_sound (a := 9734) (b := 4192) sub' (by decide)
  · exact good_sound (a := 575) (b := 4160) sub' (by decide)
  · exact good_sound (a := 2603) (b := 5588) sub' (by decide)
  · exact good_sound (a := 2603) (b := 5460) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2607) (b := 5200) sub' (by decide)
  · exact good_sound (a := 9734) (b := 6256) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1925) (b := 14458) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1540) (b := 14587) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1957) (b := 14426) sub' (by decide)
  · exact sound deg 2 112 _ sub' cert_8
  · exact good_sound (a := 1924) (b := 14459) sub' (by decide)
  · exact good_sound (a := 1796) (b := 14587) sub' (by decide)
  · exact good_sound (a := 1540) (b := 14587) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4005) (b := 12378) sub' (by decide)
  · exact sound deg 2 113 _ sub' cert_9
  · exact node_8 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30122

theorem PEqualNP.Outside.L_lib_30122 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [0, 13], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30122.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
