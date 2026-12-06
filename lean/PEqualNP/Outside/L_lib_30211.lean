import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30211

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]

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

private def br_0 : List (Nat × List Nat) := [(10, [170, 1, 170, 0, 0, 170, 68, 170, 170, 118, 0, 170, 170, 156]), (2, [171, 2, 0, 0, 13, 171, 24, 171, 171, 31, 0, 171, 171, 57]), (3, [3, 172, 4, 0, 0, 5, 173, 174, 175, 176, 177, 0, 8, 178]), (13, [0, 0, 179, 180, 181, 181, 181, 182, 183, 184, 185, 181, 181, 0]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 6, 189, 190, 0, 0, 0, 191, 192, 193, 194, 195, 196, 7]), (13, [0, 0, 197, 180, 180, 198, 198, 199, 200, 184, 201, 198, 198, 0]), (6, [0, 202, 203, 204, 204, 205, 0, 206, 207, 208, 209, 205, 205, 0]), (13, [0, 0, 210, 180, 180, 211, 180, 212, 213, 184, 201, 211, 9, 0]), (4, [214, 198, 215, 190, 0, 0, 0, 216, 217, 193, 194, 218, 10, 12]), (12, [0, 219, 11, 220, 221, 222, 0, 223, 224, 225, 226, 222, 0, 227]), (8, [228, 0, 0, 228, 228, 229, 228, 230, 0, 231, 232, 229, 229, 233]), (6, [0, 234, 235, 204, 204, 205, 0, 236, 237, 208, 209, 205, 205, 0]), (3, [14, 172, 15, 0, 0, 16, 173, 174, 175, 176, 177, 0, 19, 178]), (13, [0, 0, 179, 180, 181, 181, 181, 182, 183, 184, 185, 181, 181, 0]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 17, 189, 190, 0, 0, 0, 191, 192, 193, 238, 195, 196, 18]), (13, [0, 0, 197, 180, 180, 198, 198, 199, 200, 184, 239, 198, 198, 0]), (6, [0, 202, 203, 204, 204, 205, 0, 206, 207, 208, 240, 205, 205, 0]), (13, [0, 0, 210, 180, 180, 211, 180, 212, 213, 184, 241, 211, 20, 0]), (4, [214, 198, 215, 190, 0, 0, 0, 216, 217, 193, 242, 218, 21, 23]), (12, [0, 219, 22, 220, 221, 222, 0, 223, 224, 225, 243, 222, 0, 227]), (8, [228, 0, 0, 228, 228, 229, 228, 230, 0, 231, 244, 229, 229, 233]), (6, [0, 234, 235, 204, 204, 205, 0, 236, 237, 208, 245, 205, 205, 0]), (3, [25, 172, 26, 0, 0, 27, 173, 174, 175, 176, 177, 0, 28, 178]), (13, [0, 0, 179, 180, 181, 181, 181, 182, 183, 184, 185, 181, 181, 0]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 246, 189, 190, 0, 0, 0, 247, 248, 193, 194, 195, 196, 249]), (4, [250, 246, 251, 190, 0, 0, 0, 247, 248, 193, 194, 218, 29, 249]), (12, [0, 252, 30, 220, 221, 222, 0, 253, 254, 225, 226, 222, 0, 255]), (8, [228, 0, 0, 228, 228, 229, 228, 230, 0, 231, 256, 229, 229, 233]), (1, [32, 0, 0, 257, 257, 41, 257, 258, 259, 0, 260, 45, 46, 257])]
private def br_1 : List (Nat × List Nat) := [(3, [33, 172, 261, 0, 0, 34, 173, 262, 263, 176, 177, 0, 38, 178]), (13, [0, 0, 264, 180, 265, 265, 265, 266, 267, 264, 268, 265, 265, 0]), (12, [0, 269, 270, 271, 35, 272, 0, 273, 274, 270, 275, 272, 0, 276]), (4, [188, 36, 277, 190, 0, 0, 0, 278, 279, 193, 194, 280, 221, 37]), (13, [0, 0, 281, 180, 180, 198, 198, 282, 283, 281, 201, 198, 198, 0]), (6, [0, 202, 284, 204, 204, 285, 0, 286, 287, 208, 209, 285, 285, 0]), (12, [0, 219, 270, 220, 39, 272, 0, 273, 274, 270, 243, 272, 0, 288]), (13, [0, 0, 289, 180, 180, 290, 180, 291, 292, 184, 201, 290, 40, 0]), (4, [293, 198, 277, 190, 0, 0, 0, 278, 279, 193, 194, 294, 221, 295]), (3, [296, 172, 261, 0, 0, 42, 173, 262, 263, 176, 177, 0, 297, 178]), (4, [298, 43, 277, 190, 0, 0, 0, 278, 279, 193, 194, 280, 299, 44]), (13, [0, 0, 289, 180, 180, 198, 198, 291, 292, 184, 201, 198, 198, 0]), (6, [0, 300, 284, 204, 204, 205, 0, 286, 287, 208, 209, 205, 205, 0]), (3, [296, 172, 261, 0, 0, 301, 173, 262, 263, 176, 177, 0, 297, 178]), (3, [296, 172, 261, 0, 0, 47, 173, 262, 263, 176, 177, 0, 52, 178]), (5, [302, 303, 304, 305, 48, 0, 0, 306, 307, 304, 308, 309, 0, 310]), (11, [311, 311, 311, 49, 0, 0, 311, 311, 311, 311, 311, 0, 311, 311]), (4, [298, 50, 277, 190, 0, 0, 0, 278, 279, 193, 194, 195, 196, 51]), (13, [0, 0, 312, 180, 180, 198, 198, 313, 314, 312, 201, 198, 198, 0]), (6, [0, 300, 284, 204, 204, 205, 0, 286, 287, 208, 209, 205, 205, 0]), (13, [0, 0, 289, 180, 180, 290, 180, 291, 292, 184, 201, 290, 53, 0]), (4, [298, 198, 277, 190, 0, 0, 0, 278, 279, 193, 194, 294, 54, 56]), (12, [0, 315, 55, 220, 221, 222, 0, 316, 317, 225, 318, 222, 0, 319]), (8, [228, 0, 0, 228, 228, 229, 228, 230, 0, 231, 320, 229, 229, 233]), (6, [0, 300, 284, 204, 204, 205, 0, 286, 287, 208, 209, 205, 205, 0]), (3, [58, 172, 59, 0, 0, 60, 173, 174, 175, 176, 177, 0, 62, 178]), (6, [0, 321, 322, 323, 324, 324, 0, 325, 326, 327, 328, 324, 324, 0]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 246, 189, 190, 0, 0, 0, 247, 248, 193, 194, 195, 196, 61]), (6, [0, 321, 203, 323, 323, 205, 0, 329, 330, 327, 331, 205, 205, 0]), (6, [0, 321, 235, 323, 323, 332, 0, 329, 330, 327, 331, 332, 63, 0]), (4, [333, 334, 335, 190, 0, 0, 0, 336, 337, 193, 194, 338, 64, 205])]
private def br_2 : List (Nat × List Nat) := [(5, [339, 339, 339, 65, 340, 0, 0, 339, 339, 339, 339, 341, 0, 339]), (11, [342, 342, 342, 66, 0, 0, 311, 342, 342, 342, 342, 0, 311, 342]), (12, [0, 252, 67, 220, 221, 222, 0, 253, 254, 225, 226, 222, 0, 288]), (8, [343, 0, 0, 343, 343, 229, 343, 344, 0, 345, 346, 229, 229, 233]), (2, [171, 69, 0, 0, 76, 171, 85, 171, 171, 94, 0, 171, 171, 108]), (3, [70, 172, 71, 0, 0, 72, 173, 174, 175, 176, 177, 0, 73, 178]), (13, [0, 0, 179, 347, 181, 181, 181, 182, 183, 348, 185, 181, 181, 0]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 349, 189, 190, 0, 0, 0, 350, 351, 193, 194, 195, 196, 352]), (4, [250, 349, 251, 190, 0, 0, 0, 350, 351, 193, 194, 218, 74, 352]), (12, [0, 353, 75, 220, 221, 222, 0, 354, 355, 225, 226, 222, 0, 356]), (8, [357, 0, 0, 357, 357, 229, 357, 358, 0, 359, 232, 229, 229, 360]), (3, [77, 172, 80, 0, 0, 81, 173, 174, 175, 176, 177, 0, 82, 178]), (9, [78, 361, 0, 0, 361, 361, 361, 362, 363, 0, 364, 361, 361, 361]), (13, [0, 0, 179, 365, 181, 181, 181, 182, 183, 79, 185, 181, 181, 0]), (1, [264, 0, 0, 264, 296, 296, 296, 264, 366, 0, 367, 296, 296, 296]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 349, 189, 190, 0, 0, 0, 350, 351, 193, 238, 195, 196, 352]), (4, [250, 349, 251, 190, 0, 0, 0, 350, 351, 193, 368, 218, 83, 352]), (12, [0, 353, 84, 220, 221, 222, 0, 354, 355, 225, 243, 222, 0, 356]), (8, [229, 0, 0, 369, 369, 229, 370, 229, 0, 371, 372, 229, 229, 370]), (3, [86, 172, 89, 0, 0, 90, 173, 174, 175, 176, 177, 0, 91, 178]), (9, [87, 361, 0, 0, 361, 361, 361, 362, 363, 0, 364, 361, 361, 361]), (13, [0, 0, 179, 365, 181, 181, 181, 182, 183, 88, 185, 181, 181, 0]), (1, [264, 0, 0, 264, 296, 296, 296, 264, 366, 0, 367, 296, 296, 296]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 349, 189, 190, 0, 0, 0, 350, 351, 193, 194, 195, 196, 352]), (4, [250, 349, 251, 190, 0, 0, 0, 350, 351, 193, 194, 218, 92, 352]), (12, [0, 353, 93, 220, 221, 222, 0, 354, 355, 225, 226, 222, 0, 356]), (8, [229, 0, 0, 369, 369, 229, 370, 229, 0, 371, 372, 229, 229, 370]), (1, [95, 0, 0, 257, 257, 100, 257, 258, 259, 0, 260, 102, 103, 257]), (3, [96, 172, 261, 0, 0, 97, 173, 262, 263, 176, 177, 0, 98, 178])]
private def br_3 : List (Nat × List Nat) := [(13, [0, 0, 264, 347, 265, 265, 265, 266, 267, 264, 268, 265, 265, 0]), (4, [188, 349, 277, 190, 0, 0, 0, 278, 279, 193, 194, 280, 196, 352]), (4, [250, 349, 277, 190, 0, 0, 0, 278, 279, 193, 194, 294, 99, 352]), (12, [0, 353, 270, 220, 221, 272, 0, 273, 274, 270, 226, 272, 0, 356]), (3, [296, 172, 261, 0, 0, 101, 173, 262, 263, 176, 177, 0, 297, 178]), (4, [298, 349, 277, 190, 0, 0, 0, 278, 279, 193, 194, 280, 299, 352]), (3, [296, 172, 261, 0, 0, 301, 173, 262, 263, 176, 177, 0, 297, 178]), (3, [296, 172, 261, 0, 0, 104, 173, 262, 263, 176, 177, 0, 105, 178]), (4, [298, 349, 277, 190, 0, 0, 0, 278, 279, 193, 194, 195, 196, 352]), (4, [298, 349, 277, 190, 0, 0, 0, 278, 279, 193, 194, 294, 106, 352]), (12, [0, 315, 107, 220, 221, 222, 0, 316, 317, 225, 226, 222, 0, 319]), (8, [373, 0, 0, 373, 373, 229, 373, 374, 0, 371, 320, 229, 229, 375]), (3, [109, 172, 110, 0, 0, 111, 173, 174, 175, 176, 177, 0, 112, 178]), (6, [0, 321, 322, 376, 324, 324, 0, 325, 326, 377, 328, 324, 324, 0]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 349, 189, 190, 0, 0, 0, 350, 351, 193, 194, 195, 196, 352]), (4, [250, 349, 251, 190, 0, 0, 0, 350, 351, 193, 194, 218, 113, 352]), (6, [0, 321, 378, 376, 376, 379, 0, 329, 330, 377, 331, 379, 114, 0]), (5, [380, 380, 380, 115, 340, 0, 0, 380, 380, 380, 381, 341, 0, 380]), (11, [311, 311, 311, 116, 0, 0, 311, 311, 311, 311, 311, 0, 311, 311]), (12, [0, 353, 117, 220, 221, 222, 0, 354, 355, 225, 226, 222, 0, 356]), (8, [382, 0, 0, 382, 382, 229, 382, 383, 0, 384, 346, 229, 229, 370]), (1, [119, 0, 0, 385, 385, 128, 385, 386, 387, 0, 132, 134, 135, 385]), (3, [120, 172, 261, 0, 0, 121, 173, 262, 263, 176, 388, 0, 125, 178]), (13, [0, 0, 264, 180, 265, 265, 265, 266, 267, 264, 264, 265, 265, 0]), (12, [0, 269, 389, 271, 122, 272, 0, 390, 391, 389, 389, 272, 0, 276]), (4, [188, 123, 277, 190, 0, 0, 0, 278, 279, 392, 393, 280, 221, 124]), (13, [0, 0, 394, 180, 180, 198, 198, 395, 396, 394, 394, 198, 198, 0]), (6, [0, 202, 284, 204, 204, 285, 0, 286, 287, 397, 398, 285, 285, 0]), (12, [0, 219, 389, 220, 126, 272, 0, 390, 391, 389, 389, 272, 0, 288]), (13, [0, 0, 289, 180, 180, 290, 180, 291, 292, 399, 400, 290, 127, 0]), (4, [293, 198, 277, 190, 0, 0, 0, 278, 279, 392, 393, 294, 221, 295])]
private def br_4 : List (Nat × List Nat) := [(3, [296, 172, 261, 0, 0, 129, 173, 262, 263, 176, 388, 0, 297, 178]), (4, [298, 130, 277, 190, 0, 0, 0, 278, 279, 392, 393, 280, 299, 131]), (13, [0, 0, 289, 180, 180, 198, 198, 291, 292, 399, 400, 198, 198, 0]), (6, [0, 300, 284, 204, 204, 205, 0, 286, 287, 397, 398, 205, 205, 0]), (3, [367, 172, 401, 0, 0, 402, 173, 403, 404, 176, 133, 0, 405, 178]), (2, [177, 177, 0, 0, 177, 177, 177, 177, 177, 177, 0, 177, 177, 177]), (3, [296, 172, 261, 0, 0, 301, 173, 262, 263, 176, 388, 0, 297, 178]), (13, [0, 0, 289, 180, 180, 136, 180, 291, 292, 399, 400, 139, 140, 0]), (3, [296, 406, 261, 0, 0, 137, 173, 262, 263, 176, 388, 0, 290, 178]), (4, [298, 198, 277, 190, 0, 0, 0, 278, 279, 392, 393, 407, 408, 138]), (6, [0, 300, 284, 204, 204, 205, 0, 286, 287, 397, 398, 205, 205, 0]), (3, [296, 406, 261, 0, 0, 409, 173, 262, 263, 176, 388, 0, 290, 178]), (3, [296, 406, 261, 0, 0, 141, 173, 262, 263, 176, 388, 0, 143, 178]), (4, [298, 198, 277, 190, 0, 0, 0, 278, 279, 392, 393, 195, 196, 142]), (6, [0, 300, 284, 204, 204, 205, 0, 286, 287, 397, 398, 205, 205, 0]), (4, [298, 198, 277, 190, 0, 0, 0, 278, 279, 392, 393, 294, 144, 155]), (5, [410, 411, 412, 145, 413, 0, 0, 414, 415, 412, 412, 309, 0, 154]), (11, [311, 311, 416, 146, 0, 0, 311, 311, 311, 416, 416, 0, 311, 311]), (6, [0, 147, 284, 204, 204, 417, 0, 286, 287, 397, 398, 417, 150, 0]), (8, [418, 0, 0, 369, 369, 418, 148, 418, 0, 419, 149, 418, 418, 420]), (12, [0, 228, 421, 220, 221, 422, 0, 423, 317, 421, 421, 422, 0, 343]), (2, [424, 256, 0, 0, 425, 424, 256, 424, 424, 256, 0, 424, 424, 321]), (9, [151, 426, 0, 0, 427, 426, 426, 428, 429, 0, 430, 426, 152, 426]), (12, [0, 315, 431, 220, 221, 222, 0, 316, 317, 432, 433, 222, 0, 319]), (12, [0, 434, 153, 220, 221, 222, 0, 435, 436, 437, 438, 222, 0, 439]), (8, [421, 0, 0, 421, 421, 229, 421, 440, 0, 441, 442, 229, 229, 443]), (6, [0, 444, 445, 323, 323, 417, 0, 446, 447, 448, 449, 417, 339, 0]), (6, [0, 300, 284, 204, 204, 205, 0, 286, 287, 397, 398, 205, 205, 0]), (3, [157, 172, 158, 0, 0, 159, 173, 174, 175, 176, 161, 0, 162, 178]), (6, [0, 450, 322, 323, 324, 324, 0, 325, 326, 327, 328, 324, 324, 0]), (9, [186, 186, 0, 0, 186, 186, 186, 186, 186, 0, 187, 186, 186, 186]), (4, [188, 349, 189, 190, 0, 0, 0, 350, 351, 193, 238, 195, 196, 160])]
private def br_5 : List (Nat × List Nat) := [(6, [0, 450, 203, 323, 323, 205, 0, 451, 452, 327, 453, 205, 205, 0]), (2, [177, 177, 0, 0, 177, 177, 177, 177, 177, 177, 0, 177, 177, 177]), (6, [0, 450, 235, 323, 323, 332, 0, 451, 452, 327, 245, 332, 163, 0]), (4, [333, 334, 335, 190, 0, 0, 0, 336, 337, 193, 454, 338, 164, 205]), (5, [339, 339, 339, 165, 340, 0, 0, 339, 339, 339, 339, 341, 0, 339]), (11, [342, 342, 342, 166, 0, 0, 311, 342, 342, 342, 342, 0, 311, 342]), (9, [167, 426, 0, 0, 427, 426, 426, 428, 429, 0, 430, 426, 168, 426]), (12, [0, 353, 431, 220, 221, 222, 0, 455, 456, 225, 433, 222, 0, 288]), (12, [0, 434, 169, 220, 221, 222, 0, 435, 436, 437, 457, 222, 0, 439]), (8, [343, 0, 0, 343, 343, 229, 343, 344, 0, 345, 372, 229, 229, 370])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(8794, 7589), (8794, 6565), (522, 15861), (8778, 7605), (650, 15733), (778, 15605), (520, 15863), (1032, 15351), (8714, 7669), (651, 15476), (8280, 8103), (141, 14448), (779, 15604), (651, 15732), (8792, 7591), (141, 15472), (12, 15347), (12, 16371), (8810, 3477), (747, 3092), (24, 16359), (875, 3220), (747, 3348), (536, 15847), (1048, 15335), (237, 2064), (8810, 7573), (4779, 11348), (30, 14432), (4907, 11476), (4779, 11604), (9304, 7079)]
private def lf_1 : List (Nat × Nat) := [(618, 11669), (4779, 3156), (88, 8103), (8349, 6240), (746, 11541), (874, 11413), (600, 7591), (1112, 7079), (4747, 11380), (4237, 10352), (4875, 11508), (4747, 11636), (157, 14432), (28, 14432), (156, 14432), (284, 14432), (4237, 2064), (4618, 11765), (4104, 12279), (4120, 12263), (221, 6176), (4746, 11637), (4874, 11509), (4632, 11751), (5144, 11239), (221, 14368), (345, 7718), (8286, 6561), (473, 7718), (985, 7206), (1497, 6694), (8665, 7718)]
private def lf_2 : List (Nat × Nat) := [(4682, 11669), (4747, 3188), (4875, 3316), (4747, 3444), (237, 3088), (9320, 2582), (1128, 11159), (4237, 11376), (1048, 14432), (5128, 11255), (4108, 11761), (4237, 3184), (538, 14821), (666, 14693), (794, 14565), (8730, 6629), (12874, 3477), (4747, 3092), (4634, 10725), (4762, 10597), (4890, 10469), (12826, 2533), (5529, 10854), (8282, 7077), (8410, 6949), (8538, 6821), (9306, 7077), (12, 14835), (140, 14707), (268, 14579), (139, 15988), (139, 14448)]
private def lf_3 : List (Nat × Nat) := [(267, 16116), (139, 16244), (139, 15472), (4650, 11733), (219, 6692), (4136, 12247), (219, 6176), (347, 6820), (219, 6948), (5160, 11223), (12842, 3541), (28, 14819), (156, 14691), (284, 14563), (235, 2064), (155, 14948), (283, 15076), (155, 15204), (92, 6563), (8347, 6240), (220, 6435), (348, 6307), (12810, 3573), (8284, 6563), (4235, 10352), (8412, 6435), (8540, 6307), (155, 14432), (4235, 2064), (12312, 4071), (141, 14450), (4237, 10354)]
private def lf_4 : List (Nat × Nat) := [(157, 14434), (4253, 10338), (8349, 6242), (4269, 10322), (12378, 2981), (554, 11733), (4315, 2596), (40, 16343), (4443, 2724), (4315, 2852), (1064, 15319), (221, 2080), (8746, 3541), (56, 16327), (4251, 10852), (4379, 10980), (4251, 11108), (221, 6178), (349, 6306), (221, 6434), (221, 7202), (221, 14370), (1497, 6692), (602, 14757), (651, 7284), (88, 16295), (141, 6256), (779, 7412), (651, 7540), (600, 15783), (141, 7280), (730, 14629)]
private def lf_5 : List (Nat × Nat) := [(858, 14501), (1112, 15271), (4237, 2160), (157, 6240), (30, 6240), (28, 6240), (156, 6240), (284, 6240), (4168, 2064), (4184, 12199), (4168, 2096), (4184, 2080), (56, 12167), (345, 15910), (473, 15910), (985, 15398), (1497, 14886), (8280, 7079), (8792, 6567), (538, 15845), (666, 15717), (794, 15589), (8730, 7653), (4634, 11749), (4762, 11621), (4890, 11493), (12826, 3557), (345, 6694), (473, 6694), (985, 6182), (8665, 6694), (141, 14962)]
private def lf_6 : List (Nat × Nat) := [(269, 15090), (141, 15218), (141, 15986), (8280, 7075), (141, 14706), (141, 15474), (4237, 3088), (4377, 11878), (4124, 10721), (5017, 11366), (4124, 11745), (345, 6692), (473, 6692), (8665, 6692), (88, 15271), (600, 14759), (4763, 3172), (4253, 2144), (4184, 11175), (4168, 3120), (345, 14886), (473, 14886), (985, 14374), (8282, 8101), (8410, 7973), (8538, 7845), (1032, 14835), (219, 7716), (347, 7844), (219, 7972), (536, 14819), (1048, 14819)]
private def lf_7 : List (Nat × Nat) := [(155, 15972), (283, 16100), (155, 16228), (600, 6563), (1112, 6563), (8792, 6563), (9304, 6563), (12, 15859), (4269, 11346), (140, 15731), (268, 15603), (4237, 11378), (14, 14448), (8296, 2064), (4251, 10336), (4267, 10320), (12376, 4007), (12376, 3622), (4315, 3620), (4235, 2096), (4443, 3748), (4315, 3876), (56, 3588), (4251, 2144), (94, 6561), (5001, 11382), (94, 14753), (345, 7716), (345, 6176), (345, 7846), (602, 6565), (5513, 10870)]
private def lf_8 : List (Nat × Nat) := [(4253, 10850), (4237, 10866), (4381, 10978), (4253, 11106), (4253, 11874), (4124, 11235), (4616, 11767), (5144, 11235), (221, 6690), (349, 6818), (221, 6946), (221, 6688), (221, 7712), (221, 14882), (473, 7716), (8286, 7073), (8286, 8097), (8665, 7716), (4186, 12197), (92, 14755), (220, 14627), (348, 14499), (600, 14755), (1112, 14755), (602, 15781), (730, 15653), (858, 15525), (4269, 3152), (1048, 6240), (4252, 11107), (4380, 10979), (221, 15906)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 170 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 170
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 13 (extend g_s1 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 24 (extend g_s1 2 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 32 (extend g_s2 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 41 (extend g_s2 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 45 (extend g_s2 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 46 (extend g_s2 1 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 32 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)
  · exact sound deg 4 41 _ sub' cert_4
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)
  · exact good_sound (a := 8410) (b := 6949) sub' (by decide)
  · exact good_sound (a := 8538) (b := 6821) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9306) (b := 7077) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_5
  · exact sound deg 6 46 _ sub' cert_6
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)

private def g_s3 : Graph := extend g_s1 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 58 (extend g_s3 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 59 (extend g_s3 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 60 (extend g_s3 3 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 63 (extend g_s4 6 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 602) (b := 14757) sub' (by decide)
  · exact good_sound (a := 4747) (b := 3188) sub' (by decide)
  · exact good_sound (a := 88) (b := 16295) sub' (by decide)
  · exact good_sound (a := 88) (b := 16295) sub' (by decide)
  · exact good_sound (a := 4237) (b := 2160) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 730) (b := 14629) sub' (by decide)
  · exact good_sound (a := 858) (b := 14501) sub' (by decide)
  · exact good_sound (a := 600) (b := 15783) sub' (by decide)
  · exact good_sound (a := 1112) (b := 15271) sub' (by decide)
  · exact good_sound (a := 4237) (b := 2160) sub' (by decide)
  · exact sound deg 6 63 _ sub' cert_10
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 58 _ sub' cert_7
  · exact good_sound (a := 522) (b := 15861) sub' (by decide)
  · exact sound deg 2 59 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 60 _ sub' cert_9
  · exact good_sound (a := 8778) (b := 7605) sub' (by decide)
  · exact good_sound (a := 650) (b := 15733) sub' (by decide)
  · exact good_sound (a := 778) (b := 15605) sub' (by decide)
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact good_sound (a := 1032) (b := 15351) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 8714) (b := 7669) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 13 _ sub' cert_1
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact sound deg 5 24 _ sub' cert_2
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact node_3 deg sub'

private def g_s5 : Graph := extend g_0 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 69 (extend g_s5 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 76 (extend g_s5 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 85 (extend g_s5 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 94 (extend g_s5 2 9) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 109 (extend g_s6 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 110 (extend g_s6 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 111 (extend g_s6 3 5) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 113 (extend g_s7 4 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12874) (b := 3477) sub' (by decide)
  · exact good_sound (a := 538) (b := 15845) sub' (by decide)
  · exact good_sound (a := 4747) (b := 3092) sub' (by decide)
  · exact good_sound (a := 24) (b := 16359) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 666) (b := 15717) sub' (by decide)
  · exact good_sound (a := 794) (b := 15589) sub' (by decide)
  · exact good_sound (a := 536) (b := 15847) sub' (by decide)
  · exact good_sound (a := 1048) (b := 15335) sub' (by decide)
  · exact good_sound (a := 4237) (b := 2064) sub' (by decide)
  · exact sound deg 6 113 _ sub' cert_18
  · exact good_sound (a := 8730) (b := 7653) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 109 _ sub' cert_15
  · exact good_sound (a := 522) (b := 15861) sub' (by decide)
  · exact sound deg 2 110 _ sub' cert_16
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 111 _ sub' cert_17
  · exact good_sound (a := 8778) (b := 7605) sub' (by decide)
  · exact good_sound (a := 650) (b := 15733) sub' (by decide)
  · exact good_sound (a := 778) (b := 15605) sub' (by decide)
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact good_sound (a := 1032) (b := 15351) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 8714) (b := 7669) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact sound deg 5 69 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 76 _ sub' cert_12
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact sound deg 5 85 _ sub' cert_13
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact sound deg 6 94 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact node_6 deg sub'

private def g_s8 : Graph := extend g_0 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 5 119 (extend g_s8 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 128 (extend g_s8 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 132 (extend g_s8 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 134 (extend g_s8 1 11) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 1 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 136 (extend g_s9 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 139 (extend g_s9 13 11) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 141 (extend g_s10 3 5) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 3 12

private def g_s12 : Graph := extend g_s11 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 145 (extend g_s12 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 154 (extend g_s12 5 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12376) (b := 4007) sub' (by decide)
  · exact good_sound (a := 12376) (b := 3622) sub' (by decide)
  · exact good_sound (a := 4315) (b := 3620) sub' (by decide)
  · exact sound deg 6 145 _ sub' cert_26
  · exact good_sound (a := 4235) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4443) (b := 3748) sub' (by decide)
  · exact good_sound (a := 4315) (b := 3876) sub' (by decide)
  · exact good_sound (a := 4315) (b := 3620) sub' (by decide)
  · exact good_sound (a := 4315) (b := 3620) sub' (by decide)
  · exact good_sound (a := 221) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 154 _ sub' cert_27

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 155 (extend g_s11 4 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 157) (b := 14434) sub' (by decide)
  · exact good_sound (a := 30) (b := 14432) sub' (by decide)
  · exact good_sound (a := 28) (b := 14819) sub' (by decide)
  · exact good_sound (a := 24) (b := 16359) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 156) (b := 14691) sub' (by decide)
  · exact good_sound (a := 284) (b := 14563) sub' (by decide)
  · exact good_sound (a := 536) (b := 14819) sub' (by decide)
  · exact good_sound (a := 1048) (b := 14819) sub' (by decide)
  · exact good_sound (a := 4235) (b := 2064) sub' (by decide)
  · exact node_12 deg sub'
  · exact sound deg 2 155 _ sub' cert_28

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 14450) sub' (by decide)
  · exact good_sound (a := 14) (b := 14448) sub' (by decide)
  · exact good_sound (a := 12) (b := 14835) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 141 _ sub' cert_25
  · exact good_sound (a := 8778) (b := 7605) sub' (by decide)
  · exact good_sound (a := 140) (b := 14707) sub' (by decide)
  · exact good_sound (a := 268) (b := 14579) sub' (by decide)
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact good_sound (a := 1032) (b := 14835) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 8714) (b := 7669) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8284) (b := 6563) sub' (by decide)
  · exact good_sound (a := 8280) (b := 8103) sub' (by decide)
  · exact good_sound (a := 8280) (b := 8103) sub' (by decide)
  · exact sound deg 4 136 _ sub' cert_23
  · exact good_sound (a := 8280) (b := 8103) sub' (by decide)
  · exact good_sound (a := 8412) (b := 6435) sub' (by decide)
  · exact good_sound (a := 8540) (b := 6307) sub' (by decide)
  · exact good_sound (a := 8792) (b := 6563) sub' (by decide)
  · exact good_sound (a := 9304) (b := 6563) sub' (by decide)
  · exact sound deg 2 139 _ sub' cert_24
  · exact node_10 deg sub'
  · exact absurd rfl hne

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 119 _ sub' cert_19
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8282) (b := 8101) sub' (by decide)
  · exact good_sound (a := 8282) (b := 8101) sub' (by decide)
  · exact sound deg 4 128 _ sub' cert_20
  · exact good_sound (a := 8282) (b := 8101) sub' (by decide)
  · exact good_sound (a := 8410) (b := 7973) sub' (by decide)
  · exact good_sound (a := 8538) (b := 7845) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 132 _ sub' cert_21
  · exact sound deg 2 134 _ sub' cert_22
  · exact node_9 deg sub'
  · exact good_sound (a := 8282) (b := 8101) sub' (by decide)

private def g_s13 : Graph := extend g_0 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 157 (extend g_s13 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 158 (extend g_s13 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 159 (extend g_s13 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 161 (extend g_s13 3 10) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 3 12

private def g_s15 : Graph := extend g_s14 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 6 164 (extend g_s15 4 12) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 157) (b := 6240) sub' (by decide)
  · exact good_sound (a := 30) (b := 6240) sub' (by decide)
  · exact good_sound (a := 28) (b := 6240) sub' (by decide)
  · exact good_sound (a := 24) (b := 16359) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 156) (b := 6240) sub' (by decide)
  · exact good_sound (a := 284) (b := 6240) sub' (by decide)
  · exact good_sound (a := 536) (b := 15847) sub' (by decide)
  · exact good_sound (a := 1048) (b := 6240) sub' (by decide)
  · exact good_sound (a := 4168) (b := 2064) sub' (by decide)
  · exact sound deg 6 164 _ sub' cert_33
  · exact good_sound (a := 8349) (b := 6240) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 602) (b := 15781) sub' (by decide)
  · exact good_sound (a := 4747) (b := 3188) sub' (by decide)
  · exact good_sound (a := 88) (b := 16295) sub' (by decide)
  · exact good_sound (a := 88) (b := 16295) sub' (by decide)
  · exact good_sound (a := 4237) (b := 2160) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 730) (b := 15653) sub' (by decide)
  · exact good_sound (a := 858) (b := 15525) sub' (by decide)
  · exact good_sound (a := 600) (b := 15783) sub' (by decide)
  · exact good_sound (a := 4237) (b := 3184) sub' (by decide)
  · exact good_sound (a := 4237) (b := 2160) sub' (by decide)
  · exact node_15 deg sub'
  · exact absurd (by decide) hn

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 157 _ sub' cert_29
  · exact good_sound (a := 522) (b := 15861) sub' (by decide)
  · exact sound deg 2 158 _ sub' cert_30
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 159 _ sub' cert_31
  · exact good_sound (a := 8778) (b := 7605) sub' (by decide)
  · exact good_sound (a := 650) (b := 15733) sub' (by decide)
  · exact good_sound (a := 778) (b := 15605) sub' (by decide)
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact sound deg 2 161 _ sub' cert_32
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 8714) (b := 7669) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8794) (b := 7589) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 8794) (b := 7589) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8794) (b := 7589) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 8794) (b := 7589) sub' (by decide)
  · exact good_sound (a := 8794) (b := 7589) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 8794) (b := 7589) sub' (by decide)
  · exact good_sound (a := 8794) (b := 7589) sub' (by decide)
  · exact node_13 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30211

theorem PEqualNP.Outside.L_lib_30211 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30211.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
