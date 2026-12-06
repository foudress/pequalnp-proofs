import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30188

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 5], [5, 10], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [5, 11], [5, 6], [0, 6], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 10 ∧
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
  a.testBit 3 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 150, 1, 151, 94, 152, 153, 154, 155, 152, 152, 141, 152, 0]), (11, [156, 157, 158, 2, 159, 0, 0, 160, 161, 162, 163, 0, 164, 92, 93]), (13, [0, 3, 165, 43, 166, 83, 167, 168, 169, 170, 167, 167, 87, 0, 0]), (1, [4, 0, 0, 0, 171, 8, 172, 12, 23, 173, 172, 172, 38, 172, 172]), (12, [0, 174, 175, 176, 176, 176, 0, 177, 178, 179, 5, 7, 0, 180, 181]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 188, 189, 0, 190, 6, 191, 192]), (5, [193, 193, 194, 195, 196, 0, 0, 197, 198, 199, 200, 200, 0, 201, 202]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 188, 189, 0, 190, 203, 191, 192]), (3, [204, 205, 206, 0, 0, 0, 207, 208, 209, 210, 9, 211, 212, 213, 214]), (4, [215, 10, 184, 185, 0, 0, 216, 217, 188, 218, 0, 190, 219, 220, 192]), (2, [221, 11, 0, 0, 0, 221, 221, 221, 221, 221, 221, 221, 221, 221, 221]), (9, [222, 0, 0, 223, 223, 222, 222, 222, 222, 0, 222, 222, 222, 222, 222]), (10, [224, 225, 226, 13, 227, 0, 18, 225, 225, 225, 0, 0, 228, 22, 229]), (12, [0, 174, 175, 176, 176, 176, 0, 14, 178, 179, 15, 17, 0, 180, 181]), (0, [0, 0, 230, 231, 231, 231, 232, 0, 233, 234, 232, 232, 231, 232, 235]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 188, 189, 0, 190, 16, 191, 192]), (5, [193, 236, 194, 195, 196, 0, 0, 236, 198, 199, 200, 200, 0, 201, 202]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 188, 189, 0, 190, 203, 191, 192]), (12, [0, 174, 175, 176, 176, 176, 0, 19, 178, 179, 20, 237, 0, 180, 181]), (0, [0, 0, 230, 231, 231, 231, 232, 0, 233, 234, 232, 238, 231, 232, 235]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 188, 189, 0, 190, 21, 191, 192]), (5, [193, 236, 194, 195, 196, 0, 0, 236, 198, 199, 200, 239, 0, 201, 202]), (6, [0, 240, 241, 242, 242, 242, 0, 243, 244, 245, 246, 247, 248, 0, 249]), (10, [224, 250, 226, 24, 227, 0, 31, 225, 250, 250, 0, 0, 228, 37, 229]), (12, [0, 174, 175, 176, 176, 176, 0, 25, 26, 251, 28, 30, 0, 180, 181]), (0, [0, 0, 252, 253, 253, 253, 232, 0, 254, 255, 232, 232, 253, 232, 256]), (7, [257, 0, 258, 257, 257, 257, 259, 0, 0, 27, 259, 259, 257, 259, 260]), (8, [261, 262, 0, 263, 264, 263, 262, 261, 0, 0, 262, 262, 263, 262, 262]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 265, 189, 0, 190, 29, 191, 192]), (5, [193, 266, 194, 195, 196, 0, 0, 236, 266, 266, 200, 200, 0, 201, 202]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 265, 189, 0, 190, 203, 191, 192]), (12, [0, 174, 175, 176, 176, 176, 0, 32, 33, 251, 35, 237, 0, 180, 181])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 252, 253, 253, 253, 232, 0, 254, 255, 232, 267, 253, 232, 256]), (7, [257, 0, 258, 257, 257, 257, 259, 0, 0, 34, 259, 268, 257, 259, 260]), (8, [261, 262, 0, 263, 264, 263, 262, 261, 0, 0, 262, 262, 263, 262, 262]), (4, [182, 183, 184, 185, 0, 0, 186, 187, 265, 189, 0, 190, 36, 191, 192]), (5, [193, 266, 194, 195, 196, 0, 0, 236, 266, 266, 200, 239, 0, 201, 202]), (6, [0, 240, 241, 242, 242, 242, 0, 243, 269, 270, 246, 247, 248, 0, 249]), (3, [204, 205, 206, 0, 0, 0, 207, 208, 209, 210, 39, 211, 42, 213, 214]), (4, [215, 40, 184, 185, 0, 0, 216, 217, 188, 218, 0, 190, 41, 220, 192]), (5, [271, 272, 273, 195, 274, 0, 0, 275, 276, 277, 278, 278, 0, 279, 280]), (5, [271, 281, 273, 195, 274, 0, 0, 275, 276, 277, 200, 200, 0, 279, 280]), (5, [271, 272, 273, 195, 274, 0, 0, 275, 276, 277, 282, 282, 0, 279, 280]), (1, [44, 0, 0, 0, 171, 48, 172, 52, 63, 173, 172, 172, 78, 172, 172]), (12, [0, 174, 175, 176, 176, 176, 0, 177, 178, 179, 45, 47, 0, 283, 181]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 188, 189, 0, 190, 46, 285, 192]), (5, [286, 286, 194, 195, 196, 0, 0, 197, 198, 199, 200, 200, 0, 287, 202]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 188, 189, 0, 190, 203, 285, 192]), (3, [204, 205, 206, 0, 0, 0, 288, 208, 209, 210, 49, 211, 212, 289, 214]), (4, [215, 50, 184, 185, 0, 0, 284, 217, 188, 218, 0, 190, 219, 285, 192]), (2, [221, 51, 0, 0, 0, 221, 221, 221, 221, 221, 221, 221, 221, 221, 221]), (9, [222, 0, 0, 223, 223, 222, 222, 222, 222, 0, 222, 222, 222, 222, 222]), (10, [290, 291, 292, 53, 293, 0, 58, 291, 291, 291, 0, 0, 294, 62, 295]), (12, [0, 174, 175, 176, 176, 176, 0, 54, 178, 179, 55, 57, 0, 283, 181]), (0, [0, 0, 230, 231, 231, 231, 232, 0, 233, 234, 232, 232, 231, 232, 232]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 188, 189, 0, 190, 56, 285, 192]), (5, [286, 296, 194, 195, 196, 0, 0, 296, 198, 199, 200, 200, 0, 287, 202]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 188, 189, 0, 190, 203, 285, 192]), (12, [0, 174, 175, 176, 176, 176, 0, 59, 178, 179, 60, 237, 0, 283, 181]), (0, [0, 0, 230, 231, 231, 231, 232, 0, 233, 234, 232, 238, 231, 232, 232]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 188, 189, 0, 190, 61, 285, 192]), (5, [286, 296, 194, 195, 196, 0, 0, 296, 198, 199, 200, 239, 0, 287, 202]), (6, [0, 240, 241, 242, 242, 242, 0, 243, 244, 245, 246, 247, 248, 0, 249]), (10, [290, 297, 292, 64, 293, 0, 71, 291, 297, 297, 0, 0, 294, 77, 295])]
private def br_2 : List (Nat × List Nat) := [(12, [0, 174, 175, 176, 176, 176, 0, 65, 66, 251, 68, 70, 0, 283, 181]), (0, [0, 0, 252, 253, 253, 253, 232, 0, 254, 255, 232, 232, 253, 232, 232]), (7, [257, 0, 258, 257, 257, 257, 259, 0, 0, 67, 259, 259, 257, 259, 259]), (8, [261, 262, 0, 263, 264, 263, 262, 261, 0, 0, 262, 262, 263, 262, 262]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 265, 189, 0, 190, 69, 285, 192]), (5, [286, 298, 194, 195, 196, 0, 0, 296, 298, 298, 200, 200, 0, 287, 202]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 265, 189, 0, 190, 203, 285, 192]), (12, [0, 174, 175, 176, 176, 176, 0, 72, 73, 251, 75, 237, 0, 283, 181]), (0, [0, 0, 252, 253, 253, 253, 232, 0, 254, 255, 232, 267, 253, 232, 232]), (7, [257, 0, 258, 257, 257, 257, 259, 0, 0, 74, 259, 268, 257, 259, 259]), (8, [261, 262, 0, 263, 264, 263, 262, 261, 0, 0, 262, 262, 263, 262, 262]), (4, [182, 183, 184, 185, 0, 0, 284, 187, 265, 189, 0, 190, 76, 285, 192]), (5, [286, 298, 194, 195, 196, 0, 0, 296, 298, 298, 200, 239, 0, 287, 202]), (6, [0, 240, 241, 242, 242, 242, 0, 243, 269, 270, 246, 247, 248, 0, 249]), (3, [204, 205, 206, 0, 0, 0, 288, 208, 209, 210, 79, 211, 82, 289, 214]), (4, [215, 80, 184, 185, 0, 0, 284, 217, 188, 218, 0, 190, 81, 285, 192]), (5, [271, 272, 273, 195, 274, 0, 0, 275, 276, 277, 278, 278, 0, 299, 280]), (5, [271, 281, 273, 195, 274, 0, 0, 275, 276, 277, 200, 200, 0, 299, 280]), (5, [271, 272, 273, 195, 274, 0, 0, 275, 276, 277, 282, 282, 0, 299, 280]), (3, [300, 205, 301, 0, 0, 0, 302, 303, 304, 210, 84, 211, 305, 306, 214]), (4, [307, 308, 309, 310, 0, 0, 85, 311, 312, 313, 0, 314, 315, 86, 316]), (1, [216, 0, 0, 0, 171, 216, 172, 216, 216, 173, 172, 172, 216, 172, 172]), (1, [220, 0, 0, 0, 171, 220, 172, 220, 220, 173, 172, 172, 220, 172, 172]), (3, [300, 205, 301, 0, 0, 0, 302, 303, 304, 210, 88, 211, 91, 306, 214]), (5, [317, 318, 319, 195, 320, 0, 0, 321, 322, 323, 89, 90, 0, 324, 325]), (4, [307, 308, 309, 310, 0, 0, 326, 311, 312, 313, 0, 314, 200, 327, 316]), (4, [307, 308, 309, 310, 0, 0, 326, 311, 312, 313, 0, 314, 200, 327, 316]), (5, [317, 318, 319, 195, 320, 0, 0, 321, 322, 323, 282, 282, 0, 324, 325]), (6, [0, 328, 329, 330, 331, 330, 0, 243, 269, 332, 246, 246, 333, 0, 334]), (13, [0, 335, 165, 336, 166, 336, 167, 168, 169, 337, 167, 167, 338, 0, 0]), (11, [156, 157, 158, 95, 159, 0, 0, 160, 161, 162, 163, 0, 164, 139, 140]), (4, [339, 340, 341, 342, 0, 0, 96, 343, 344, 345, 0, 346, 347, 120, 133])]
private def br_3 : List (Nat × List Nat) := [(3, [348, 205, 349, 0, 0, 0, 350, 351, 352, 210, 97, 211, 353, 354, 355]), (2, [356, 98, 0, 0, 0, 356, 108, 356, 356, 356, 356, 356, 356, 118, 119]), (9, [223, 0, 0, 223, 223, 223, 99, 223, 223, 0, 357, 357, 223, 106, 107]), (10, [358, 359, 359, 100, 227, 0, 103, 360, 361, 362, 0, 0, 363, 364, 365]), (12, [0, 366, 367, 368, 368, 368, 0, 101, 102, 251, 186, 186, 0, 369, 370]), (0, [0, 0, 371, 372, 372, 372, 232, 0, 373, 374, 232, 232, 372, 232, 232]), (7, [375, 0, 376, 375, 375, 375, 259, 0, 0, 377, 259, 259, 375, 259, 259]), (12, [0, 366, 367, 368, 368, 368, 0, 104, 105, 251, 186, 378, 0, 369, 370]), (0, [0, 0, 371, 372, 372, 372, 232, 0, 373, 374, 232, 379, 372, 232, 232]), (7, [375, 0, 376, 375, 375, 375, 259, 0, 0, 377, 259, 380, 375, 259, 259]), (12, [0, 366, 367, 368, 368, 368, 0, 381, 382, 383, 186, 186, 0, 369, 370]), (12, [0, 366, 367, 368, 368, 368, 0, 384, 385, 386, 186, 186, 0, 369, 370]), (9, [223, 0, 0, 223, 223, 223, 109, 223, 223, 0, 357, 357, 223, 116, 117]), (10, [387, 388, 226, 110, 227, 0, 113, 389, 390, 391, 0, 0, 392, 393, 394]), (12, [0, 395, 367, 368, 368, 368, 0, 111, 112, 396, 186, 186, 0, 369, 370]), (0, [0, 0, 397, 372, 372, 372, 232, 0, 398, 399, 232, 232, 372, 232, 232]), (7, [375, 0, 400, 375, 375, 375, 259, 0, 0, 377, 259, 259, 375, 259, 259]), (12, [0, 395, 367, 368, 368, 368, 0, 114, 115, 396, 186, 378, 0, 369, 370]), (0, [0, 0, 397, 372, 372, 372, 232, 0, 398, 399, 232, 379, 372, 232, 232]), (7, [375, 0, 400, 375, 375, 375, 259, 0, 0, 377, 259, 380, 375, 259, 259]), (12, [0, 395, 367, 368, 368, 368, 0, 381, 382, 396, 186, 186, 0, 369, 370]), (12, [0, 395, 367, 368, 368, 368, 0, 384, 385, 396, 186, 186, 0, 369, 370]), (12, [0, 395, 401, 368, 368, 368, 0, 402, 403, 396, 186, 186, 0, 404, 370]), (12, [0, 395, 405, 368, 368, 368, 0, 406, 407, 396, 186, 186, 0, 404, 408]), (3, [348, 205, 349, 0, 0, 0, 350, 351, 352, 210, 121, 211, 353, 354, 355]), (2, [409, 122, 0, 0, 0, 409, 409, 409, 409, 409, 409, 409, 409, 127, 132]), (6, [0, 123, 329, 124, 331, 410, 0, 243, 269, 411, 246, 246, 410, 0, 412]), (9, [223, 0, 0, 223, 223, 223, 413, 223, 223, 0, 413, 414, 223, 415, 416]), (9, [223, 0, 0, 223, 223, 223, 413, 223, 223, 0, 413, 413, 223, 125, 126]), (12, [0, 366, 367, 368, 368, 368, 0, 381, 382, 383, 417, 417, 0, 369, 370]), (12, [0, 366, 367, 368, 368, 368, 0, 384, 385, 386, 417, 417, 0, 369, 370]), (6, [0, 128, 329, 129, 331, 410, 0, 243, 269, 411, 246, 246, 410, 0, 412])]
private def br_4 : List (Nat × List Nat) := [(9, [223, 0, 0, 223, 223, 223, 413, 223, 223, 0, 413, 413, 223, 418, 419]), (9, [223, 0, 0, 223, 223, 223, 413, 223, 223, 0, 413, 413, 223, 130, 131]), (12, [0, 395, 367, 368, 368, 368, 0, 420, 421, 396, 417, 417, 0, 422, 370]), (12, [0, 395, 367, 368, 368, 368, 0, 384, 385, 396, 417, 417, 0, 422, 370]), (12, [0, 395, 423, 368, 368, 368, 0, 424, 425, 396, 417, 417, 0, 422, 426]), (3, [348, 205, 349, 0, 0, 0, 350, 351, 352, 210, 134, 211, 353, 354, 355]), (2, [427, 135, 0, 0, 0, 427, 427, 427, 427, 427, 427, 427, 427, 427, 137]), (9, [223, 0, 0, 223, 223, 223, 428, 223, 223, 0, 428, 428, 223, 428, 136]), (12, [0, 366, 367, 368, 368, 368, 0, 384, 385, 386, 429, 429, 0, 369, 370]), (9, [223, 0, 0, 223, 223, 223, 428, 223, 223, 0, 428, 428, 223, 428, 138]), (12, [0, 395, 367, 368, 368, 368, 0, 430, 431, 396, 429, 429, 0, 422, 432]), (6, [0, 328, 329, 330, 331, 330, 0, 243, 269, 332, 246, 246, 333, 0, 334]), (13, [0, 335, 165, 336, 166, 336, 167, 168, 169, 337, 167, 167, 338, 0, 0]), (3, [348, 205, 349, 0, 0, 0, 350, 351, 352, 210, 142, 433, 149, 354, 355]), (5, [434, 435, 436, 195, 437, 0, 0, 438, 439, 440, 143, 144, 0, 441, 442]), (4, [339, 340, 341, 342, 0, 0, 326, 343, 344, 345, 0, 443, 200, 444, 445]), (4, [339, 340, 341, 342, 0, 0, 326, 343, 344, 345, 0, 145, 200, 444, 445]), (10, [446, 447, 448, 146, 449, 0, 450, 451, 452, 453, 0, 0, 450, 450, 450]), (11, [454, 455, 456, 346, 346, 0, 0, 457, 458, 459, 163, 0, 460, 147, 148]), (6, [0, 461, 329, 462, 331, 463, 0, 243, 269, 464, 246, 246, 463, 0, 465]), (12, [0, 174, 466, 467, 468, 469, 0, 470, 471, 472, 473, 473, 0, 474, 473]), (5, [434, 435, 436, 195, 437, 0, 0, 438, 439, 440, 282, 282, 0, 441, 442])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(4139, 27732), (4139, 27728), (4155, 27712), (4139, 28628), (4139, 28500), (4139, 28244), (24680, 3991), (24680, 3094), (107, 3092), (107, 3088), (107, 3988), (107, 3860), (107, 3604), (123, 3072), (24680, 8087), (4139, 11348), (4139, 11344), (4155, 11328), (4139, 12244), (4139, 12116), (4139, 11860), (4525, 27730), (4541, 27714), (4541, 28226), (4138, 28629), (4156, 28611), (4152, 28611), (4540, 27715), (4412, 27843), (4668, 27843), (28728, 4035), (20536, 12227)]
private def lf_1 : List (Nat × Nat) := [(27, 7200), (26, 7200), (28, 32739), (24, 32739), (91, 7200), (154, 7200), (284, 31971), (538, 7200), (2072, 30691), (8218, 7200), (16408, 16355), (28760, 4003), (60, 28611), (40, 32727), (56, 28611), (444, 27715), (316, 27843), (572, 27843), (4123, 3104), (24632, 4035), (16440, 12227), (6168, 26595), (397, 31842), (10, 32757), (12, 32739), (8266, 8117), (396, 31843), (268, 31971), (522, 32245), (2056, 30711), (4493, 27746), (8202, 8181)]
private def lf_2 : List (Nat × Nat) := [(16392, 16375), (413, 31842), (24664, 8099), (412, 31843), (540, 31971), (4509, 27746), (24600, 8163), (26, 32741), (26, 32737), (5049, 27718), (24696, 1923), (24696, 1922), (107, 1044), (107, 1040), (24696, 6019), (8298, 18325), (4157, 28610), (4153, 28610), (4282, 27713), (4413, 27842), (4669, 27842), (20537, 12226), (28760, 4002), (6200, 26563), (6201, 26562), (2104, 26563), (106, 26517), (124, 26499), (120, 26499), (4139, 4052), (380, 25731), (636, 25731)]
private def lf_3 : List (Nat × Nat) := [(4155, 3136), (2168, 26499), (4216, 26499), (16504, 10115), (24696, 1794), (4650, 28117), (4157, 28482), (4153, 28482), (4266, 28501), (4266, 28245), (20537, 12098), (4281, 28482), (4285, 28482), (4412, 27841), (20665, 12098), (4521, 27734), (4797, 27970), (4392, 28375), (4781, 27986), (284, 7200), (28760, 3874), (6201, 26434), (6329, 26434), (4139, 3924), (618, 26005), (445, 31810), (42, 28629), (60, 32707), (56, 32707), (444, 31811), (316, 31939), (572, 31939)]
private def lf_4 : List (Nat × Nat) := [(26, 3104), (24632, 8131), (16440, 16323), (42, 32725), (4107, 3104), (12344, 4035), (8280, 8099), (8216, 8163), (12376, 4003), (8248, 4035), (8264, 8119), (8200, 8183), (8312, 1923), (8312, 1922), (8296, 1044), (8296, 1040), (8312, 6019), (8312, 18307), (12376, 4002), (8312, 1794), (12376, 3874), (8248, 8131), (11, 15456), (12, 15456), (24648, 8119), (138, 15456), (268, 15456), (4107, 11360), (24584, 8183), (27, 15456), (26, 15456), (28, 15456)]
private def lf_5 : List (Nat × Nat) := [(24, 15456), (154, 15456), (284, 15456), (538, 15456), (2072, 13408), (4123, 11360), (16408, 15456), (59, 15424), (58, 15424), (60, 15424), (56, 15424), (186, 15424), (316, 15424), (570, 15424), (24616, 4055), (16440, 15424), (91, 3104), (24600, 3104), (106, 28565), (4139, 3156), (104, 28567), (4139, 3152), (618, 28053), (4200, 28567), (16488, 12183), (8298, 20373), (8296, 20375), (8810, 19861), (12392, 20375), (27, 31840), (26, 31840), (28, 31840)]
private def lf_6 : List (Nat × Nat) := [(24, 31840), (154, 31840), (284, 31840), (538, 31840), (2072, 29792), (4123, 27744), (11, 31840), (12, 31840), (24650, 8117), (138, 31840), (268, 31840), (4107, 27744), (24586, 8181), (16394, 16373), (24666, 8101), (24666, 8097), (24696, 1927), (1017, 1030), (24696, 1926), (24696, 1798), (24696, 1542), (24696, 6023), (1017, 25606), (1017, 17414), (4154, 28609), (4156, 28609), (4152, 28615), (28728, 4039), (20536, 12231), (4266, 27733), (4153, 27718), (4282, 28481)]
private def lf_7 : List (Nat × Nat) := [(4282, 28225), (4281, 27718), (4906, 27861), (4412, 28353), (6200, 26567), (6201, 25670), (6329, 25670), (29624, 3143), (29496, 3271), (29240, 3527), (21432, 11335), (21304, 11463), (21048, 11719), (24680, 1943), (1001, 1046), (107, 1940), (107, 1812), (107, 1556), (24680, 6039), (1001, 25622), (1001, 17430), (4154, 28613), (4666, 28101), (4282, 27717), (4282, 28485), (4282, 28229), (4922, 27845), (91, 31780), (91, 32676), (91, 32548), (91, 31776), (91, 23588)]
private def lf_8 : List (Nat × Nat) := [(91, 24484), (91, 24356), (91, 23584), (24602, 8165), (8219, 7264), (4139, 3668), (8219, 23648), (24602, 8161), (11161, 5222), (13241, 3142), (21433, 3142), (8219, 7200), (13225, 3158), (21417, 3158), (29608, 3159), (29480, 3287), (28712, 4055), (8219, 23588), (8219, 24484), (8219, 24356), (8219, 23584), (16410, 16357), (16410, 16353), (16410, 7200), (21416, 11351), (21288, 11479), (20520, 12247), (26698, 6069), (59, 31808), (58, 31808), (60, 31808), (56, 31808)]
private def lf_9 : List (Nat × Nat) := [(186, 31808), (316, 31808), (570, 31808), (24618, 4053), (16426, 12245), (2139, 1056), (8219, 3104), (16410, 3104), (2088, 1943), (2088, 1046), (2088, 1044), (2088, 1040), (2104, 29760), (2088, 1942), (2088, 1814), (2088, 1558), (2075, 29792), (2074, 29792), (2076, 29792), (2202, 29792), (2332, 29792), (2586, 29792), (24682, 8085), (106, 32661), (104, 32663), (10267, 5216), (618, 32149), (10267, 21600), (107, 23572), (4136, 28631), (107, 23568), (2139, 5152)]
private def lf_10 : List (Nat × Nat) := [(107, 24468), (107, 24340), (107, 24084), (123, 23552), (123, 31744)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 150 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 150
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

private def g_s1 : Graph := extend g_0 14 3

private def g_s2 : Graph := extend g_s1 11 3

private def g_s3 : Graph := extend g_s2 13 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 4 (extend g_s3 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 8 (extend g_s3 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 12 (extend g_s3 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 23 (extend g_s3 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 38 (extend g_s3 1 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 4 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4525) (b := 27730) sub' (by decide)
  · exact sound deg 5 8 _ sub' cert_1
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact sound deg 5 12 _ sub' cert_2
  · exact sound deg 5 23 _ sub' cert_3
  · exact good_sound (a := 4541) (b := 28226) sub' (by decide)
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact sound deg 4 38 _ sub' cert_4
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)

private def g_s4 : Graph := extend g_s2 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 44 (extend g_s4 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 48 (extend g_s4 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 52 (extend g_s4 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 63 (extend g_s4 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 78 (extend g_s4 1 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 44 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4525) (b := 27730) sub' (by decide)
  · exact sound deg 5 48 _ sub' cert_6
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact sound deg 5 52 _ sub' cert_7
  · exact sound deg 5 63 _ sub' cert_8
  · exact good_sound (a := 4541) (b := 28226) sub' (by decide)
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact sound deg 4 78 _ sub' cert_9
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)
  · exact good_sound (a := 4541) (b := 27714) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 83 (extend g_s2 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 87 (extend g_s2 13 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 4139) (b := 11348) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4139) (b := 11344) sub' (by decide)
  · exact sound deg 4 83 _ sub' cert_10
  · exact good_sound (a := 4155) (b := 11328) sub' (by decide)
  · exact good_sound (a := 4139) (b := 12244) sub' (by decide)
  · exact good_sound (a := 4139) (b := 12116) sub' (by decide)
  · exact good_sound (a := 4139) (b := 11860) sub' (by decide)
  · exact good_sound (a := 4155) (b := 11328) sub' (by decide)
  · exact good_sound (a := 4155) (b := 11328) sub' (by decide)
  · exact sound deg 4 87 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 92 (extend g_s1 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 93 (extend g_s1 11 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24680) (b := 3991) sub' (by decide)
  · exact good_sound (a := 24680) (b := 3094) sub' (by decide)
  · exact good_sound (a := 107) (b := 3092) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 107) (b := 3088) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 107) (b := 3988) sub' (by decide)
  · exact good_sound (a := 107) (b := 3860) sub' (by decide)
  · exact good_sound (a := 107) (b := 3604) sub' (by decide)
  · exact good_sound (a := 123) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24680) (b := 8087) sub' (by decide)
  · exact sound deg 2 92 _ sub' cert_12
  · exact sound deg 2 93 _ sub' cert_13

private def g_s5 : Graph := extend g_0 14 5

private def g_s6 : Graph := extend g_s5 11 3

private def g_s7 : Graph := extend g_s6 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 97 (extend g_s7 3 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 31840) sub' (by decide)
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact good_sound (a := 12) (b := 31840) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24650) (b := 8117) sub' (by decide)
  · exact good_sound (a := 138) (b := 31840) sub' (by decide)
  · exact good_sound (a := 268) (b := 31840) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact sound deg 6 97 _ sub' cert_14
  · exact good_sound (a := 2056) (b := 30711) sub' (by decide)
  · exact good_sound (a := 4107) (b := 27744) sub' (by decide)
  · exact good_sound (a := 24586) (b := 8181) sub' (by decide)
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 120 (extend g_s6 4 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 133 (extend g_s6 4 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27) (b := 31840) sub' (by decide)
  · exact good_sound (a := 26) (b := 31840) sub' (by decide)
  · exact good_sound (a := 28) (b := 31840) sub' (by decide)
  · exact good_sound (a := 24) (b := 31840) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 154) (b := 31840) sub' (by decide)
  · exact good_sound (a := 284) (b := 31840) sub' (by decide)
  · exact good_sound (a := 538) (b := 31840) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2072) (b := 29792) sub' (by decide)
  · exact good_sound (a := 4123) (b := 27744) sub' (by decide)
  · exact sound deg 6 120 _ sub' cert_15
  · exact sound deg 5 133 _ sub' cert_16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 139 (extend g_s5 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 140 (extend g_s5 11 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24680) (b := 3991) sub' (by decide)
  · exact good_sound (a := 24680) (b := 3094) sub' (by decide)
  · exact good_sound (a := 107) (b := 3092) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 107) (b := 3088) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 107) (b := 3988) sub' (by decide)
  · exact good_sound (a := 107) (b := 3860) sub' (by decide)
  · exact good_sound (a := 107) (b := 3604) sub' (by decide)
  · exact good_sound (a := 123) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24680) (b := 8087) sub' (by decide)
  · exact sound deg 2 139 _ sub' cert_17
  · exact sound deg 2 140 _ sub' cert_18

private def g_s8 : Graph := extend g_0 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 142 (extend g_s8 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 149 (extend g_s8 3 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 31840) sub' (by decide)
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact good_sound (a := 12) (b := 31840) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24650) (b := 8117) sub' (by decide)
  · exact good_sound (a := 138) (b := 31840) sub' (by decide)
  · exact good_sound (a := 268) (b := 31840) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact sound deg 6 142 _ sub' cert_19
  · exact good_sound (a := 26698) (b := 6069) sub' (by decide)
  · exact sound deg 2 149 _ sub' cert_20
  · exact good_sound (a := 24586) (b := 8181) sub' (by decide)
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4139) (b := 27732) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4139) (b := 27728) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 4155) (b := 27712) sub' (by decide)
  · exact good_sound (a := 4139) (b := 28628) sub' (by decide)
  · exact good_sound (a := 4139) (b := 28500) sub' (by decide)
  · exact good_sound (a := 4139) (b := 28244) sub' (by decide)
  · exact good_sound (a := 4155) (b := 27712) sub' (by decide)
  · exact good_sound (a := 4155) (b := 27712) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 4155) (b := 27712) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30188

theorem PEqualNP.Outside.L_lib_30188 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 5], [5, 10], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [5, 11], [5, 6], [0, 6], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30188.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
