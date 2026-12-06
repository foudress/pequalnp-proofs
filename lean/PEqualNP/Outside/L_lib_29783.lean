import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29783

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 12 ∧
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
  a.testBit 11 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [153, 1, 154, 38, 0, 0, 114, 155, 156, 157, 139, 158, 0, 149, 159]), (9, [160, 0, 0, 161, 2, 160, 160, 160, 160, 0, 162, 37, 160, 160, 160]), (2, [163, 164, 0, 0, 3, 163, 163, 163, 163, 163, 164, 0, 163, 163, 163]), (11, [165, 166, 167, 0, 0, 168, 169, 170, 171, 172, 173, 0, 4, 174, 175]), (8, [176, 5, 0, 177, 21, 176, 176, 176, 0, 0, 178, 177, 176, 176, 176]), (6, [0, 0, 179, 180, 181, 182, 0, 183, 184, 185, 186, 6, 182, 182, 182]), (13, [187, 188, 188, 7, 188, 0, 0, 189, 190, 191, 188, 8, 192, 0, 193]), (3, [194, 195, 196, 0, 0, 0, 197, 198, 199, 200, 201, 202, 203, 204, 205]), (7, [206, 0, 9, 207, 13, 206, 206, 0, 0, 17, 208, 207, 206, 206, 206]), (14, [0, 209, 210, 211, 10, 212, 0, 12, 213, 214, 215, 211, 212, 212, 0]), (3, [216, 195, 196, 0, 0, 0, 197, 217, 218, 219, 201, 202, 220, 204, 11]), (5, [221, 222, 223, 224, 225, 0, 0, 226, 227, 228, 229, 224, 230, 230, 0]), (0, [0, 0, 231, 232, 233, 234, 234, 0, 235, 236, 237, 232, 234, 234, 234]), (14, [0, 209, 210, 211, 14, 212, 0, 16, 238, 239, 215, 211, 212, 212, 0]), (3, [216, 195, 196, 0, 0, 0, 197, 240, 241, 242, 201, 202, 220, 204, 15]), (5, [221, 222, 223, 224, 225, 0, 0, 226, 243, 244, 229, 224, 230, 230, 0]), (0, [0, 0, 231, 232, 245, 234, 234, 0, 246, 247, 237, 232, 234, 234, 234]), (14, [0, 209, 210, 211, 18, 212, 0, 20, 248, 214, 215, 211, 212, 212, 0]), (3, [216, 195, 196, 0, 0, 0, 197, 240, 249, 219, 201, 202, 220, 204, 19]), (5, [221, 222, 223, 224, 225, 0, 0, 226, 250, 228, 229, 224, 230, 230, 0]), (0, [0, 0, 231, 232, 245, 234, 234, 0, 246, 247, 237, 232, 234, 234, 234]), (6, [0, 0, 179, 180, 181, 182, 0, 183, 184, 185, 186, 22, 182, 182, 182]), (13, [187, 188, 188, 23, 188, 0, 0, 189, 190, 191, 188, 24, 192, 0, 193]), (3, [194, 195, 196, 0, 0, 0, 197, 198, 199, 251, 201, 202, 203, 204, 205]), (7, [206, 0, 25, 207, 29, 206, 206, 0, 0, 33, 208, 207, 206, 206, 206]), (14, [0, 209, 210, 211, 26, 212, 0, 28, 252, 253, 215, 211, 212, 212, 0]), (3, [216, 195, 196, 0, 0, 0, 197, 217, 218, 251, 201, 202, 220, 204, 27]), (5, [221, 222, 223, 224, 225, 0, 0, 226, 254, 255, 229, 224, 230, 230, 0]), (0, [0, 0, 231, 232, 233, 234, 234, 0, 235, 236, 237, 232, 234, 234, 234]), (14, [0, 209, 210, 211, 30, 212, 0, 32, 238, 253, 215, 211, 212, 212, 0]), (3, [216, 195, 196, 0, 0, 0, 197, 240, 241, 251, 201, 202, 220, 204, 31]), (5, [221, 222, 223, 224, 225, 0, 0, 226, 243, 255, 229, 224, 230, 230, 0])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 231, 232, 245, 234, 234, 0, 246, 247, 237, 232, 234, 234, 234]), (14, [0, 209, 210, 211, 34, 212, 0, 36, 248, 253, 215, 211, 212, 212, 0]), (3, [216, 195, 196, 0, 0, 0, 197, 240, 249, 251, 201, 202, 220, 204, 35]), (5, [221, 222, 223, 224, 225, 0, 0, 226, 250, 255, 229, 224, 230, 230, 0]), (0, [0, 0, 231, 232, 245, 234, 234, 0, 246, 247, 237, 232, 234, 234, 234]), (2, [163, 164, 0, 0, 256, 163, 163, 163, 163, 163, 164, 0, 163, 163, 163]), (2, [257, 257, 0, 0, 39, 257, 257, 257, 257, 257, 257, 0, 257, 257, 257]), (10, [258, 258, 0, 0, 259, 258, 258, 258, 258, 258, 0, 40, 258, 258, 258]), (11, [165, 260, 167, 0, 0, 168, 261, 170, 171, 172, 262, 0, 41, 263, 175]), (1, [264, 0, 0, 42, 265, 264, 264, 264, 264, 264, 0, 78, 264, 264, 264]), (9, [266, 0, 0, 256, 43, 266, 266, 266, 266, 0, 267, 256, 266, 266, 266]), (6, [0, 0, 268, 44, 269, 270, 0, 271, 272, 273, 274, 47, 270, 270, 270]), (3, [45, 275, 196, 0, 0, 0, 197, 276, 277, 278, 201, 202, 279, 280, 46]), (14, [0, 281, 282, 211, 283, 284, 0, 285, 286, 287, 288, 211, 284, 284, 0]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 291, 292, 229, 224, 293, 293, 0]), (8, [294, 48, 0, 177, 63, 294, 294, 294, 0, 0, 178, 177, 294, 294, 294]), (13, [187, 188, 295, 49, 296, 0, 0, 189, 190, 191, 297, 50, 298, 0, 193]), (3, [194, 275, 196, 0, 0, 0, 197, 198, 199, 278, 201, 202, 299, 204, 205]), (7, [300, 0, 51, 207, 55, 300, 300, 0, 0, 59, 208, 207, 300, 300, 300]), (14, [0, 281, 210, 211, 52, 284, 0, 54, 301, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 304, 278, 201, 202, 220, 204, 53]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 305, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 56, 284, 0, 58, 311, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 312, 278, 201, 202, 220, 204, 57]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 313, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 60, 284, 0, 62, 314, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 315, 278, 201, 202, 220, 204, 61]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 316, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (13, [187, 188, 295, 64, 296, 0, 0, 189, 190, 191, 297, 65, 298, 0, 193])]
private def br_2 : List (Nat × List Nat) := [(3, [194, 275, 196, 0, 0, 0, 197, 198, 199, 278, 201, 202, 299, 204, 205]), (7, [300, 0, 66, 207, 70, 300, 300, 0, 0, 74, 208, 207, 300, 300, 300]), (14, [0, 281, 210, 211, 67, 284, 0, 69, 317, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 218, 278, 201, 202, 220, 204, 68]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 318, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 71, 284, 0, 73, 238, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 241, 278, 201, 202, 220, 204, 72]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 243, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 75, 284, 0, 77, 248, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 249, 278, 201, 202, 220, 204, 76]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 250, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (9, [266, 0, 0, 256, 79, 266, 266, 266, 266, 0, 267, 256, 266, 266, 266]), (6, [0, 0, 268, 80, 269, 270, 0, 271, 272, 273, 274, 83, 270, 270, 270]), (3, [81, 275, 196, 0, 0, 0, 197, 319, 320, 278, 201, 202, 321, 280, 82]), (14, [0, 281, 282, 211, 283, 284, 0, 285, 286, 287, 288, 211, 284, 284, 0]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 291, 292, 229, 224, 293, 293, 0]), (8, [294, 84, 0, 177, 99, 294, 294, 294, 0, 0, 178, 177, 294, 294, 294]), (13, [187, 188, 295, 85, 296, 0, 0, 189, 190, 191, 297, 86, 298, 0, 193]), (3, [194, 275, 196, 0, 0, 0, 197, 198, 199, 278, 201, 202, 299, 204, 205]), (7, [300, 0, 87, 207, 91, 300, 300, 0, 0, 95, 208, 207, 300, 300, 300]), (14, [0, 281, 210, 211, 88, 284, 0, 90, 301, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 304, 278, 201, 202, 220, 204, 89]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 305, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 92, 284, 0, 94, 311, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 312, 278, 201, 202, 220, 204, 93]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 313, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 96, 284, 0, 98, 314, 302, 215, 211, 284, 284, 0])]
private def br_3 : List (Nat × List Nat) := [(3, [283, 275, 196, 0, 0, 0, 197, 303, 315, 278, 201, 202, 220, 204, 97]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 316, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (13, [187, 188, 295, 100, 296, 0, 0, 189, 190, 191, 297, 101, 298, 0, 193]), (3, [194, 275, 196, 0, 0, 0, 197, 198, 199, 278, 201, 202, 299, 204, 205]), (7, [300, 0, 102, 207, 106, 300, 300, 0, 0, 110, 208, 207, 300, 300, 300]), (14, [0, 281, 210, 211, 103, 284, 0, 105, 317, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 218, 278, 201, 202, 220, 204, 104]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 318, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 107, 284, 0, 109, 238, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 241, 278, 201, 202, 220, 204, 108]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 243, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (14, [0, 281, 210, 211, 111, 284, 0, 113, 248, 302, 215, 211, 284, 284, 0]), (3, [283, 275, 196, 0, 0, 0, 197, 303, 249, 278, 201, 202, 220, 204, 112]), (5, [221, 289, 223, 224, 290, 0, 0, 226, 250, 292, 229, 224, 293, 293, 0]), (0, [0, 0, 306, 232, 307, 308, 308, 0, 309, 310, 237, 232, 308, 308, 308]), (9, [322, 0, 0, 323, 115, 322, 135, 322, 322, 0, 324, 138, 322, 322, 322]), (2, [325, 164, 0, 0, 116, 325, 164, 325, 325, 325, 164, 0, 164, 164, 325]), (11, [165, 166, 167, 0, 0, 168, 169, 170, 171, 172, 173, 0, 117, 174, 175]), (8, [326, 118, 0, 177, 123, 326, 128, 326, 0, 0, 178, 177, 326, 326, 326]), (14, [0, 209, 210, 211, 119, 327, 0, 121, 122, 214, 215, 211, 327, 327, 0]), (3, [216, 195, 196, 0, 0, 0, 328, 240, 218, 219, 201, 202, 220, 329, 120]), (5, [330, 222, 223, 224, 331, 0, 0, 332, 333, 228, 229, 224, 334, 334, 0]), (0, [0, 0, 231, 232, 245, 335, 336, 0, 246, 247, 237, 232, 336, 336, 335]), (7, [337, 0, 213, 207, 238, 338, 337, 0, 0, 248, 208, 207, 337, 337, 338]), (14, [0, 209, 210, 211, 124, 327, 0, 126, 127, 253, 215, 211, 327, 327, 0]), (3, [216, 195, 196, 0, 0, 0, 328, 240, 218, 251, 201, 202, 220, 329, 125]), (5, [330, 222, 223, 224, 331, 0, 0, 332, 333, 255, 229, 224, 334, 334, 0]), (0, [0, 0, 231, 232, 245, 335, 339, 0, 246, 247, 237, 232, 339, 339, 335]), (7, [340, 0, 252, 207, 238, 338, 340, 0, 0, 248, 208, 207, 340, 340, 338])]
private def br_4 : List (Nat × List Nat) := [(13, [341, 342, 343, 129, 344, 0, 0, 345, 346, 347, 348, 132, 349, 0, 350]), (14, [0, 351, 352, 353, 353, 353, 0, 130, 131, 354, 355, 353, 327, 327, 0]), (0, [0, 0, 231, 232, 245, 335, 336, 0, 356, 247, 237, 232, 336, 336, 335]), (7, [337, 0, 252, 207, 238, 338, 337, 0, 0, 248, 208, 207, 337, 337, 338]), (14, [0, 351, 352, 353, 353, 353, 0, 133, 134, 354, 355, 353, 327, 327, 0]), (0, [0, 0, 231, 232, 245, 335, 336, 0, 356, 247, 237, 232, 336, 336, 335]), (7, [337, 0, 252, 207, 238, 338, 337, 0, 0, 248, 208, 207, 337, 337, 338]), (14, [0, 357, 358, 359, 359, 359, 0, 136, 137, 360, 361, 359, 327, 327, 0]), (0, [0, 0, 362, 363, 245, 335, 336, 0, 364, 365, 366, 367, 336, 336, 335]), (7, [337, 0, 368, 369, 238, 338, 337, 0, 0, 370, 371, 372, 337, 337, 338]), (2, [325, 164, 0, 0, 256, 325, 164, 325, 325, 325, 164, 0, 164, 164, 325]), (1, [373, 0, 0, 374, 265, 373, 373, 373, 373, 373, 0, 140, 373, 373, 373]), (2, [375, 375, 0, 0, 141, 375, 375, 375, 375, 375, 145, 0, 375, 375, 375]), (6, [0, 0, 274, 376, 274, 377, 0, 378, 379, 380, 274, 142, 377, 377, 377]), (9, [381, 0, 0, 256, 143, 381, 381, 381, 381, 0, 267, 256, 381, 381, 381]), (10, [382, 383, 0, 0, 259, 144, 383, 384, 385, 386, 0, 387, 383, 383, 388]), (3, [389, 390, 391, 0, 0, 0, 197, 392, 393, 394, 201, 202, 395, 280, 396]), (6, [0, 0, 397, 376, 274, 377, 0, 398, 399, 400, 397, 146, 377, 377, 377]), (9, [381, 0, 0, 164, 164, 381, 381, 381, 381, 0, 147, 164, 381, 381, 381]), (10, [382, 383, 0, 0, 259, 148, 383, 384, 385, 386, 0, 387, 383, 383, 388]), (3, [389, 401, 402, 0, 0, 0, 403, 392, 393, 404, 395, 405, 395, 406, 396]), (13, [407, 150, 408, 151, 344, 0, 0, 409, 410, 411, 152, 412, 349, 0, 413]), (6, [0, 0, 414, 415, 181, 416, 0, 417, 418, 419, 420, 421, 422, 422, 416]), (10, [423, 423, 0, 0, 259, 423, 423, 423, 423, 423, 0, 424, 423, 383, 423]), (1, [425, 0, 0, 426, 265, 425, 427, 425, 425, 428, 0, 429, 427, 427, 425])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(2453, 29802), (2068, 30699), (2452, 29803), (2324, 29931), (2580, 29931), (2064, 30703), (18837, 13418), (2078, 29665), (2070, 29673), (2070, 30697), (3098, 29669), (19385, 13382), (2437, 29818), (2054, 29681), (2052, 30715), (18853, 13402), (2118, 29617), (2436, 29819), (2308, 29947), (2564, 29947), (3076, 29681), (10310, 21425), (18821, 13434), (2078, 29153), (18857, 13398), (19881, 12374), (19499, 12372), (2070, 28776), (18479, 12368), (2078, 28768), (18479, 13264), (18479, 13136)]
private def lf_1 : List (Nat × Nat) := [(18479, 12880), (2070, 29800), (2152, 14231), (2152, 13334), (2152, 14230), (2152, 14102), (2152, 13846), (2078, 12288), (2152, 30615), (2160, 14223), (2062, 29681), (2060, 29681), (2120, 30647), (2160, 14222), (2160, 14094), (3594, 29173), (3080, 29687), (2056, 30711), (2070, 12296), (10248, 22519), (2160, 30607), (2078, 28897), (18601, 13398), (19625, 12374), (18478, 13265), (18476, 13265), (18472, 14295), (2078, 28704), (19754, 12501), (20010, 12757), (19496, 13271), (2063, 28720)]
private def lf_2 : List (Nat × Nat) := [(2188, 28720), (2316, 28720), (2572, 28720), (18480, 14287), (18504, 14263), (2094, 13265), (2092, 13265), (2088, 14295), (18504, 13366), (18504, 14262), (3370, 12501), (3626, 12757), (3112, 13271), (2078, 12320), (19626, 12373), (18473, 13398), (18604, 12369), (2078, 28769), (18604, 13137), (18604, 12881), (19497, 12374), (18732, 12497), (18988, 12497), (2190, 28720), (2316, 28913), (2572, 28913), (2348, 12497), (2604, 12497), (18606, 12369), (18606, 13137), (18606, 12881), (18732, 13009)]
private def lf_3 : List (Nat × Nat) := [(2316, 29425), (2348, 13009), (2572, 29169), (20266, 12501), (18988, 12753), (3882, 12501), (2604, 12753), (19369, 13398), (2072, 30695), (2072, 30691), (18861, 13394), (3074, 29693), (3138, 29629), (3072, 29695), (11330, 21437), (2072, 29667), (18861, 12370), (2072, 29665), (20393, 12374), (18475, 12372), (18475, 12368), (2072, 28768), (18475, 13268), (18475, 13140), (18475, 12884), (18475, 13396), (2058, 29685), (19507, 13260), (19507, 13132), (2570, 29173), (18487, 12360), (10312, 22455)]
private def lf_4 : List (Nat × Nat) := [(18474, 13269), (2059, 28724), (2059, 28720), (2072, 28704), (2059, 29620), (2059, 29492), (2059, 29236), (2059, 29748), (2090, 13269), (18504, 12336), (18504, 14134), (2602, 12757), (2072, 12320), (2072, 29153), (2152, 12308), (2152, 12304), (2152, 13332), (2072, 12288), (2160, 12296), (2072, 28897), (18730, 12501), (18986, 12757), (2186, 28720), (2314, 28917), (2346, 12501), (18602, 12373), (18602, 12369), (2072, 28769), (18602, 13141), (18602, 12885), (18730, 12497), (2314, 28913)]
private def lf_5 : List (Nat × Nat) := [(2346, 12497), (18730, 13013), (2314, 29429), (2346, 13013), (19242, 12501), (2858, 12501), (18483, 13260), (18483, 13132), (18483, 12360), (2142, 29601), (2134, 29609), (2134, 30633), (3162, 29605), (2142, 29089), (2143, 28704), (2127, 28720), (10319, 20528), (18510, 13233), (18447, 12336), (18447, 13232), (18447, 13104), (2143, 12320), (2142, 28705), (18622, 12353), (18748, 12481), (2142, 28833), (18872, 12353), (18744, 12481), (2158, 13201), (2537, 13334), (3179, 12308), (2159, 12304)]
private def lf_6 : List (Nat × Nat) := [(2159, 13200), (2159, 13072), (2159, 12816), (2537, 13332), (2175, 12288), (2158, 29585), (18494, 12737), (18492, 12737), (18488, 12737), (19000, 12737), (19512, 12737), (18622, 12609), (18494, 13249), (18492, 13249), (18488, 13249), (2517, 30250), (19512, 13249), (2133, 30634), (2134, 28713), (18622, 13121), (18622, 12865), (2134, 29737), (2129, 30638), (2261, 30506), (2134, 28841), (18748, 12993), (2134, 29865), (2257, 30510), (3096, 29667), (3092, 29675), (3096, 29671), (3092, 28776)]
private def lf_7 : List (Nat × Nat) := [(3096, 28768), (18475, 14292), (18475, 14164), (18475, 13908), (3096, 29665), (3985, 28782), (18877, 13378), (3984, 28783), (3856, 28911), (18877, 13890), (3088, 29679), (20369, 12398), (2445, 29794), (2058, 30709), (2060, 30707), (2444, 29795), (2316, 29923), (2570, 30197), (18869, 13386), (18829, 13410), (18491, 13380), (18491, 14276), (18491, 14148), (18491, 13892), (2058, 30693), (2060, 30691), (2120, 30631), (2570, 30181), (2056, 30695), (10312, 22439), (10645, 21610), (10260, 22507)]
private def lf_8 : List (Nat × Nat) := [(10644, 21611), (10516, 21739), (10772, 21739), (10256, 22511), (27029, 5226), (10324, 22443), (10262, 20584), (10270, 20576), (10708, 21547), (10580, 21675), (10836, 21675), (10262, 21608), (10320, 22447), (18495, 12352), (10264, 22499), (11346, 21421), (11288, 21475), (11284, 21483), (18877, 12354), (18877, 12866), (10322, 21421)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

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

private def g_s1 : Graph := extend g_0 4 1

private def g_s2 : Graph := extend g_s1 9 4

private def g_s3 : Graph := extend g_s2 2 4

private def g_s4 : Graph := extend g_s3 11 12

private def g_s5 : Graph := extend g_s4 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 6 (extend g_s5 6 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19499) (b := 12372) sub' (by decide)
  · exact good_sound (a := 2070) (b := 28776) sub' (by decide)
  · exact good_sound (a := 18479) (b := 12368) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18479) (b := 13264) sub' (by decide)
  · exact good_sound (a := 18479) (b := 13136) sub' (by decide)
  · exact good_sound (a := 18479) (b := 12880) sub' (by decide)
  · exact good_sound (a := 2070) (b := 29800) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_0
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)

private def g_s6 : Graph := extend g_s4 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 22 (extend g_s6 6 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19499) (b := 12372) sub' (by decide)
  · exact good_sound (a := 2070) (b := 28776) sub' (by decide)
  · exact good_sound (a := 18479) (b := 12368) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18479) (b := 13264) sub' (by decide)
  · exact good_sound (a := 18479) (b := 13136) sub' (by decide)
  · exact good_sound (a := 18479) (b := 12880) sub' (by decide)
  · exact good_sound (a := 2070) (b := 29800) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_1
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2078) (b := 29153) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 18857) (b := 13398) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2078) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19881) (b := 12374) sub' (by decide)
  · exact good_sound (a := 18857) (b := 13398) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29153) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 29818) sub' (by decide)
  · exact good_sound (a := 2054) (b := 29681) sub' (by decide)
  · exact good_sound (a := 2052) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18853) (b := 13402) sub' (by decide)
  · exact good_sound (a := 2118) (b := 29617) sub' (by decide)
  · exact good_sound (a := 2436) (b := 29819) sub' (by decide)
  · exact good_sound (a := 2308) (b := 29947) sub' (by decide)
  · exact good_sound (a := 2564) (b := 29947) sub' (by decide)
  · exact good_sound (a := 3076) (b := 29681) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 10310) (b := 21425) sub' (by decide)
  · exact good_sound (a := 18821) (b := 13434) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 19385) (b := 13382) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 19385) (b := 13382) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 37 (extend g_s1 9 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2070) (b := 29673) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2070) (b := 30697) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_2
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2078) (b := 29665) sub' (by decide)

private def g_s7 : Graph := extend g_0 4 3

private def g_s8 : Graph := extend g_s7 2 4

private def g_s9 : Graph := extend g_s8 10 11

private def g_s10 : Graph := extend g_s9 11 12

private def g_s11 : Graph := extend g_s10 1 3

private def g_s12 : Graph := extend g_s11 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 44 (extend g_s12 6 3) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 48 (extend g_s13 8 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 63 (extend g_s13 8 4) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 18857) (b := 13398) sub' (by decide)
  · exact sound deg 6 63 _ sub' cert_5
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19881) (b := 12374) sub' (by decide)
  · exact good_sound (a := 18857) (b := 13398) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18475) (b := 12372) sub' (by decide)
  · exact sound deg 3 44 _ sub' cert_3
  · exact good_sound (a := 18475) (b := 12368) sub' (by decide)
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18475) (b := 13268) sub' (by decide)
  · exact good_sound (a := 18475) (b := 13140) sub' (by decide)
  · exact good_sound (a := 18475) (b := 12884) sub' (by decide)
  · exact good_sound (a := 18475) (b := 13396) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19369) (b := 13398) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20393) (b := 12374) sub' (by decide)
  · exact good_sound (a := 19369) (b := 13398) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)

private def g_s14 : Graph := extend g_s10 1 11

private def g_s15 : Graph := extend g_s14 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 80 (extend g_s15 6 3) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s15 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 84 (extend g_s16 8 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 99 (extend g_s16 8 4) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact sound deg 6 84 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 18857) (b := 13398) sub' (by decide)
  · exact sound deg 6 99 _ sub' cert_8
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19881) (b := 12374) sub' (by decide)
  · exact good_sound (a := 18857) (b := 13398) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29153) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18475) (b := 12372) sub' (by decide)
  · exact sound deg 3 80 _ sub' cert_6
  · exact good_sound (a := 18475) (b := 12368) sub' (by decide)
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18475) (b := 13268) sub' (by decide)
  · exact good_sound (a := 18475) (b := 13140) sub' (by decide)
  · exact good_sound (a := 18475) (b := 12884) sub' (by decide)
  · exact good_sound (a := 18475) (b := 13396) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2072) (b := 28768) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19369) (b := 13398) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20393) (b := 12374) sub' (by decide)
  · exact good_sound (a := 19369) (b := 13398) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29665) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 18861) (b := 12370) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 29818) sub' (by decide)
  · exact good_sound (a := 3074) (b := 29693) sub' (by decide)
  · exact good_sound (a := 2052) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18853) (b := 13402) sub' (by decide)
  · exact good_sound (a := 3138) (b := 29629) sub' (by decide)
  · exact good_sound (a := 2436) (b := 29819) sub' (by decide)
  · exact good_sound (a := 2308) (b := 29947) sub' (by decide)
  · exact good_sound (a := 2564) (b := 29947) sub' (by decide)
  · exact good_sound (a := 3072) (b := 29695) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 11330) (b := 21437) sub' (by decide)
  · exact good_sound (a := 18821) (b := 13434) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18861) (b := 13394) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30691) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)

private def g_s17 : Graph := extend g_0 4 6

private def g_s18 : Graph := extend g_s17 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 116 (extend g_s18 2 4) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3162) (b := 29605) sub' (by decide)
  · exact good_sound (a := 19385) (b := 13382) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 116 _ sub' cert_9
  · exact good_sound (a := 3162) (b := 29605) sub' (by decide)
  · exact good_sound (a := 19385) (b := 13382) sub' (by decide)
  · exact good_sound (a := 3162) (b := 29605) sub' (by decide)
  · exact good_sound (a := 3162) (b := 29605) sub' (by decide)
  · exact good_sound (a := 3162) (b := 29605) sub' (by decide)
  · exact good_sound (a := 19385) (b := 13382) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19385) (b := 13382) sub' (by decide)
  · exact good_sound (a := 19385) (b := 13382) sub' (by decide)
  · exact good_sound (a := 3162) (b := 29605) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 135 (extend g_s17 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 138 (extend g_s17 9 11) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2142) (b := 29601) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 29609) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 2142) (b := 29601) sub' (by decide)
  · exact sound deg 3 135 _ sub' cert_10
  · exact good_sound (a := 2142) (b := 29601) sub' (by decide)
  · exact good_sound (a := 2142) (b := 29601) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2134) (b := 30633) sub' (by decide)
  · exact sound deg 2 138 _ sub' cert_11
  · exact good_sound (a := 2142) (b := 29601) sub' (by decide)
  · exact good_sound (a := 2142) (b := 29601) sub' (by decide)
  · exact good_sound (a := 2142) (b := 29601) sub' (by decide)

private def g_s19 : Graph := extend g_0 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 140 (extend g_s19 1 11) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3092) (b := 29675) sub' (by decide)
  · exact good_sound (a := 18861) (b := 12370) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 140 _ sub' cert_12
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29667) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 149 (extend g_0 4 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2453) (b := 29802) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2068) (b := 30699) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_17 deg sub'
  · exact good_sound (a := 2452) (b := 29803) sub' (by decide)
  · exact good_sound (a := 2324) (b := 29931) sub' (by decide)
  · exact good_sound (a := 2580) (b := 29931) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 2064) (b := 30703) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 149 _ sub' cert_13
  · exact good_sound (a := 18837) (b := 13418) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29783

theorem PEqualNP.Outside.L_lib_29783 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29783.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
