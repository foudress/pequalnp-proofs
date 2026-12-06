import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29761

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 14 ∧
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
  a.testBit 13 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [140, 1, 0, 0, 0, 141, 135, 140, 140, 142, 143, 144, 145, 140, 136]), (14, [0, 0, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 2, 0]), (8, [157, 3, 0, 158, 159, 160, 161, 157, 0, 0, 162, 163, 164, 157, 93]), (9, [165, 0, 0, 166, 167, 168, 169, 165, 165, 0, 170, 171, 172, 165, 4]), (7, [173, 0, 5, 174, 175, 176, 177, 0, 0, 54, 178, 179, 180, 173, 79]), (13, [0, 181, 181, 182, 183, 184, 0, 6, 185, 186, 187, 188, 189, 0, 7]), (0, [0, 0, 190, 191, 192, 193, 194, 0, 195, 196, 197, 198, 199, 200, 201]), (6, [0, 202, 202, 203, 204, 205, 0, 8, 20, 43, 206, 207, 208, 209, 0]), (0, [0, 0, 9, 191, 192, 193, 194, 0, 210, 211, 197, 198, 212, 213, 214]), (12, [215, 216, 10, 216, 15, 216, 0, 217, 218, 219, 216, 216, 0, 0, 216]), (11, [220, 221, 11, 221, 0, 0, 222, 223, 224, 225, 221, 0, 14, 226, 221]), (1, [227, 0, 0, 0, 228, 229, 230, 231, 232, 233, 12, 13, 234, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 240, 241, 242, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 249, 250, 251, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (11, [220, 221, 16, 221, 0, 0, 222, 223, 224, 225, 221, 0, 19, 226, 221]), (1, [227, 0, 0, 0, 228, 228, 230, 231, 232, 233, 17, 18, 228, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 259, 241, 242, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 260, 250, 251, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (0, [0, 0, 21, 191, 192, 193, 194, 0, 32, 261, 197, 198, 262, 263, 264]), (12, [265, 216, 22, 216, 27, 216, 0, 217, 218, 219, 216, 216, 0, 0, 216]), (11, [266, 221, 23, 221, 0, 0, 267, 223, 224, 225, 221, 0, 26, 268, 221]), (1, [269, 0, 0, 0, 270, 271, 272, 231, 232, 233, 24, 25, 273, 274, 236]), (3, [275, 238, 275, 0, 0, 276, 277, 278, 279, 280, 0, 281, 282, 275, 238]), (10, [283, 247, 283, 283, 0, 284, 285, 286, 287, 288, 0, 0, 289, 283, 247]), (5, [290, 255, 290, 255, 290, 0, 0, 256, 257, 258, 255, 255, 0, 290, 255]), (11, [266, 221, 28, 221, 0, 0, 267, 223, 224, 225, 221, 0, 31, 268, 221]), (1, [269, 0, 0, 0, 270, 270, 272, 231, 232, 233, 29, 30, 270, 274, 236]), (3, [275, 238, 275, 0, 0, 276, 259, 278, 279, 280, 0, 281, 282, 275, 238]), (10, [283, 247, 283, 283, 0, 284, 260, 286, 287, 288, 0, 0, 289, 283, 247]), (5, [290, 255, 290, 255, 290, 0, 0, 256, 257, 258, 255, 255, 0, 290, 255])]
private def br_1 : List (Nat × List Nat) := [(12, [265, 291, 33, 291, 38, 291, 0, 292, 293, 294, 291, 291, 0, 0, 291]), (11, [266, 295, 34, 295, 0, 0, 296, 297, 298, 299, 295, 0, 37, 268, 295]), (1, [269, 0, 0, 0, 300, 301, 302, 303, 304, 305, 35, 36, 306, 274, 307]), (3, [278, 308, 278, 0, 0, 309, 310, 278, 311, 312, 0, 313, 314, 278, 308]), (10, [286, 315, 286, 286, 0, 316, 317, 286, 318, 319, 0, 0, 320, 286, 315]), (5, [321, 322, 321, 322, 321, 0, 0, 321, 323, 324, 322, 322, 0, 321, 322]), (11, [266, 295, 39, 295, 0, 0, 296, 297, 298, 299, 295, 0, 42, 268, 295]), (1, [269, 0, 0, 0, 300, 300, 302, 303, 304, 305, 40, 41, 300, 274, 307]), (3, [278, 308, 278, 0, 0, 309, 325, 278, 311, 312, 0, 313, 314, 278, 308]), (10, [286, 315, 286, 286, 0, 316, 326, 286, 318, 319, 0, 0, 320, 286, 315]), (5, [321, 322, 321, 322, 321, 0, 0, 321, 323, 324, 322, 322, 0, 321, 322]), (12, [327, 291, 44, 291, 49, 291, 0, 327, 293, 294, 291, 291, 0, 0, 291]), (11, [328, 295, 45, 295, 0, 0, 329, 328, 298, 299, 295, 0, 48, 330, 295]), (1, [331, 0, 0, 0, 332, 333, 334, 331, 304, 305, 46, 47, 335, 336, 307]), (3, [337, 308, 337, 0, 0, 338, 339, 337, 340, 341, 0, 342, 343, 337, 308]), (10, [344, 315, 344, 344, 0, 345, 346, 344, 347, 348, 0, 0, 349, 344, 315]), (5, [350, 322, 350, 322, 350, 0, 0, 350, 323, 324, 322, 322, 0, 350, 322]), (11, [328, 295, 50, 295, 0, 0, 329, 328, 298, 299, 295, 0, 53, 330, 295]), (1, [331, 0, 0, 0, 332, 332, 334, 331, 304, 305, 51, 52, 332, 336, 307]), (3, [337, 308, 337, 0, 0, 338, 325, 337, 340, 341, 0, 342, 343, 337, 308]), (10, [344, 315, 344, 344, 0, 345, 326, 344, 347, 348, 0, 0, 349, 344, 315]), (5, [350, 322, 350, 322, 350, 0, 0, 350, 323, 324, 322, 322, 0, 350, 322]), (6, [0, 202, 202, 203, 204, 205, 0, 55, 351, 68, 206, 207, 208, 209, 0]), (0, [0, 0, 56, 191, 192, 193, 194, 0, 210, 211, 197, 198, 212, 213, 214]), (13, [0, 181, 181, 182, 183, 184, 0, 190, 352, 186, 187, 188, 189, 0, 57]), (12, [353, 216, 58, 216, 63, 216, 0, 217, 218, 219, 216, 216, 0, 0, 216]), (11, [354, 221, 59, 221, 0, 0, 222, 223, 224, 225, 221, 0, 62, 226, 221]), (1, [355, 0, 0, 0, 228, 229, 230, 231, 232, 233, 60, 61, 234, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 240, 311, 356, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 249, 318, 357, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (11, [354, 221, 64, 221, 0, 0, 222, 223, 224, 225, 221, 0, 67, 226, 221])]
private def br_2 : List (Nat × List Nat) := [(1, [355, 0, 0, 0, 228, 228, 230, 231, 232, 233, 65, 66, 228, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 259, 311, 356, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 260, 318, 357, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (12, [327, 358, 69, 358, 74, 358, 0, 327, 359, 360, 358, 358, 0, 0, 358]), (11, [328, 361, 70, 361, 0, 0, 362, 328, 363, 364, 361, 0, 73, 330, 361]), (1, [331, 0, 0, 0, 365, 366, 367, 331, 368, 369, 71, 72, 370, 336, 371]), (3, [340, 372, 340, 0, 0, 373, 374, 340, 340, 375, 0, 376, 377, 340, 372]), (10, [347, 378, 347, 347, 0, 379, 380, 347, 347, 381, 0, 0, 382, 347, 378]), (5, [383, 384, 383, 384, 383, 0, 0, 383, 383, 385, 384, 384, 0, 383, 384]), (11, [328, 361, 75, 361, 0, 0, 362, 328, 363, 364, 361, 0, 78, 330, 361]), (1, [331, 0, 0, 0, 365, 365, 367, 331, 368, 369, 76, 77, 365, 336, 371]), (3, [340, 372, 340, 0, 0, 373, 386, 340, 340, 375, 0, 376, 377, 340, 372]), (10, [347, 378, 347, 347, 0, 379, 387, 347, 347, 381, 0, 0, 382, 347, 378]), (5, [383, 384, 383, 384, 383, 0, 0, 383, 383, 385, 384, 384, 0, 383, 384]), (6, [0, 202, 202, 203, 204, 205, 0, 80, 388, 389, 206, 207, 208, 209, 0]), (0, [0, 0, 81, 191, 192, 193, 194, 0, 210, 211, 197, 198, 212, 213, 214]), (13, [0, 181, 181, 182, 183, 184, 0, 190, 390, 391, 187, 188, 189, 0, 82]), (12, [353, 216, 83, 216, 88, 216, 0, 217, 218, 219, 216, 216, 0, 0, 216]), (11, [354, 221, 84, 221, 0, 0, 222, 223, 224, 225, 221, 0, 87, 226, 221]), (1, [355, 0, 0, 0, 228, 229, 230, 231, 232, 233, 85, 86, 234, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 240, 311, 242, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 249, 318, 251, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (11, [354, 221, 89, 221, 0, 0, 222, 223, 224, 225, 221, 0, 92, 226, 221]), (1, [355, 0, 0, 0, 228, 228, 230, 231, 232, 233, 90, 91, 228, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 259, 311, 242, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 260, 318, 251, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (6, [0, 392, 392, 203, 204, 205, 0, 94, 108, 393, 206, 207, 208, 209, 0]), (9, [165, 0, 0, 166, 167, 168, 169, 165, 165, 0, 170, 171, 172, 165, 95]), (0, [0, 0, 96, 191, 192, 193, 194, 0, 210, 211, 197, 198, 212, 213, 214])]
private def br_3 : List (Nat × List Nat) := [(13, [0, 181, 181, 182, 183, 184, 0, 190, 394, 395, 187, 188, 189, 0, 97]), (12, [353, 216, 98, 216, 103, 216, 0, 217, 218, 219, 216, 216, 0, 0, 216]), (11, [354, 221, 99, 221, 0, 0, 222, 223, 224, 225, 221, 0, 102, 226, 221]), (1, [355, 0, 0, 0, 228, 229, 230, 231, 232, 233, 100, 101, 234, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 240, 311, 242, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 249, 318, 251, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (11, [354, 221, 104, 221, 0, 0, 222, 223, 224, 225, 221, 0, 107, 226, 221]), (1, [355, 0, 0, 0, 228, 228, 230, 231, 232, 233, 105, 106, 228, 235, 236]), (3, [237, 238, 237, 0, 0, 239, 259, 311, 242, 243, 0, 244, 245, 237, 238]), (10, [246, 247, 246, 246, 0, 248, 260, 318, 251, 252, 0, 0, 253, 246, 247]), (5, [254, 255, 254, 255, 254, 0, 0, 256, 257, 258, 255, 255, 0, 254, 255]), (9, [165, 0, 0, 166, 167, 168, 169, 165, 165, 0, 170, 171, 172, 165, 109]), (7, [396, 0, 110, 174, 175, 176, 177, 0, 0, 351, 178, 179, 397, 396, 388]), (0, [0, 0, 111, 191, 192, 193, 194, 0, 123, 261, 197, 198, 262, 263, 264]), (13, [0, 181, 181, 182, 183, 184, 0, 398, 399, 395, 187, 188, 189, 0, 112]), (12, [265, 216, 113, 216, 118, 216, 0, 217, 218, 219, 216, 216, 0, 0, 216]), (11, [266, 221, 114, 221, 0, 0, 267, 223, 224, 225, 221, 0, 117, 400, 221]), (1, [269, 0, 0, 0, 270, 271, 272, 231, 232, 233, 115, 116, 273, 401, 236]), (3, [275, 238, 275, 0, 0, 276, 277, 278, 279, 280, 0, 281, 282, 275, 238]), (10, [283, 247, 283, 283, 0, 284, 285, 286, 287, 288, 0, 0, 289, 283, 247]), (5, [290, 255, 290, 255, 290, 0, 0, 256, 257, 258, 255, 255, 0, 290, 255]), (11, [266, 221, 119, 221, 0, 0, 267, 223, 224, 225, 221, 0, 122, 400, 221]), (1, [269, 0, 0, 0, 270, 270, 272, 231, 232, 233, 120, 121, 270, 401, 236]), (3, [275, 238, 275, 0, 0, 276, 259, 278, 279, 280, 0, 281, 282, 275, 238]), (10, [283, 247, 283, 283, 0, 284, 260, 286, 287, 288, 0, 0, 289, 283, 247]), (5, [290, 255, 290, 255, 290, 0, 0, 256, 257, 258, 255, 255, 0, 290, 255]), (13, [0, 181, 181, 182, 183, 184, 0, 195, 399, 395, 187, 188, 189, 0, 124]), (12, [265, 291, 125, 291, 130, 291, 0, 292, 293, 294, 291, 291, 0, 0, 291]), (11, [266, 295, 126, 295, 0, 0, 296, 297, 298, 299, 295, 0, 129, 400, 295]), (1, [269, 0, 0, 0, 300, 301, 302, 303, 304, 305, 127, 128, 306, 401, 307]), (3, [278, 308, 278, 0, 0, 309, 310, 278, 311, 312, 0, 313, 314, 278, 308])]
private def br_4 : List (Nat × List Nat) := [(10, [286, 315, 286, 286, 0, 316, 317, 286, 318, 319, 0, 0, 320, 286, 315]), (5, [321, 322, 321, 322, 321, 0, 0, 321, 323, 324, 322, 322, 0, 321, 322]), (11, [266, 295, 131, 295, 0, 0, 296, 297, 298, 299, 295, 0, 134, 400, 295]), (1, [269, 0, 0, 0, 300, 300, 302, 303, 304, 305, 132, 133, 300, 401, 307]), (3, [278, 308, 278, 0, 0, 309, 325, 278, 311, 312, 0, 313, 314, 278, 308]), (10, [286, 315, 286, 286, 0, 316, 326, 286, 318, 319, 0, 0, 320, 286, 315]), (5, [321, 322, 321, 322, 321, 0, 0, 321, 323, 324, 322, 322, 0, 321, 322]), (4, [402, 403, 402, 403, 0, 0, 0, 402, 402, 404, 403, 403, 405, 402, 403]), (9, [165, 0, 0, 166, 167, 168, 169, 165, 165, 0, 170, 171, 172, 165, 137]), (6, [0, 406, 407, 203, 204, 205, 0, 138, 139, 408, 206, 207, 208, 209, 0]), (0, [0, 0, 409, 191, 192, 193, 194, 0, 410, 411, 197, 198, 212, 213, 412]), (7, [396, 0, 413, 174, 175, 176, 177, 0, 0, 414, 178, 179, 397, 396, 415])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(8581, 23674), (12709, 19546), (9093, 23674), (15781, 16474), (14757, 17498), (12677, 19578), (15403, 16468), (8199, 23672), (8199, 20592), (8199, 20576), (8199, 16448), (15403, 17364), (15403, 17236), (15403, 16980), (8199, 23664), (8199, 22640), (8199, 20544), (8577, 23678), (8665, 16390), (8657, 16390), (8673, 16390), (8641, 16390), (9681, 16390), (10705, 16390), (12673, 19582), (9089, 23678), (9177, 16390), (9169, 16390), (9185, 16390), (9153, 16390), (10193, 16390), (11217, 16390)]
private def lf_1 : List (Nat × Nat) := [(13185, 19582), (8321, 23678), (8409, 16390), (8401, 16390), (8417, 16390), (8385, 16390), (9425, 16390), (10449, 16390), (12417, 19582), (8198, 17281), (12344, 17287), (12336, 17287), (12320, 20447), (15658, 16597), (15914, 16853), (13360, 17287), (14384, 17287), (12288, 20479), (15530, 16469), (8281, 16390), (8273, 16390), (8289, 16390), (8257, 16390), (8326, 17153), (8326, 16897), (9297, 16390), (10321, 16390), (12289, 19582), (8193, 23678), (8326, 16385), (8262, 17281), (8280, 17287)]
private def lf_2 : List (Nat × Nat) := [(8272, 17287), (8288, 17287), (9296, 17287), (10320, 17287), (12352, 17287), (8256, 17287), (8390, 17153), (8390, 16897), (12289, 20478), (8193, 24574), (8390, 16385), (8404, 23595), (8277, 23594), (8277, 24490), (8277, 24362), (8277, 24106), (8404, 19467), (8277, 19466), (12341, 20426), (8277, 20362), (8277, 20234), (8277, 19978), (11466, 20533), (8404, 16387), (11277, 21490), (11277, 21474), (12349, 17346), (8285, 17282), (8285, 17154), (8285, 16898), (11277, 21442), (8386, 23613)]
private def lf_3 : List (Nat × Nat) := [(8285, 16386), (8205, 24562), (8277, 16394), (12333, 20434), (12341, 17354), (8333, 23666), (8461, 23794), (8717, 24050), (10253, 22514), (12301, 20466), (9229, 23538), (8277, 17418), (13357, 19410), (12341, 18378), (9357, 22642), (9485, 22770), (9741, 23026), (13325, 19442), (8245, 24522), (8277, 19498), (8277, 20394), (8277, 20266), (8277, 20010), (8269, 23602), (9293, 22578), (8518, 16897), (12289, 20350), (8193, 24446), (8518, 16385), (8532, 23723), (8532, 19595), (12341, 20298)]
private def lf_4 : List (Nat × Nat) := [(11594, 20661), (8532, 16515), (11277, 21362), (11277, 21346), (12349, 17218), (11277, 21314), (8514, 23741), (8205, 24434), (12333, 20306), (12341, 17226), (8333, 24434), (8461, 23666), (8717, 23922), (10253, 22386), (12301, 20338), (9229, 23410), (13357, 19282), (12341, 18250), (9357, 23410), (9485, 22642), (9741, 22898), (13325, 19314), (8245, 24394), (8405, 23594), (8533, 23722), (8405, 24362), (8405, 24106), (8405, 19466), (12469, 20298), (8533, 19594), (8405, 20234), (8405, 19978)]
private def lf_5 : List (Nat × Nat) := [(11405, 21362), (11405, 21346), (12477, 17218), (8541, 16514), (8413, 17154), (8413, 16898), (11405, 21314), (8413, 16386), (8405, 16394), (12461, 20306), (12469, 17226), (8589, 23666), (8845, 23922), (10381, 22386), (12429, 20338), (8405, 17418), (13485, 19282), (12469, 18250), (9613, 22642), (9869, 22898), (13453, 19314), (8373, 24394), (8405, 19498), (8405, 20266), (8405, 20010), (8397, 23602), (9421, 22578), (8788, 23979), (8788, 19851), (12469, 20042), (11850, 20917), (8788, 16771)]
private def lf_6 : List (Nat × Nat) := [(11405, 21106), (11405, 21090), (12477, 16962), (11405, 21058), (8770, 23997), (8333, 24178), (12461, 20050), (12469, 16970), (8589, 24178), (8845, 23666), (10381, 22130), (12429, 20082), (9357, 23154), (13485, 19026), (12469, 17994), (9613, 23154), (9869, 22642), (13453, 19058), (8373, 24138), (8518, 17025), (8454, 17025), (8660, 23595), (8660, 19467), (8660, 16387), (8461, 24306), (9485, 23282), (8661, 23594), (8917, 23850), (8661, 24106), (8661, 19466), (12725, 20042), (8917, 19722)]
private def lf_7 : List (Nat × Nat) := [(8661, 19978), (11661, 21106), (11661, 21090), (12733, 16962), (8925, 16642), (8669, 16898), (11661, 21058), (8669, 16386), (8661, 16394), (12717, 20050), (12725, 16970), (9101, 23666), (10637, 22130), (12685, 20082), (8661, 17418), (13741, 19026), (12725, 17994), (10125, 22642), (13709, 19058), (8629, 24138), (8661, 19498), (8661, 20010), (8653, 23602), (9677, 22578), (8518, 16513), (8774, 16513), (8454, 16513), (8710, 16513), (8262, 16769), (8774, 16769), (16170, 16469), (8710, 16769)]
private def lf_8 : List (Nat × Nat) := [(8321, 24446), (12417, 20350), (15530, 17237), (16170, 16597), (12106, 20661), (9026, 23741), (8597, 23658), (8645, 19482), (8645, 19994), (12693, 19562), (8278, 17281), (8276, 17281), (8794, 16773), (8410, 16389), (8406, 17153), (8406, 16897), (8406, 16385), (9050, 16517), (8532, 17025), (8532, 16513)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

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

private def g_s2 : Graph := extend g_s1 14 13

private def g_s3 : Graph := extend g_s2 8 1

private def g_s4 : Graph := extend g_s3 9 14

private def g_s5 : Graph := extend g_s4 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 6 (extend g_s5 13 7) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 13 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 8 (extend g_s6 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 20 (extend g_s6 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 43 (extend g_s6 6 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8262) (b := 17281) sub' (by decide)
  · exact good_sound (a := 8262) (b := 17281) sub' (by decide)
  · exact good_sound (a := 8280) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8272) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8288) (b := 17287) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 8 _ sub' cert_1
  · exact sound deg 6 20 _ sub' cert_2
  · exact sound deg 5 43 _ sub' cert_3
  · exact good_sound (a := 9296) (b := 17287) sub' (by decide)
  · exact good_sound (a := 10320) (b := 17287) sub' (by decide)
  · exact good_sound (a := 12352) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8256) (b := 17287) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 17281) sub' (by decide)
  · exact good_sound (a := 8198) (b := 17281) sub' (by decide)
  · exact good_sound (a := 12344) (b := 17287) sub' (by decide)
  · exact good_sound (a := 12336) (b := 17287) sub' (by decide)
  · exact good_sound (a := 12320) (b := 20447) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 6 _ sub' cert_0
  · exact good_sound (a := 15658) (b := 16597) sub' (by decide)
  · exact good_sound (a := 15914) (b := 16853) sub' (by decide)
  · exact good_sound (a := 13360) (b := 17287) sub' (by decide)
  · exact good_sound (a := 14384) (b := 17287) sub' (by decide)
  · exact good_sound (a := 12288) (b := 20479) sub' (by decide)
  · exact absurd rfl hne
  · exact node_6 deg sub'

private def g_s7 : Graph := extend g_s4 7 9

private def g_s8 : Graph := extend g_s7 6 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 56 (extend g_s8 0 2) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 56 _ sub' cert_4
  · exact good_sound (a := 8281) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8273) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8289) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8257) (b := 16390) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8390) (b := 17153) sub' (by decide)
  · exact good_sound (a := 8390) (b := 16897) sub' (by decide)
  · exact good_sound (a := 9297) (b := 16390) sub' (by decide)
  · exact good_sound (a := 10321) (b := 16390) sub' (by decide)
  · exact good_sound (a := 12289) (b := 20478) sub' (by decide)
  · exact good_sound (a := 8193) (b := 24574) sub' (by decide)
  · exact good_sound (a := 8390) (b := 16385) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 68 (extend g_s7 6 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8262) (b := 17281) sub' (by decide)
  · exact good_sound (a := 8262) (b := 17281) sub' (by decide)
  · exact good_sound (a := 8280) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8272) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8288) (b := 17287) sub' (by decide)
  · exact absurd rfl hne
  · exact node_8 deg sub'
  · exact good_sound (a := 8518) (b := 17025) sub' (by decide)
  · exact sound deg 5 68 _ sub' cert_5
  · exact good_sound (a := 9296) (b := 17287) sub' (by decide)
  · exact good_sound (a := 10320) (b := 17287) sub' (by decide)
  · exact good_sound (a := 12352) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8256) (b := 17287) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s9 : Graph := extend g_s4 7 14

private def g_s10 : Graph := extend g_s9 6 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 81 (extend g_s10 0 2) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 81 _ sub' cert_6
  · exact good_sound (a := 8281) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8273) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8289) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8257) (b := 16390) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8390) (b := 17153) sub' (by decide)
  · exact good_sound (a := 8390) (b := 16897) sub' (by decide)
  · exact good_sound (a := 9297) (b := 16390) sub' (by decide)
  · exact good_sound (a := 10321) (b := 16390) sub' (by decide)
  · exact good_sound (a := 12289) (b := 20478) sub' (by decide)
  · exact good_sound (a := 8193) (b := 24574) sub' (by decide)
  · exact good_sound (a := 8390) (b := 16385) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8262) (b := 17281) sub' (by decide)
  · exact good_sound (a := 8262) (b := 17281) sub' (by decide)
  · exact good_sound (a := 8280) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8272) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8288) (b := 17287) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 8518) (b := 16513) sub' (by decide)
  · exact good_sound (a := 8774) (b := 16513) sub' (by decide)
  · exact good_sound (a := 9296) (b := 17287) sub' (by decide)
  · exact good_sound (a := 10320) (b := 17287) sub' (by decide)
  · exact good_sound (a := 12352) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8256) (b := 17287) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8321) (b := 23678) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 8409) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8401) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8417) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8385) (b := 16390) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 9425) (b := 16390) sub' (by decide)
  · exact good_sound (a := 10449) (b := 16390) sub' (by decide)
  · exact good_sound (a := 12417) (b := 19582) sub' (by decide)
  · exact good_sound (a := 8321) (b := 23678) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9177) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9169) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9185) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9153) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10193) (b := 16390) sub' (by decide)
  · exact good_sound (a := 11217) (b := 16390) sub' (by decide)
  · exact good_sound (a := 13185) (b := 19582) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact node_4 deg sub'

private def g_s11 : Graph := extend g_s2 8 14

private def g_s12 : Graph := extend g_s11 6 7

private def g_s13 : Graph := extend g_s12 9 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 96 (extend g_s13 0 2) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 96 _ sub' cert_7
  · exact good_sound (a := 8281) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8273) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8289) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8257) (b := 16390) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8390) (b := 17153) sub' (by decide)
  · exact good_sound (a := 8390) (b := 16897) sub' (by decide)
  · exact good_sound (a := 9297) (b := 16390) sub' (by decide)
  · exact good_sound (a := 10321) (b := 16390) sub' (by decide)
  · exact good_sound (a := 12289) (b := 20478) sub' (by decide)
  · exact good_sound (a := 8193) (b := 24574) sub' (by decide)
  · exact good_sound (a := 8390) (b := 16385) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9177) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9169) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9185) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9153) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10193) (b := 16390) sub' (by decide)
  · exact good_sound (a := 11217) (b := 16390) sub' (by decide)
  · exact good_sound (a := 13185) (b := 19582) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact node_13 deg sub'

private def g_s14 : Graph := extend g_s11 6 8

private def g_s15 : Graph := extend g_s14 9 14

private def g_s16 : Graph := extend g_s15 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 111 (extend g_s16 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 123 (extend g_s16 0 8) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 111 _ sub' cert_8
  · exact good_sound (a := 8281) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8273) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8289) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8257) (b := 16390) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 123 _ sub' cert_9
  · exact good_sound (a := 8518) (b := 16897) sub' (by decide)
  · exact good_sound (a := 9297) (b := 16390) sub' (by decide)
  · exact good_sound (a := 10321) (b := 16390) sub' (by decide)
  · exact good_sound (a := 12289) (b := 20350) sub' (by decide)
  · exact good_sound (a := 8193) (b := 24446) sub' (by decide)
  · exact good_sound (a := 8518) (b := 16385) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8321) (b := 24446) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 8409) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8401) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8417) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8385) (b := 16390) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8518) (b := 17025) sub' (by decide)
  · exact good_sound (a := 9425) (b := 16390) sub' (by decide)
  · exact good_sound (a := 10449) (b := 16390) sub' (by decide)
  · exact good_sound (a := 12417) (b := 20350) sub' (by decide)
  · exact good_sound (a := 8321) (b := 24446) sub' (by decide)
  · exact good_sound (a := 8518) (b := 16513) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9177) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9169) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9185) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9153) (b := 16390) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10193) (b := 16390) sub' (by decide)
  · exact good_sound (a := 11217) (b := 16390) sub' (by decide)
  · exact good_sound (a := 13185) (b := 19582) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact node_15 deg sub'

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8262) (b := 16769) sub' (by decide)
  · exact good_sound (a := 8262) (b := 16769) sub' (by decide)
  · exact good_sound (a := 8280) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8272) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8288) (b := 17287) sub' (by decide)
  · exact absurd rfl hne
  · exact node_12 deg sub'
  · exact node_14 deg sub'
  · exact good_sound (a := 8774) (b := 16769) sub' (by decide)
  · exact good_sound (a := 9296) (b := 17287) sub' (by decide)
  · exact good_sound (a := 10320) (b := 17287) sub' (by decide)
  · exact good_sound (a := 12352) (b := 17287) sub' (by decide)
  · exact good_sound (a := 8256) (b := 17287) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8577) (b := 23678) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 8665) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8657) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8673) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8641) (b := 16390) sub' (by decide)
  · exact good_sound (a := 8577) (b := 23678) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 9681) (b := 16390) sub' (by decide)
  · exact good_sound (a := 10705) (b := 16390) sub' (by decide)
  · exact good_sound (a := 12673) (b := 19582) sub' (by decide)
  · exact good_sound (a := 8577) (b := 23678) sub' (by decide)
  · exact node_11 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15403) (b := 16468) sub' (by decide)
  · exact good_sound (a := 8199) (b := 23672) sub' (by decide)
  · exact good_sound (a := 8199) (b := 20592) sub' (by decide)
  · exact good_sound (a := 8199) (b := 20576) sub' (by decide)
  · exact good_sound (a := 8199) (b := 16448) sub' (by decide)
  · exact good_sound (a := 15403) (b := 17364) sub' (by decide)
  · exact good_sound (a := 15403) (b := 17236) sub' (by decide)
  · exact good_sound (a := 15403) (b := 16980) sub' (by decide)
  · exact good_sound (a := 8199) (b := 23664) sub' (by decide)
  · exact good_sound (a := 8199) (b := 22640) sub' (by decide)
  · exact good_sound (a := 8199) (b := 20544) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 135 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 136 (extend g_0 2 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8581) (b := 23674) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12709) (b := 19546) sub' (by decide)
  · exact sound deg 2 135 _ sub' cert_10
  · exact good_sound (a := 8581) (b := 23674) sub' (by decide)
  · exact good_sound (a := 8581) (b := 23674) sub' (by decide)
  · exact good_sound (a := 9093) (b := 23674) sub' (by decide)
  · exact good_sound (a := 15781) (b := 16474) sub' (by decide)
  · exact good_sound (a := 14757) (b := 17498) sub' (by decide)
  · exact good_sound (a := 12677) (b := 19578) sub' (by decide)
  · exact good_sound (a := 8581) (b := 23674) sub' (by decide)
  · exact sound deg 4 136 _ sub' cert_11

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29761

theorem PEqualNP.Outside.L_lib_29761 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29761.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
