import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29881

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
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
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 167, 75, 167, 0, 0, 167, 168, 169, 170, 171, 172, 0, 173, 137, 167]), (3, [2, 174, 19, 0, 0, 28, 174, 175, 176, 177, 178, 179, 0, 180, 46, 174]), (13, [181, 3, 182, 6, 183, 0, 0, 184, 185, 186, 187, 188, 189, 0, 190, 8]), (9, [191, 0, 0, 192, 4, 193, 191, 191, 191, 0, 194, 195, 196, 5, 197, 191]), (11, [198, 199, 199, 0, 0, 200, 199, 201, 202, 198, 199, 0, 203, 204, 205, 199]), (14, [0, 206, 207, 208, 209, 209, 0, 210, 211, 212, 213, 214, 215, 216, 0, 217]), (11, [218, 218, 218, 0, 0, 219, 218, 218, 218, 218, 218, 0, 220, 7, 221, 218]), (14, [0, 222, 223, 224, 209, 209, 0, 225, 226, 227, 213, 228, 215, 216, 0, 229]), (6, [0, 230, 9, 231, 10, 232, 0, 233, 234, 235, 236, 237, 238, 239, 240, 0]), (9, [241, 0, 0, 242, 241, 243, 244, 241, 245, 0, 246, 247, 248, 241, 249, 241]), (1, [11, 0, 0, 0, 250, 15, 251, 252, 253, 254, 255, 256, 257, 258, 17, 251]), (14, [0, 12, 223, 259, 260, 260, 0, 261, 262, 263, 264, 228, 265, 216, 0, 14]), (9, [266, 0, 0, 267, 13, 243, 266, 266, 266, 0, 268, 269, 270, 206, 271, 266]), (11, [272, 199, 199, 0, 0, 273, 199, 201, 202, 272, 199, 0, 274, 204, 275, 199]), (15, [0, 0, 276, 277, 278, 278, 279, 280, 281, 282, 283, 284, 285, 286, 278, 0]), (14, [0, 287, 223, 16, 260, 260, 0, 288, 289, 290, 264, 228, 265, 216, 0, 291]), (11, [292, 292, 292, 0, 0, 273, 292, 292, 292, 292, 292, 0, 293, 224, 275, 292]), (14, [0, 287, 223, 18, 260, 260, 0, 288, 289, 290, 264, 228, 265, 216, 0, 291]), (11, [292, 292, 292, 0, 0, 273, 292, 292, 292, 292, 292, 0, 293, 224, 275, 292]), (9, [294, 0, 0, 20, 294, 294, 22, 294, 295, 0, 296, 297, 298, 299, 294, 23]), (13, [181, 192, 182, 21, 183, 0, 0, 300, 301, 186, 187, 188, 189, 0, 190, 242]), (11, [218, 302, 302, 0, 0, 219, 302, 303, 304, 218, 302, 0, 220, 305, 221, 302]), (13, [181, 191, 182, 306, 183, 0, 0, 307, 308, 186, 187, 188, 189, 0, 190, 244]), (13, [181, 191, 182, 306, 183, 0, 0, 307, 308, 186, 187, 188, 189, 0, 190, 24]), (6, [0, 309, 310, 310, 25, 311, 0, 312, 313, 235, 310, 310, 314, 239, 315, 0]), (14, [0, 266, 223, 316, 260, 260, 0, 317, 318, 263, 264, 228, 265, 216, 0, 26]), (1, [27, 0, 0, 0, 291, 291, 251, 252, 253, 254, 319, 320, 321, 258, 291, 251]), (15, [0, 0, 322, 322, 278, 278, 279, 323, 324, 325, 322, 322, 285, 286, 278, 0]), (13, [181, 29, 182, 32, 183, 0, 0, 184, 185, 186, 187, 188, 326, 0, 190, 34]), (9, [191, 0, 0, 192, 30, 193, 191, 191, 191, 0, 194, 195, 196, 31, 197, 191]), (11, [198, 199, 199, 0, 0, 200, 199, 201, 202, 198, 199, 0, 203, 204, 205, 199]), (14, [0, 206, 207, 208, 209, 209, 0, 210, 211, 212, 213, 214, 327, 216, 0, 217])]
private def br_1 : List (Nat × List Nat) := [(11, [218, 218, 218, 0, 0, 219, 218, 218, 218, 218, 218, 0, 220, 33, 221, 218]), (14, [0, 222, 223, 224, 209, 209, 0, 225, 226, 227, 213, 228, 328, 216, 0, 229]), (6, [0, 230, 35, 231, 36, 232, 0, 233, 234, 235, 236, 237, 238, 239, 240, 0]), (9, [241, 0, 0, 242, 241, 243, 244, 241, 245, 0, 246, 247, 329, 241, 249, 241]), (1, [37, 0, 0, 0, 250, 41, 251, 252, 253, 254, 255, 256, 330, 258, 44, 251]), (14, [0, 38, 223, 259, 260, 260, 0, 261, 262, 263, 264, 228, 331, 216, 0, 40]), (9, [266, 0, 0, 267, 39, 243, 266, 266, 266, 0, 268, 269, 270, 206, 271, 266]), (11, [272, 199, 199, 0, 0, 273, 199, 201, 202, 272, 199, 0, 274, 204, 275, 199]), (15, [0, 0, 276, 277, 278, 278, 279, 280, 281, 282, 283, 284, 332, 286, 278, 0]), (14, [0, 287, 223, 42, 260, 260, 0, 288, 289, 290, 264, 228, 43, 216, 0, 291]), (11, [292, 292, 292, 0, 0, 273, 292, 292, 292, 292, 292, 0, 293, 224, 275, 292]), (11, [333, 333, 333, 0, 0, 334, 333, 333, 333, 333, 333, 0, 334, 328, 334, 333]), (14, [0, 287, 223, 45, 260, 260, 0, 288, 289, 290, 264, 228, 335, 216, 0, 291]), (11, [292, 292, 292, 0, 0, 273, 292, 292, 292, 292, 292, 0, 293, 224, 275, 292]), (13, [181, 47, 182, 50, 183, 0, 0, 184, 185, 186, 187, 188, 336, 0, 190, 52]), (9, [191, 0, 0, 192, 48, 193, 191, 191, 191, 0, 194, 195, 196, 49, 197, 191]), (11, [198, 199, 199, 0, 0, 200, 199, 201, 202, 198, 199, 0, 203, 204, 205, 199]), (5, [337, 338, 339, 340, 341, 0, 0, 342, 343, 344, 345, 346, 347, 348, 0, 349]), (11, [218, 218, 218, 0, 0, 219, 218, 218, 218, 218, 218, 0, 220, 51, 221, 218]), (5, [337, 350, 351, 352, 341, 0, 0, 353, 354, 355, 345, 356, 347, 348, 0, 357]), (6, [0, 230, 53, 231, 54, 232, 0, 233, 234, 235, 236, 237, 238, 239, 240, 0]), (9, [241, 0, 0, 242, 241, 243, 244, 241, 245, 0, 246, 247, 358, 241, 249, 241]), (1, [55, 0, 0, 0, 250, 62, 251, 252, 253, 254, 255, 256, 359, 258, 64, 251]), (5, [337, 56, 351, 360, 361, 0, 0, 362, 363, 364, 365, 356, 366, 348, 0, 58]), (9, [367, 0, 0, 368, 57, 243, 367, 367, 367, 0, 369, 370, 371, 338, 372, 367]), (11, [373, 199, 373, 0, 0, 273, 373, 373, 373, 373, 373, 0, 374, 350, 375, 373]), (15, [0, 0, 376, 377, 378, 378, 279, 379, 380, 381, 382, 383, 384, 286, 59, 0]), (14, [0, 60, 223, 259, 260, 260, 0, 261, 262, 263, 264, 228, 331, 216, 0, 278]), (9, [266, 0, 0, 267, 61, 243, 266, 266, 266, 0, 268, 269, 270, 206, 385, 266]), (11, [272, 199, 199, 0, 0, 273, 199, 201, 202, 272, 199, 0, 274, 204, 386, 199]), (5, [337, 387, 351, 63, 361, 0, 0, 388, 389, 390, 365, 356, 366, 348, 0, 391]), (11, [392, 392, 392, 0, 0, 273, 392, 392, 392, 392, 392, 0, 393, 352, 394, 392])]
private def br_2 : List (Nat × List Nat) := [(5, [337, 65, 351, 395, 361, 0, 0, 362, 363, 364, 365, 356, 366, 348, 0, 67]), (9, [367, 0, 0, 368, 66, 243, 367, 367, 367, 0, 369, 370, 371, 338, 372, 367]), (11, [373, 199, 373, 0, 0, 273, 373, 373, 373, 373, 373, 0, 374, 350, 375, 373]), (15, [0, 0, 376, 396, 378, 378, 279, 379, 380, 381, 382, 383, 384, 286, 68, 0]), (4, [397, 398, 399, 400, 0, 0, 69, 401, 402, 403, 404, 405, 406, 0, 407, 72]), (9, [408, 0, 0, 409, 70, 243, 408, 408, 408, 0, 410, 411, 412, 349, 385, 71]), (11, [413, 199, 199, 0, 0, 273, 199, 201, 202, 413, 199, 0, 414, 204, 386, 199]), (14, [0, 287, 223, 316, 260, 260, 0, 288, 289, 290, 264, 228, 415, 216, 0, 278]), (9, [408, 0, 0, 409, 73, 243, 408, 408, 408, 0, 410, 411, 412, 349, 385, 74]), (11, [413, 199, 199, 0, 0, 273, 199, 201, 202, 413, 199, 0, 414, 204, 386, 199]), (14, [0, 287, 223, 316, 260, 260, 0, 288, 289, 290, 264, 228, 415, 216, 0, 278]), (3, [76, 174, 85, 0, 0, 103, 174, 175, 176, 177, 178, 179, 0, 180, 126, 174]), (13, [181, 77, 182, 78, 183, 0, 0, 184, 185, 186, 187, 188, 189, 0, 190, 80]), (9, [416, 0, 0, 192, 416, 416, 191, 416, 417, 0, 418, 419, 196, 420, 416, 191]), (9, [416, 0, 0, 79, 416, 416, 306, 416, 417, 0, 418, 419, 421, 420, 416, 306]), (11, [218, 302, 302, 0, 0, 219, 302, 303, 304, 218, 302, 0, 422, 305, 221, 302]), (9, [416, 0, 0, 242, 416, 416, 244, 416, 417, 0, 418, 419, 248, 420, 416, 81]), (6, [0, 423, 424, 424, 82, 311, 0, 425, 426, 235, 424, 424, 424, 239, 315, 0]), (14, [0, 266, 427, 316, 260, 260, 0, 317, 318, 428, 264, 228, 265, 216, 0, 83]), (1, [84, 0, 0, 0, 291, 291, 251, 252, 253, 254, 319, 320, 321, 258, 291, 251]), (15, [0, 0, 429, 429, 278, 278, 279, 430, 431, 432, 429, 429, 429, 286, 278, 0]), (9, [416, 0, 0, 86, 416, 416, 88, 416, 417, 0, 418, 419, 298, 420, 416, 89]), (13, [181, 192, 182, 87, 183, 0, 0, 300, 301, 186, 187, 188, 189, 0, 190, 242]), (11, [218, 302, 302, 0, 0, 219, 302, 303, 304, 218, 302, 0, 422, 305, 221, 302]), (13, [181, 191, 182, 306, 183, 0, 0, 307, 308, 186, 187, 188, 189, 0, 190, 244]), (13, [181, 191, 182, 306, 183, 0, 0, 307, 308, 186, 187, 188, 189, 0, 190, 90]), (6, [0, 423, 424, 424, 91, 311, 0, 425, 426, 235, 424, 424, 424, 239, 315, 0]), (4, [433, 434, 399, 435, 0, 0, 92, 436, 437, 438, 404, 405, 439, 0, 407, 96]), (14, [0, 266, 440, 316, 260, 260, 0, 317, 318, 93, 264, 228, 265, 216, 0, 94]), (1, [441, 0, 0, 0, 290, 290, 251, 252, 253, 254, 442, 443, 444, 258, 290, 251]), (1, [95, 0, 0, 0, 291, 291, 251, 252, 253, 254, 319, 320, 321, 258, 291, 251]), (15, [0, 0, 429, 429, 278, 278, 279, 430, 431, 432, 429, 429, 429, 286, 278, 0])]
private def br_3 : List (Nat × List Nat) := [(11, [445, 97, 445, 0, 0, 273, 445, 445, 445, 445, 445, 0, 334, 446, 275, 100]), (14, [0, 266, 440, 292, 260, 260, 0, 317, 318, 98, 264, 228, 265, 216, 0, 99]), (1, [441, 0, 0, 0, 290, 290, 251, 252, 253, 254, 442, 447, 444, 258, 290, 251]), (15, [0, 0, 448, 449, 450, 278, 451, 452, 453, 454, 283, 284, 285, 455, 278, 0]), (14, [0, 272, 440, 292, 260, 260, 0, 456, 457, 458, 264, 228, 265, 216, 0, 101]), (1, [102, 0, 0, 0, 291, 291, 251, 252, 253, 254, 319, 447, 321, 258, 291, 251]), (15, [0, 0, 429, 429, 450, 278, 279, 430, 431, 432, 429, 429, 429, 286, 278, 0]), (4, [433, 104, 399, 105, 0, 0, 106, 459, 460, 438, 404, 405, 461, 0, 407, 116]), (9, [434, 0, 0, 462, 416, 463, 434, 434, 434, 0, 464, 465, 466, 467, 468, 434]), (11, [469, 469, 469, 0, 0, 470, 469, 469, 469, 469, 469, 0, 471, 472, 473, 469]), (13, [181, 107, 182, 108, 183, 0, 0, 184, 185, 186, 187, 188, 326, 0, 190, 110]), (9, [416, 0, 0, 192, 416, 416, 191, 416, 417, 0, 418, 419, 196, 420, 416, 191]), (9, [416, 0, 0, 109, 416, 416, 306, 416, 417, 0, 418, 419, 421, 420, 416, 306]), (11, [218, 302, 302, 0, 0, 219, 302, 303, 304, 218, 302, 0, 422, 305, 221, 302]), (9, [416, 0, 0, 242, 416, 416, 244, 416, 417, 0, 418, 419, 248, 420, 416, 111]), (6, [0, 423, 424, 424, 112, 311, 0, 425, 426, 235, 424, 424, 424, 239, 315, 0]), (14, [0, 266, 440, 316, 260, 260, 0, 317, 318, 113, 264, 228, 415, 216, 0, 114]), (1, [441, 0, 0, 0, 290, 290, 251, 252, 253, 254, 442, 443, 330, 258, 290, 251]), (1, [115, 0, 0, 0, 291, 291, 251, 252, 253, 254, 319, 320, 330, 258, 291, 251]), (15, [0, 0, 429, 429, 278, 278, 279, 430, 431, 432, 429, 429, 429, 286, 278, 0]), (9, [416, 0, 0, 474, 416, 416, 475, 416, 417, 0, 418, 419, 476, 420, 416, 117]), (6, [0, 423, 424, 424, 118, 477, 0, 425, 426, 478, 424, 424, 424, 239, 479, 0]), (13, [181, 191, 182, 306, 183, 0, 0, 307, 308, 186, 187, 188, 326, 0, 190, 119]), (11, [445, 120, 445, 0, 0, 273, 445, 445, 445, 445, 445, 0, 334, 446, 275, 123]), (14, [0, 266, 440, 292, 260, 260, 0, 317, 318, 121, 264, 228, 333, 216, 0, 122]), (1, [441, 0, 0, 0, 290, 290, 251, 252, 253, 254, 442, 447, 330, 258, 290, 251]), (15, [0, 0, 448, 449, 450, 278, 451, 452, 453, 454, 283, 284, 480, 455, 278, 0]), (14, [0, 272, 440, 292, 260, 260, 0, 456, 457, 458, 264, 228, 333, 216, 0, 124]), (1, [125, 0, 0, 0, 291, 291, 251, 252, 253, 254, 319, 447, 330, 258, 291, 251]), (15, [0, 0, 429, 429, 450, 278, 279, 430, 431, 432, 429, 429, 429, 286, 278, 0]), (13, [181, 127, 182, 128, 183, 0, 0, 184, 185, 186, 187, 188, 336, 0, 190, 130]), (9, [416, 0, 0, 192, 416, 416, 191, 416, 417, 0, 418, 419, 196, 420, 416, 191])]
private def br_4 : List (Nat × List Nat) := [(9, [416, 0, 0, 129, 416, 416, 306, 416, 417, 0, 418, 419, 421, 420, 416, 306]), (11, [218, 302, 302, 0, 0, 219, 302, 303, 304, 218, 302, 0, 422, 305, 221, 302]), (9, [416, 0, 0, 242, 416, 416, 244, 416, 417, 0, 418, 419, 248, 420, 416, 131]), (5, [337, 367, 481, 482, 361, 0, 0, 483, 484, 485, 365, 356, 366, 348, 0, 132]), (6, [0, 423, 424, 424, 133, 311, 0, 425, 426, 486, 424, 424, 424, 239, 487, 0]), (1, [134, 0, 0, 0, 391, 391, 251, 252, 253, 254, 488, 489, 490, 258, 136, 251]), (14, [0, 266, 491, 259, 260, 260, 0, 317, 318, 441, 264, 228, 331, 216, 0, 135]), (15, [0, 0, 429, 429, 378, 378, 279, 430, 431, 432, 429, 429, 429, 286, 278, 0]), (14, [0, 287, 440, 316, 260, 260, 0, 288, 289, 290, 264, 228, 415, 216, 0, 291]), (5, [492, 138, 351, 142, 361, 0, 0, 362, 363, 364, 365, 356, 144, 348, 0, 148]), (9, [367, 0, 0, 368, 139, 141, 367, 367, 367, 0, 369, 370, 493, 338, 372, 367]), (11, [373, 199, 373, 0, 0, 140, 373, 373, 373, 373, 373, 0, 494, 350, 375, 373]), (13, [495, 200, 182, 219, 183, 0, 0, 496, 497, 498, 187, 188, 499, 0, 500, 273]), (13, [181, 193, 182, 501, 183, 0, 0, 502, 503, 186, 187, 188, 504, 0, 190, 243]), (11, [392, 392, 392, 0, 0, 143, 392, 392, 392, 392, 392, 0, 505, 352, 394, 392]), (13, [181, 200, 182, 219, 183, 0, 0, 506, 507, 508, 187, 188, 499, 0, 190, 273]), (3, [509, 509, 509, 0, 0, 145, 509, 509, 509, 509, 509, 509, 0, 510, 366, 509]), (11, [511, 511, 511, 0, 0, 146, 511, 511, 511, 511, 511, 0, 147, 512, 513, 511]), (13, [181, 203, 182, 220, 183, 0, 0, 514, 515, 516, 187, 188, 326, 0, 190, 334]), (13, [181, 203, 182, 220, 183, 0, 0, 514, 515, 516, 187, 188, 326, 0, 190, 334]), (1, [149, 0, 0, 0, 391, 391, 251, 252, 253, 254, 488, 489, 155, 258, 157, 251]), (15, [0, 0, 376, 377, 378, 378, 279, 379, 380, 381, 382, 383, 517, 286, 150, 0]), (13, [518, 519, 182, 520, 183, 0, 0, 518, 521, 522, 187, 188, 523, 0, 190, 151]), (6, [0, 524, 525, 526, 152, 527, 0, 528, 529, 530, 531, 532, 533, 534, 535, 0]), (14, [0, 153, 491, 259, 536, 536, 0, 537, 538, 441, 539, 540, 331, 541, 0, 542]), (9, [266, 0, 0, 409, 154, 243, 266, 266, 266, 0, 410, 411, 543, 206, 385, 266]), (11, [272, 199, 199, 0, 0, 273, 199, 201, 202, 272, 199, 0, 544, 204, 386, 199]), (3, [545, 174, 545, 0, 0, 156, 174, 175, 176, 177, 178, 179, 0, 180, 490, 174]), (13, [181, 546, 182, 547, 183, 0, 0, 548, 549, 550, 187, 188, 326, 0, 190, 330]), (15, [0, 0, 376, 396, 378, 378, 279, 379, 380, 381, 382, 383, 551, 286, 158, 0]), (13, [552, 519, 182, 520, 183, 0, 0, 553, 554, 522, 187, 188, 523, 0, 190, 159]), (6, [0, 524, 555, 556, 160, 232, 0, 557, 558, 559, 560, 561, 562, 534, 563, 0])]
private def br_5 : List (Nat × List Nat) := [(4, [397, 398, 399, 400, 0, 0, 161, 401, 402, 403, 404, 405, 564, 0, 407, 164]), (9, [408, 0, 0, 409, 162, 243, 408, 408, 408, 0, 410, 411, 543, 349, 385, 163]), (11, [413, 199, 199, 0, 0, 273, 199, 201, 202, 413, 199, 0, 544, 204, 386, 199]), (14, [0, 565, 440, 316, 566, 566, 0, 567, 568, 569, 570, 571, 415, 572, 0, 573]), (9, [408, 0, 0, 409, 165, 243, 408, 408, 408, 0, 410, 411, 543, 349, 385, 166]), (11, [413, 199, 199, 0, 0, 273, 199, 201, 202, 413, 199, 0, 544, 204, 386, 199]), (14, [0, 565, 440, 316, 566, 566, 0, 567, 568, 569, 570, 571, 415, 572, 0, 573])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(17589, 36938), (17717, 37578), (17589, 37706), (17589, 37450), (18613, 37962), (17589, 38986), (17589, 45130), (17589, 32842), (17717, 33482), (17589, 33610), (17589, 33354), (18613, 33866), (17589, 34890), (17589, 41034), (9365, 53354), (9236, 54251), (8208, 57327), (9364, 54123), (9492, 53995), (9748, 53739), (9232, 56303), (10256, 55279), (12304, 36815), (25749, 36970), (8218, 33729), (9238, 54249), (8218, 50145), (10262, 55273), (9238, 56297), (8218, 54241), (8218, 50113), (8218, 36805)]
private def lf_1 : List (Nat × Nat) := [(17073, 35910), (8218, 53221), (17201, 36038), (17073, 36166), (8218, 57317), (17073, 44102), (8218, 53189), (16442, 41921), (17460, 46027), (16440, 41921), (16432, 49103), (16570, 41793), (16698, 41665), (25136, 40399), (17456, 48079), (18480, 47055), (20528, 45007), (24624, 40911), (49210, 9153), (8216, 36807), (8216, 53223), (8216, 57319), (8216, 53191), (16442, 44997), (17460, 37835), (16440, 44999), (16570, 44869), (16698, 44741), (16954, 44485), (18480, 38863), (49210, 12229), (42133, 20586)]
private def lf_2 : List (Nat × Nat) := [(42135, 20584), (41115, 16480), (42261, 21226), (42133, 21354), (42133, 21098), (43159, 21608), (42135, 22632), (41115, 20576), (16571, 8256), (41115, 16448), (41617, 23660), (42006, 21481), (40986, 17377), (40986, 961), (41873, 23660), (42897, 22636), (43921, 21612), (40986, 21473), (58257, 7276), (40978, 24557), (17589, 32834), (17717, 33474), (17589, 33602), (17589, 33346), (42002, 23533), (43026, 22509), (45074, 4045), (17589, 41026), (16440, 33731), (16432, 40911), (17588, 37707), (17716, 37579)]
private def lf_3 : List (Nat × Nat) := [(17972, 37323), (17456, 39887), (20528, 36815), (16442, 33729), (17462, 37833), (18486, 38857), (17462, 39881), (16442, 37825), (40986, 17345), (16442, 36805), (40986, 20453), (16442, 40901), (40986, 20421), (50228, 5067), (49208, 963), (49200, 8143), (16563, 32832), (50356, 4939), (50484, 4811), (50740, 4555), (50224, 7119), (51248, 6095), (53296, 4047), (16563, 41024), (16434, 40909), (16562, 40781), (16690, 40653), (16946, 40397), (49202, 8141), (16440, 36807), (16440, 40903), (17073, 35918)]
private def lf_4 : List (Nat × Nat) := [(17329, 35918), (18353, 34894), (19377, 33870), (21425, 35918), (25521, 35918), (9366, 54121), (9494, 53993), (17337, 35910), (17209, 36038), (17081, 36166), (17337, 44102), (8216, 33729), (8346, 33601), (8474, 33473), (50097, 3150), (50097, 3148), (41617, 16480), (49969, 3278), (49841, 3406), (41617, 20576), (41617, 16448), (16440, 33729), (16570, 33601), (16698, 33473), (50226, 7117), (51250, 6093), (53298, 4045), (16563, 35916), (16691, 36556), (16563, 36684), (16563, 36428), (12304, 53231)]
private def lf_5 : List (Nat × Nat) := [(20528, 41921), (20528, 44999), (45969, 19564), (45074, 20461), (20528, 33731), (53296, 963), (20528, 36807), (40986, 24549), (61458, 4077), (12304, 53199), (1205, 49226), (58, 41921), (1076, 62411), (56, 41921), (48, 65487), (186, 41793), (314, 41665), (8752, 56783), (1072, 64463), (2096, 63439), (4144, 61391), (8240, 57295), (32826, 9153), (58, 44997), (1076, 54219), (56, 44999), (186, 44869), (314, 44741), (570, 44485), (2096, 55247), (32826, 12229), (45969, 19532)]
private def lf_6 : List (Nat × Nat) := [(45074, 20429), (56, 33731), (48, 57295), (1204, 54091), (1332, 53963), (1588, 53707), (1072, 56271), (4144, 53199), (58, 33729), (1078, 54217), (2102, 55241), (1078, 56265), (58, 37825), (58, 50113), (58, 36805), (58, 40901), (58, 53189), (33844, 21451), (32824, 963), (32816, 24527), (33972, 21323), (34100, 21195), (34356, 20939), (33840, 23503), (34864, 22479), (36912, 20431), (32826, 17345), (32826, 20421), (50, 57293), (178, 57165), (306, 57037), (562, 56781)]
private def lf_7 : List (Nat × Nat) := [(32818, 24525), (56, 36807), (56, 40903), (56, 53191), (56, 50115), (32824, 17347), (155, 49216), (26, 49216), (1044, 54251), (24, 50115), (154, 49216), (282, 49216), (538, 49216), (1040, 56303), (2064, 55279), (4112, 53199), (17557, 36970), (32826, 961), (33846, 21449), (34870, 22473), (33846, 23497), (32826, 5057), (32826, 4037), (32826, 8133), (20528, 33729), (17073, 40014), (17329, 40014), (18353, 38990), (19377, 37966), (25521, 40014), (8216, 54241), (17337, 40006)]
private def lf_8 : List (Nat × Nat) := [(50097, 7246), (50097, 7244), (49969, 7374), (49841, 7502), (17460, 33739), (17972, 33227), (16563, 40012), (16691, 40652), (16563, 40780), (16563, 40524), (1173, 53354), (26, 33729), (24, 33729), (154, 33601), (282, 33473), (1556, 53739), (4112, 36815), (17460, 33729), (17972, 33219), (17970, 39373), (18994, 38349), (21042, 36301), (40986, 4037), (32794, 28645), (17589, 34882), (42004, 21483), (49208, 4039), (32784, 24559), (16571, 32832), (16699, 33472), (16571, 33600), (16571, 33344)]
private def lf_9 : List (Nat × Nat) := [(16571, 41024), (16570, 36677), (16698, 36549), (16954, 36293), (1172, 54123), (1300, 53995), (4112, 53231), (1046, 54249), (26, 50145), (2070, 55273), (1046, 56297), (26, 54241), (26, 58337), (26, 50113), (24, 36807), (24, 53223), (24, 57319), (24, 61415), (24, 53191), (33814, 21481), (32794, 961), (32794, 21473), (33425, 16480), (33941, 21098), (33425, 16448), (53296, 4039), (1076, 50123), (56, 33729), (186, 33601), (314, 33473), (1588, 49611), (33973, 16970)]
private def lf_10 : List (Nat × Nat) := [(33457, 16448), (33842, 23501), (34866, 22477), (36914, 20429), (17460, 33731), (1205, 53322), (58, 54209), (58, 57285), (8849, 56430), (8848, 56687), (8976, 56559), (8720, 56815), (12304, 53223), (25233, 40046), (8216, 50145), (8346, 50017), (8474, 49889), (12304, 50145), (56, 57287), (8346, 53093), (8474, 52965), (8730, 52709), (4144, 36815), (4144, 45007), (4144, 36807), (4144, 44999), (4144, 53191), (8346, 57189), (8474, 57061), (8730, 56805), (36912, 963), (8339, 49216)]
private def lf_11 : List (Nat × Nat) := [(8218, 49216), (8216, 50115), (8467, 49216), (8730, 49216), (12304, 50115), (33973, 20554), (32947, 23628), (32947, 20552), (41107, 16480), (33075, 24268), (32947, 24396), (32947, 24140), (32947, 23624), (32947, 22600), (32947, 20544), (16563, 8256), (32947, 16448), (16432, 33731), (17588, 33603), (17716, 33475), (17456, 33731), (18480, 33731), (24624, 33731), (49200, 963), (32826, 21441), (32826, 24517), (36914, 4045), (12306, 53229), (8216, 54243), (12434, 53101), (12562, 52973), (12818, 52717)]
private def lf_12 : List (Nat × Nat) := [(36912, 17347), (8347, 49216), (8346, 49216), (8474, 49216), (57491, 7276), (33975, 20552), (34101, 21194), (33973, 21322), (33973, 21066), (34999, 21576), (33975, 22600), (32955, 20544), (32955, 16448), (4112, 50115), (16434, 33729), (16432, 33729), (16562, 33601), (16690, 33473), (57874, 7661), (17456, 33729), (18480, 33729), (24624, 33729), (57360, 8175)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 167 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 167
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

private def g_s1 : Graph := extend g_0 12 0

private def g_s2 : Graph := extend g_s1 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 3 (extend g_s2 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 6 (extend g_s2 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s2 13 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 53354) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_0
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_1
  · exact good_sound (a := 8208) (b := 57327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9364) (b := 54123) sub' (by decide)
  · exact good_sound (a := 9492) (b := 53995) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9232) (b := 56303) sub' (by decide)
  · exact good_sound (a := 10256) (b := 55279) sub' (by decide)
  · exact good_sound (a := 12304) (b := 36815) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25749) (b := 36970) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2

private def g_s3 : Graph := extend g_s1 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 20 (extend g_s3 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 22 (extend g_s3 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 23 (extend g_s3 9 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17073) (b := 35918) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 20 _ sub' cert_3
  · exact good_sound (a := 17073) (b := 35918) sub' (by decide)
  · exact good_sound (a := 17073) (b := 35918) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_4
  · exact good_sound (a := 17073) (b := 35918) sub' (by decide)
  · exact good_sound (a := 17329) (b := 35918) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18353) (b := 34894) sub' (by decide)
  · exact good_sound (a := 19377) (b := 33870) sub' (by decide)
  · exact good_sound (a := 21425) (b := 35918) sub' (by decide)
  · exact good_sound (a := 25521) (b := 35918) sub' (by decide)
  · exact good_sound (a := 17073) (b := 35918) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_5

private def g_s4 : Graph := extend g_s1 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 29 (extend g_s4 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 32 (extend g_s4 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 34 (extend g_s4 13 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 53354) sub' (by decide)
  · exact sound deg 3 29 _ sub' cert_6
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact sound deg 3 32 _ sub' cert_7
  · exact good_sound (a := 8208) (b := 57327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9364) (b := 54123) sub' (by decide)
  · exact good_sound (a := 9492) (b := 53995) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9232) (b := 56303) sub' (by decide)
  · exact good_sound (a := 10256) (b := 55279) sub' (by decide)
  · exact good_sound (a := 12304) (b := 53231) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25749) (b := 36970) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_8

private def g_s5 : Graph := extend g_s1 3 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 47 (extend g_s5 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 50 (extend g_s5 13 3) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 53 (extend g_s6 6 2) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 55 (extend g_s7 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 62 (extend g_s7 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 64 (extend g_s7 1 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 55 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 40978) (b := 24557) sub' (by decide)
  · exact sound deg 3 62 _ sub' cert_13
  · exact good_sound (a := 17589) (b := 32834) sub' (by decide)
  · exact good_sound (a := 17717) (b := 33474) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33602) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33346) sub' (by decide)
  · exact good_sound (a := 42002) (b := 23533) sub' (by decide)
  · exact good_sound (a := 43026) (b := 22509) sub' (by decide)
  · exact good_sound (a := 45074) (b := 20429) sub' (by decide)
  · exact good_sound (a := 17589) (b := 41026) sub' (by decide)
  · exact sound deg 6 64 _ sub' cert_14
  · exact good_sound (a := 17589) (b := 32834) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 42133) (b := 20586) sub' (by decide)
  · exact sound deg 2 53 _ sub' cert_11
  · exact good_sound (a := 42135) (b := 20584) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 41115) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 42261) (b := 21226) sub' (by decide)
  · exact good_sound (a := 42133) (b := 21354) sub' (by decide)
  · exact good_sound (a := 42133) (b := 21098) sub' (by decide)
  · exact good_sound (a := 43159) (b := 21608) sub' (by decide)
  · exact good_sound (a := 42135) (b := 22632) sub' (by decide)
  · exact good_sound (a := 41115) (b := 20576) sub' (by decide)
  · exact good_sound (a := 16571) (b := 8256) sub' (by decide)
  · exact good_sound (a := 41115) (b := 16448) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 53354) sub' (by decide)
  · exact sound deg 3 47 _ sub' cert_9
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact sound deg 3 50 _ sub' cert_10
  · exact good_sound (a := 8208) (b := 57327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9364) (b := 54123) sub' (by decide)
  · exact good_sound (a := 9492) (b := 53995) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9232) (b := 56303) sub' (by decide)
  · exact good_sound (a := 10256) (b := 55279) sub' (by decide)
  · exact good_sound (a := 12304) (b := 53199) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25749) (b := 36970) sub' (by decide)
  · exact node_6 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 17589) (b := 32842) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 17589) (b := 32842) sub' (by decide)
  · exact good_sound (a := 17717) (b := 33482) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33610) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33354) sub' (by decide)
  · exact good_sound (a := 18613) (b := 33866) sub' (by decide)
  · exact good_sound (a := 17589) (b := 34890) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17589) (b := 41034) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 17589) (b := 32842) sub' (by decide)

private def g_s8 : Graph := extend g_0 12 2

private def g_s9 : Graph := extend g_s8 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 77 (extend g_s9 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 78 (extend g_s9 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 80 (extend g_s9 13 15) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 53354) sub' (by decide)
  · exact sound deg 2 77 _ sub' cert_15
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact sound deg 3 78 _ sub' cert_16
  · exact good_sound (a := 8208) (b := 57327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9364) (b := 54123) sub' (by decide)
  · exact good_sound (a := 9492) (b := 53995) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9232) (b := 56303) sub' (by decide)
  · exact good_sound (a := 10256) (b := 55279) sub' (by decide)
  · exact good_sound (a := 12304) (b := 36815) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25749) (b := 36970) sub' (by decide)
  · exact sound deg 6 80 _ sub' cert_17

private def g_s10 : Graph := extend g_s8 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 86 (extend g_s10 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 88 (extend g_s10 9 6) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 9 15

private def g_s12 : Graph := extend g_s11 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 91 (extend g_s12 6 4) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 50097) (b := 7246) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact sound deg 6 91 _ sub' cert_20
  · exact good_sound (a := 41617) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49969) (b := 7374) sub' (by decide)
  · exact good_sound (a := 49841) (b := 7502) sub' (by decide)
  · exact good_sound (a := 42133) (b := 21098) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 16571) (b := 8256) sub' (by decide)
  · exact good_sound (a := 41617) (b := 16448) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 53354) sub' (by decide)
  · exact good_sound (a := 8218) (b := 33729) sub' (by decide)
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact good_sound (a := 8216) (b := 33729) sub' (by decide)
  · exact good_sound (a := 8208) (b := 57327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8346) (b := 33601) sub' (by decide)
  · exact good_sound (a := 8474) (b := 33473) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9232) (b := 56303) sub' (by decide)
  · exact good_sound (a := 10256) (b := 55279) sub' (by decide)
  · exact good_sound (a := 12304) (b := 36815) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25749) (b := 36970) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 86 _ sub' cert_18
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact sound deg 2 88 _ sub' cert_19
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17329) (b := 40014) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18353) (b := 38990) sub' (by decide)
  · exact good_sound (a := 19377) (b := 37966) sub' (by decide)
  · exact good_sound (a := 21425) (b := 35918) sub' (by decide)
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact node_11 deg sub'

private def g_s13 : Graph := extend g_s8 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 104 (extend g_s13 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 105 (extend g_s13 4 3) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 107 (extend g_s14 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 108 (extend g_s14 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 110 (extend g_s14 13 15) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 53354) sub' (by decide)
  · exact sound deg 2 107 _ sub' cert_23
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact sound deg 3 108 _ sub' cert_24
  · exact good_sound (a := 8208) (b := 57327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9364) (b := 54123) sub' (by decide)
  · exact good_sound (a := 9492) (b := 53995) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9232) (b := 56303) sub' (by decide)
  · exact good_sound (a := 10256) (b := 55279) sub' (by decide)
  · exact good_sound (a := 12304) (b := 53231) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25749) (b := 36970) sub' (by decide)
  · exact sound deg 6 110 _ sub' cert_25

private def g_s15 : Graph := extend g_s13 4 15

private def g_s16 : Graph := extend g_s15 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 118 (extend g_s16 6 4) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 50097) (b := 7246) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact sound deg 6 118 _ sub' cert_26
  · exact good_sound (a := 33425) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49969) (b := 7374) sub' (by decide)
  · exact good_sound (a := 49841) (b := 7502) sub' (by decide)
  · exact good_sound (a := 33941) (b := 21098) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 50097) (b := 7244) sub' (by decide)
  · exact good_sound (a := 16571) (b := 8256) sub' (by decide)
  · exact good_sound (a := 33425) (b := 16448) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33814) (b := 21481) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 32794) (b := 961) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17329) (b := 40014) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18353) (b := 38990) sub' (by decide)
  · exact good_sound (a := 19377) (b := 37966) sub' (by decide)
  · exact good_sound (a := 32794) (b := 21473) sub' (by decide)
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact node_16 deg sub'

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1173) (b := 53354) sub' (by decide)
  · exact sound deg 2 104 _ sub' cert_21
  · exact good_sound (a := 1044) (b := 54251) sub' (by decide)
  · exact sound deg 2 105 _ sub' cert_22
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 1172) (b := 54123) sub' (by decide)
  · exact good_sound (a := 1300) (b := 53995) sub' (by decide)
  · exact good_sound (a := 1556) (b := 53739) sub' (by decide)
  · exact good_sound (a := 1040) (b := 56303) sub' (by decide)
  · exact good_sound (a := 2064) (b := 55279) sub' (by decide)
  · exact good_sound (a := 4112) (b := 53231) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17557) (b := 36970) sub' (by decide)
  · exact node_15 deg sub'

private def g_s17 : Graph := extend g_s8 3 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 127 (extend g_s17 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 3 128 (extend g_s17 13 3) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 6 131 (extend g_s18 9 15) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 42006) (b := 21481) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 40986) (b := 961) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17329) (b := 40014) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18353) (b := 38990) sub' (by decide)
  · exact good_sound (a := 19377) (b := 37966) sub' (by decide)
  · exact good_sound (a := 40986) (b := 21473) sub' (by decide)
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact good_sound (a := 17073) (b := 40014) sub' (by decide)
  · exact sound deg 6 131 _ sub' cert_29

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 53354) sub' (by decide)
  · exact sound deg 2 127 _ sub' cert_27
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact sound deg 3 128 _ sub' cert_28
  · exact good_sound (a := 8208) (b := 57327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9364) (b := 54123) sub' (by decide)
  · exact good_sound (a := 9492) (b := 53995) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9232) (b := 56303) sub' (by decide)
  · exact good_sound (a := 10256) (b := 55279) sub' (by decide)
  · exact good_sound (a := 12304) (b := 53199) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25749) (b := 36970) sub' (by decide)
  · exact node_18 deg sub'

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact good_sound (a := 17589) (b := 32842) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 17589) (b := 32842) sub' (by decide)
  · exact good_sound (a := 17717) (b := 33482) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33610) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33354) sub' (by decide)
  · exact good_sound (a := 18613) (b := 33866) sub' (by decide)
  · exact good_sound (a := 17589) (b := 34890) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17589) (b := 41034) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 17589) (b := 32842) sub' (by decide)

private def g_s19 : Graph := extend g_0 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 4 138 (extend g_s19 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 142 (extend g_s19 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 4 144 (extend g_s19 5 12) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s19 5 15

private def g_s21 : Graph := extend g_s20 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 6 150 (extend g_s21 15 14) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33844) (b := 21451) sub' (by decide)
  · exact good_sound (a := 32824) (b := 963) sub' (by decide)
  · exact good_sound (a := 32816) (b := 24527) sub' (by decide)
  · exact good_sound (a := 32816) (b := 24527) sub' (by decide)
  · exact good_sound (a := 16563) (b := 32832) sub' (by decide)
  · exact good_sound (a := 33972) (b := 21323) sub' (by decide)
  · exact good_sound (a := 34100) (b := 21195) sub' (by decide)
  · exact good_sound (a := 34356) (b := 20939) sub' (by decide)
  · exact good_sound (a := 33840) (b := 23503) sub' (by decide)
  · exact good_sound (a := 34864) (b := 22479) sub' (by decide)
  · exact good_sound (a := 36912) (b := 963) sub' (by decide)
  · exact good_sound (a := 16563) (b := 41024) sub' (by decide)
  · exact sound deg 6 150 _ sub' cert_33
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 3 155 (extend g_s20 1 12) = true := by
  decide +kernel

private def g_s22 : Graph := extend g_s20 1 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 6 158 (extend g_s22 15 14) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33844) (b := 21451) sub' (by decide)
  · exact good_sound (a := 32824) (b := 17347) sub' (by decide)
  · exact good_sound (a := 32816) (b := 24527) sub' (by decide)
  · exact good_sound (a := 32816) (b := 24527) sub' (by decide)
  · exact good_sound (a := 16563) (b := 32832) sub' (by decide)
  · exact good_sound (a := 33972) (b := 21323) sub' (by decide)
  · exact good_sound (a := 34100) (b := 21195) sub' (by decide)
  · exact good_sound (a := 34356) (b := 20939) sub' (by decide)
  · exact good_sound (a := 33840) (b := 23503) sub' (by decide)
  · exact good_sound (a := 34864) (b := 22479) sub' (by decide)
  · exact good_sound (a := 36912) (b := 17347) sub' (by decide)
  · exact good_sound (a := 16563) (b := 41024) sub' (by decide)
  · exact sound deg 6 158 _ sub' cert_35
  · exact absurd rfl hne

private theorem node_20 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_21 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32818) (b := 24525) sub' (by decide)
  · exact good_sound (a := 32818) (b := 24525) sub' (by decide)
  · exact good_sound (a := 17589) (b := 32834) sub' (by decide)
  · exact good_sound (a := 17717) (b := 33474) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33602) sub' (by decide)
  · exact good_sound (a := 17589) (b := 33346) sub' (by decide)
  · exact good_sound (a := 33842) (b := 23501) sub' (by decide)
  · exact good_sound (a := 34866) (b := 22477) sub' (by decide)
  · exact sound deg 3 155 _ sub' cert_34
  · exact good_sound (a := 17589) (b := 41026) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 17589) (b := 32834) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1205) (b := 53322) sub' (by decide)
  · exact sound deg 4 138 _ sub' cert_30
  · exact good_sound (a := 1076) (b := 54219) sub' (by decide)
  · exact sound deg 3 142 _ sub' cert_31
  · exact good_sound (a := 48) (b := 57295) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1204) (b := 54091) sub' (by decide)
  · exact good_sound (a := 1332) (b := 53963) sub' (by decide)
  · exact good_sound (a := 1588) (b := 53707) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 2096) (b := 55247) sub' (by decide)
  · exact sound deg 4 144 _ sub' cert_32
  · exact good_sound (a := 8240) (b := 57295) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_20 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 17589) (b := 36938) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 17589) (b := 36938) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17589) (b := 36938) sub' (by decide)
  · exact good_sound (a := 17717) (b := 37578) sub' (by decide)
  · exact good_sound (a := 17589) (b := 37706) sub' (by decide)
  · exact good_sound (a := 17589) (b := 37450) sub' (by decide)
  · exact good_sound (a := 18613) (b := 37962) sub' (by decide)
  · exact good_sound (a := 17589) (b := 38986) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17589) (b := 45130) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 17589) (b := 36938) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29881

theorem PEqualNP.Outside.L_lib_29881 : let N : List (List ℕ) := [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29881.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
