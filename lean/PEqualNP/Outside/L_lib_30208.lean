import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30208

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 7 ∧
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
  a.testBit 0 && b.testBit 7 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [1, 53, 182, 64, 0, 0, 75, 182, 182, 182, 92, 103, 114, 0, 125]), (0, [0, 0, 183, 184, 185, 186, 2, 0, 187, 188, 189, 190, 191, 3, 29]), (5, [0, 192, 192, 192, 192, 0, 0, 192, 192, 192, 192, 192, 192, 192, 192]), (5, [0, 193, 193, 193, 193, 0, 0, 193, 193, 193, 193, 193, 193, 4, 26]), (2, [5, 194, 0, 0, 0, 195, 196, 197, 197, 197, 194, 194, 198, 195, 195]), (12, [199, 199, 200, 199, 0, 0, 201, 200, 200, 202, 199, 199, 0, 6, 203]), (14, [204, 7, 205, 206, 205, 0, 0, 205, 205, 205, 207, 208, 209, 205, 0]), (3, [210, 210, 211, 0, 0, 8, 212, 211, 211, 213, 210, 210, 0, 17, 214]), (9, [9, 0, 0, 215, 216, 217, 16, 218, 218, 0, 219, 220, 221, 217, 217]), (11, [222, 222, 0, 0, 223, 10, 224, 225, 225, 226, 222, 0, 227, 13, 228]), (6, [0, 0, 229, 229, 229, 230, 0, 229, 229, 229, 11, 12, 229, 229, 229]), (1, [231, 0, 0, 232, 233, 234, 235, 236, 236, 237, 0, 238, 239, 240, 241]), (10, [242, 242, 0, 243, 244, 245, 246, 247, 247, 248, 0, 0, 249, 250, 251]), (6, [0, 0, 252, 253, 252, 230, 0, 252, 252, 252, 14, 15, 254, 252, 252]), (1, [231, 0, 0, 232, 233, 234, 235, 236, 236, 237, 0, 255, 239, 240, 241]), (10, [242, 242, 0, 243, 244, 245, 246, 247, 247, 248, 0, 0, 249, 250, 251]), (6, [0, 0, 252, 256, 257, 258, 0, 259, 259, 259, 260, 261, 262, 258, 258]), (9, [18, 0, 0, 215, 216, 217, 25, 218, 218, 0, 219, 220, 221, 217, 217]), (11, [222, 222, 0, 0, 223, 19, 224, 225, 225, 226, 222, 0, 227, 22, 228]), (6, [0, 0, 229, 229, 229, 230, 0, 229, 229, 229, 20, 21, 229, 229, 229]), (1, [231, 0, 0, 263, 233, 234, 235, 236, 236, 237, 0, 238, 239, 240, 241]), (10, [242, 242, 0, 264, 244, 245, 246, 247, 247, 248, 0, 0, 249, 250, 251]), (6, [0, 0, 265, 253, 265, 230, 0, 265, 265, 265, 23, 24, 266, 265, 265]), (1, [231, 0, 0, 263, 233, 234, 235, 236, 236, 237, 0, 267, 239, 240, 241]), (10, [242, 242, 0, 264, 244, 245, 246, 247, 247, 248, 0, 0, 249, 250, 251]), (6, [0, 0, 265, 256, 257, 258, 0, 259, 259, 259, 260, 261, 262, 258, 258]), (2, [27, 194, 0, 0, 0, 268, 196, 197, 197, 197, 194, 194, 269, 195, 268]), (12, [199, 199, 200, 199, 0, 0, 201, 200, 200, 202, 199, 199, 0, 28, 270]), (13, [271, 272, 273, 272, 273, 0, 274, 273, 273, 273, 272, 272, 272, 0, 0]), (5, [0, 275, 275, 275, 275, 0, 0, 275, 275, 275, 275, 275, 275, 275, 30]), (13, [31, 276, 273, 276, 273, 0, 277, 273, 273, 273, 276, 276, 276, 0, 0]), (12, [199, 199, 278, 199, 0, 0, 201, 278, 278, 202, 199, 199, 0, 272, 32])]
private def br_1 : List (Nat × List Nat) := [(2, [33, 279, 0, 0, 0, 268, 280, 197, 197, 197, 279, 279, 269, 195, 268]), (14, [281, 34, 205, 282, 205, 0, 0, 205, 205, 205, 283, 284, 285, 205, 0]), (3, [210, 210, 286, 0, 0, 35, 212, 286, 286, 213, 210, 210, 0, 287, 44]), (9, [36, 0, 0, 215, 216, 288, 43, 218, 218, 0, 219, 220, 221, 217, 288]), (11, [222, 222, 0, 0, 289, 37, 224, 290, 290, 226, 222, 0, 291, 292, 40]), (6, [0, 0, 229, 229, 229, 293, 0, 229, 229, 229, 38, 39, 229, 229, 229]), (1, [231, 0, 0, 232, 294, 234, 235, 295, 295, 237, 0, 238, 296, 297, 241]), (10, [242, 242, 0, 243, 298, 245, 246, 299, 299, 248, 0, 0, 300, 301, 251]), (6, [0, 0, 302, 302, 302, 302, 0, 302, 302, 302, 41, 42, 302, 302, 252]), (1, [231, 0, 0, 232, 294, 234, 235, 295, 295, 237, 0, 303, 296, 297, 241]), (10, [242, 242, 0, 243, 298, 245, 246, 299, 299, 248, 0, 0, 300, 301, 251]), (6, [0, 0, 252, 256, 257, 304, 0, 259, 259, 259, 260, 261, 262, 258, 304]), (9, [45, 0, 0, 215, 216, 288, 52, 218, 218, 0, 219, 220, 221, 217, 288]), (11, [222, 222, 0, 0, 289, 46, 224, 290, 290, 226, 222, 0, 291, 292, 49]), (6, [0, 0, 229, 229, 229, 305, 0, 229, 229, 229, 47, 48, 229, 229, 229]), (1, [231, 0, 0, 306, 294, 234, 235, 295, 295, 237, 0, 238, 296, 297, 241]), (10, [242, 242, 0, 307, 298, 245, 246, 299, 299, 248, 0, 0, 300, 301, 251]), (6, [0, 0, 302, 302, 302, 302, 0, 302, 302, 302, 50, 51, 302, 302, 265]), (1, [231, 0, 0, 306, 294, 234, 235, 295, 295, 237, 0, 303, 296, 297, 241]), (10, [242, 242, 0, 307, 298, 245, 246, 299, 299, 248, 0, 0, 300, 301, 251]), (6, [0, 0, 305, 256, 257, 304, 0, 259, 259, 259, 260, 261, 262, 258, 304]), (0, [0, 0, 54, 184, 58, 186, 308, 0, 60, 62, 189, 190, 191, 309, 310]), (12, [55, 311, 56, 311, 0, 0, 312, 311, 311, 311, 311, 311, 0, 313, 314]), (5, [0, 315, 199, 315, 199, 0, 0, 199, 199, 199, 315, 315, 315, 199, 199]), (11, [316, 316, 0, 0, 317, 318, 319, 320, 320, 321, 316, 0, 57, 322, 323]), (3, [324, 325, 326, 0, 0, 327, 328, 326, 326, 326, 325, 325, 0, 329, 330]), (12, [59, 331, 331, 331, 0, 0, 332, 331, 331, 331, 331, 331, 0, 333, 334]), (5, [0, 335, 199, 335, 199, 0, 0, 199, 199, 199, 335, 335, 335, 199, 199]), (9, [336, 0, 0, 337, 61, 338, 339, 340, 340, 0, 341, 342, 343, 344, 345]), (2, [346, 347, 0, 0, 0, 348, 349, 197, 197, 197, 347, 347, 350, 351, 352]), (9, [353, 0, 0, 354, 63, 355, 356, 340, 340, 0, 357, 358, 359, 360, 361]), (2, [362, 363, 0, 0, 0, 364, 365, 197, 197, 197, 363, 363, 366, 367, 368])]
private def br_2 : List (Nat × List Nat) := [(11, [369, 369, 0, 0, 65, 370, 371, 69, 70, 372, 369, 0, 373, 374, 375]), (0, [0, 0, 376, 184, 66, 186, 308, 0, 377, 378, 189, 190, 191, 309, 310]), (2, [67, 379, 0, 0, 0, 380, 381, 197, 197, 197, 379, 379, 382, 383, 384]), (12, [68, 331, 385, 385, 0, 0, 332, 385, 385, 385, 331, 331, 0, 333, 334]), (5, [0, 335, 199, 386, 199, 0, 0, 199, 199, 199, 335, 335, 386, 199, 199]), (0, [0, 0, 387, 388, 388, 186, 308, 0, 389, 390, 189, 190, 191, 309, 310]), (0, [0, 0, 387, 388, 388, 186, 308, 0, 71, 73, 189, 190, 191, 309, 310]), (9, [336, 0, 0, 337, 72, 338, 339, 391, 391, 0, 392, 393, 343, 344, 345]), (2, [394, 394, 0, 0, 0, 395, 396, 197, 197, 197, 397, 398, 399, 400, 401]), (9, [353, 0, 0, 354, 74, 355, 356, 391, 391, 0, 392, 393, 359, 360, 361]), (2, [394, 394, 0, 0, 0, 395, 396, 197, 197, 197, 397, 398, 399, 400, 401]), (0, [0, 0, 76, 184, 83, 186, 85, 0, 86, 89, 189, 190, 191, 402, 403]), (5, [0, 404, 77, 404, 80, 0, 0, 404, 404, 404, 404, 404, 404, 405, 406]), (12, [199, 199, 78, 199, 0, 0, 201, 311, 311, 202, 199, 199, 0, 407, 203]), (11, [222, 222, 0, 0, 385, 318, 224, 320, 320, 226, 222, 0, 79, 322, 323]), (3, [210, 210, 408, 0, 0, 409, 212, 408, 408, 213, 210, 210, 0, 410, 411]), (12, [199, 199, 81, 199, 0, 0, 201, 311, 311, 202, 199, 199, 0, 407, 203]), (11, [222, 222, 0, 0, 385, 318, 224, 320, 320, 226, 222, 0, 82, 322, 323]), (3, [210, 210, 408, 0, 0, 327, 212, 408, 408, 213, 210, 210, 0, 410, 411]), (5, [0, 412, 412, 412, 84, 0, 0, 412, 412, 412, 412, 412, 412, 413, 414]), (12, [199, 199, 331, 199, 0, 0, 201, 331, 331, 202, 199, 199, 0, 407, 203]), (5, [0, 192, 192, 192, 192, 0, 0, 192, 192, 192, 192, 192, 192, 192, 192]), (9, [336, 0, 0, 337, 87, 338, 88, 415, 415, 0, 341, 342, 343, 416, 417]), (2, [346, 347, 0, 0, 0, 348, 418, 419, 419, 419, 347, 347, 350, 420, 421]), (14, [422, 423, 205, 423, 205, 0, 0, 205, 205, 205, 423, 423, 423, 205, 0]), (9, [353, 0, 0, 354, 90, 355, 91, 415, 415, 0, 357, 358, 359, 424, 425]), (2, [362, 363, 0, 0, 0, 364, 426, 419, 419, 419, 363, 363, 366, 427, 428]), (14, [429, 430, 205, 430, 205, 0, 0, 205, 205, 205, 430, 430, 430, 205, 0]), (1, [431, 0, 0, 432, 93, 433, 434, 97, 98, 435, 0, 436, 437, 438, 439]), (0, [0, 0, 440, 184, 94, 186, 308, 0, 441, 442, 443, 444, 191, 309, 310]), (2, [95, 445, 0, 0, 0, 446, 447, 448, 448, 448, 449, 450, 451, 452, 453]), (12, [96, 331, 454, 454, 0, 0, 332, 454, 454, 454, 455, 456, 0, 333, 334])]
private def br_3 : List (Nat × List Nat) := [(5, [0, 335, 457, 457, 199, 0, 0, 457, 457, 457, 458, 459, 457, 199, 199]), (0, [0, 0, 460, 461, 462, 186, 308, 0, 463, 464, 465, 466, 191, 309, 310]), (0, [0, 0, 460, 461, 462, 186, 308, 0, 99, 101, 465, 466, 191, 309, 310]), (9, [336, 0, 0, 337, 100, 338, 339, 415, 415, 0, 341, 342, 343, 344, 345]), (2, [467, 467, 0, 0, 0, 468, 469, 197, 197, 197, 347, 347, 470, 471, 472]), (9, [353, 0, 0, 354, 102, 355, 356, 415, 415, 0, 357, 358, 359, 360, 361]), (2, [467, 467, 0, 0, 0, 468, 469, 197, 197, 197, 363, 363, 470, 471, 472]), (10, [473, 473, 0, 474, 104, 475, 476, 108, 109, 477, 0, 0, 478, 479, 480]), (0, [0, 0, 481, 184, 105, 186, 308, 0, 482, 483, 189, 484, 191, 309, 310]), (2, [106, 445, 0, 0, 0, 485, 447, 486, 486, 486, 445, 487, 488, 452, 453]), (12, [107, 331, 489, 489, 0, 0, 332, 489, 489, 489, 331, 490, 0, 333, 334]), (5, [0, 335, 491, 491, 199, 0, 0, 491, 491, 491, 335, 492, 491, 199, 199]), (0, [0, 0, 493, 494, 495, 186, 308, 0, 496, 497, 189, 498, 191, 309, 310]), (0, [0, 0, 493, 494, 495, 186, 308, 0, 110, 112, 189, 498, 191, 309, 310]), (9, [336, 0, 0, 337, 111, 338, 339, 415, 415, 0, 499, 342, 343, 344, 345]), (2, [500, 500, 0, 0, 0, 501, 502, 197, 197, 197, 503, 347, 504, 505, 506]), (9, [353, 0, 0, 354, 113, 355, 356, 415, 415, 0, 499, 358, 359, 360, 361]), (2, [500, 500, 0, 0, 0, 501, 502, 197, 197, 197, 503, 363, 504, 505, 506]), (3, [507, 507, 115, 0, 0, 508, 509, 120, 121, 510, 507, 507, 0, 511, 512]), (11, [369, 369, 0, 0, 513, 370, 371, 116, 117, 372, 369, 0, 326, 374, 375]), (0, [0, 0, 514, 514, 515, 186, 308, 0, 516, 517, 189, 190, 518, 309, 310]), (0, [0, 0, 514, 514, 515, 186, 308, 0, 118, 119, 189, 190, 518, 309, 310]), (9, [336, 0, 0, 337, 519, 338, 339, 520, 520, 0, 521, 522, 519, 344, 345]), (9, [353, 0, 0, 354, 519, 355, 356, 520, 520, 0, 521, 522, 519, 360, 361]), (0, [0, 0, 325, 184, 515, 186, 308, 0, 523, 524, 189, 190, 518, 309, 310]), (0, [0, 0, 325, 184, 515, 186, 308, 0, 122, 124, 189, 190, 518, 309, 310]), (9, [336, 0, 0, 525, 123, 338, 339, 415, 415, 0, 526, 527, 343, 344, 345]), (2, [528, 528, 0, 0, 0, 529, 530, 419, 419, 419, 531, 532, 350, 533, 534]), (9, [353, 0, 0, 525, 535, 355, 356, 415, 415, 0, 526, 527, 536, 360, 361]), (0, [0, 0, 126, 184, 130, 186, 132, 0, 133, 137, 189, 190, 191, 537, 141]), (12, [127, 311, 128, 311, 0, 0, 312, 311, 311, 311, 311, 311, 0, 313, 314]), (5, [0, 315, 199, 315, 199, 0, 0, 199, 199, 199, 315, 315, 315, 199, 199])]
private def br_4 : List (Nat × List Nat) := [(11, [316, 316, 0, 0, 385, 318, 319, 320, 320, 321, 316, 0, 129, 322, 323]), (3, [324, 325, 408, 0, 0, 327, 538, 408, 408, 408, 325, 325, 0, 539, 540]), (12, [131, 331, 331, 331, 0, 0, 332, 331, 331, 331, 331, 331, 0, 333, 334]), (5, [0, 335, 199, 335, 199, 0, 0, 199, 199, 199, 335, 335, 335, 199, 199]), (5, [0, 192, 192, 192, 192, 0, 0, 192, 192, 192, 192, 192, 192, 192, 192]), (9, [336, 0, 0, 337, 134, 338, 135, 415, 415, 0, 341, 342, 343, 541, 136]), (2, [346, 347, 0, 0, 0, 348, 418, 419, 419, 419, 347, 347, 350, 542, 543]), (14, [544, 423, 205, 423, 205, 0, 0, 205, 205, 205, 423, 423, 423, 205, 0]), (13, [545, 546, 273, 546, 273, 0, 547, 273, 273, 273, 546, 546, 546, 0, 0]), (9, [353, 0, 0, 354, 138, 355, 139, 415, 415, 0, 357, 358, 359, 548, 140]), (2, [362, 363, 0, 0, 0, 364, 426, 419, 419, 419, 363, 363, 366, 549, 550]), (14, [551, 430, 205, 430, 205, 0, 0, 205, 205, 205, 430, 430, 430, 205, 0]), (13, [552, 553, 273, 553, 273, 0, 554, 273, 273, 273, 553, 553, 553, 0, 0]), (13, [142, 276, 273, 276, 273, 0, 277, 273, 273, 273, 276, 276, 276, 0, 0]), (12, [143, 278, 278, 278, 0, 0, 555, 278, 278, 278, 278, 278, 0, 144, 145]), (5, [0, 275, 199, 275, 199, 0, 0, 199, 199, 199, 275, 275, 275, 199, 199]), (5, [0, 275, 272, 275, 272, 0, 0, 272, 272, 272, 275, 275, 275, 275, 272]), (14, [281, 146, 205, 282, 205, 0, 0, 205, 205, 205, 283, 284, 285, 205, 0]), (5, [0, 275, 556, 275, 556, 0, 0, 556, 556, 556, 275, 275, 275, 556, 147]), (2, [148, 279, 0, 0, 0, 557, 280, 419, 419, 419, 279, 279, 558, 167, 557]), (3, [210, 210, 286, 0, 0, 149, 212, 286, 286, 213, 210, 210, 0, 287, 158]), (9, [150, 0, 0, 215, 216, 288, 157, 218, 218, 0, 219, 220, 221, 217, 288]), (11, [222, 222, 0, 0, 559, 151, 224, 290, 290, 226, 222, 0, 560, 292, 154]), (6, [0, 0, 229, 229, 229, 293, 0, 229, 229, 229, 152, 153, 229, 229, 229]), (1, [231, 0, 0, 232, 561, 234, 235, 295, 295, 237, 0, 238, 562, 297, 241]), (10, [242, 242, 0, 243, 563, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251]), (6, [0, 0, 302, 302, 302, 302, 0, 302, 302, 302, 155, 156, 302, 302, 252]), (1, [231, 0, 0, 232, 561, 234, 235, 295, 295, 237, 0, 303, 562, 297, 241]), (10, [242, 242, 0, 243, 563, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251]), (6, [0, 0, 252, 256, 257, 304, 0, 259, 259, 259, 260, 261, 262, 258, 304]), (9, [159, 0, 0, 215, 216, 288, 166, 218, 218, 0, 219, 220, 221, 217, 288]), (11, [222, 222, 0, 0, 559, 160, 224, 290, 290, 226, 222, 0, 560, 292, 163])]
private def br_5 : List (Nat × List Nat) := [(6, [0, 0, 229, 229, 229, 305, 0, 229, 229, 229, 161, 162, 229, 229, 229]), (1, [231, 0, 0, 306, 561, 234, 235, 295, 295, 237, 0, 238, 562, 297, 241]), (10, [242, 242, 0, 307, 563, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251]), (6, [0, 0, 302, 302, 302, 302, 0, 302, 302, 302, 164, 165, 302, 302, 265]), (1, [231, 0, 0, 306, 561, 234, 235, 295, 295, 237, 0, 303, 562, 297, 241]), (10, [242, 242, 0, 307, 563, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251]), (6, [0, 0, 305, 256, 257, 304, 0, 259, 259, 259, 260, 261, 262, 258, 304]), (3, [210, 210, 286, 0, 0, 168, 212, 286, 286, 213, 210, 210, 0, 287, 175]), (11, [222, 222, 0, 0, 559, 169, 224, 290, 290, 226, 222, 0, 560, 292, 172]), (6, [0, 0, 229, 229, 229, 565, 0, 229, 229, 229, 170, 171, 229, 229, 229]), (1, [231, 0, 0, 232, 566, 234, 235, 295, 295, 237, 0, 238, 562, 297, 241]), (10, [242, 242, 0, 243, 567, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251]), (6, [0, 0, 302, 302, 302, 302, 0, 302, 302, 302, 173, 174, 302, 302, 252]), (1, [231, 0, 0, 232, 566, 234, 235, 295, 295, 237, 0, 303, 562, 297, 241]), (10, [242, 242, 0, 243, 567, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251]), (11, [222, 222, 0, 0, 559, 176, 224, 290, 290, 226, 222, 0, 560, 292, 179]), (6, [0, 0, 229, 229, 229, 305, 0, 229, 229, 229, 177, 178, 229, 229, 229]), (1, [231, 0, 0, 306, 566, 234, 235, 295, 295, 237, 0, 238, 562, 297, 241]), (10, [242, 242, 0, 307, 567, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251]), (6, [0, 0, 302, 302, 302, 302, 0, 302, 302, 302, 180, 181, 302, 302, 568]), (1, [231, 0, 0, 306, 566, 234, 235, 295, 295, 237, 0, 303, 562, 297, 241]), (10, [242, 242, 0, 307, 567, 245, 246, 299, 299, 248, 0, 0, 564, 301, 251])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(7211, 916), (21, 8170), (4137, 28630), (17, 8174), (33, 32734), (277, 7402), (533, 7402), (7209, 25558), (6185, 26582), (4129, 28638), (65, 32702), (24641, 8126), (8225, 3974), (3099, 25508), (8225, 4038), (3099, 900), (3099, 29604), (7179, 25524), (8225, 8078), (7243, 25524), (7691, 25012), (23627, 9140), (24577, 8190), (7211, 25492), (28681, 4086), (31753, 1014), (30729, 2038), (28673, 4094), (3083, 25524), (8225, 3982), (3147, 25524), (3595, 25012)]
private def lf_1 : List (Nat × Nat) := [(19467, 9140), (7, 29624), (7, 25520), (7, 25504), (7, 896), (7, 32696), (7, 31672), (7, 29616), (3075, 29628), (3091, 29612), (3139, 29628), (8225, 3970), (3587, 29116), (7187, 25516), (19459, 13244), (3107, 29660), (31755, 1012), (3, 32764), (43, 28628), (19, 32748), (35, 32732), (67, 29628), (8225, 898), (515, 32252), (2083, 30684), (4115, 28652), (24579, 8188), (16387, 16380), (1027, 31740), (1067, 27604), (1043, 31724), (1059, 31708)]
private def lf_2 : List (Nat × Nat) := [(1091, 29628), (8225, 1922), (1539, 31228), (5139, 27628), (25603, 7164), (17411, 15356), (3115, 25556), (27651, 5116), (3115, 29652), (2091, 26580), (7, 29688), (7, 25584), (7, 25568), (7, 960), (7, 32760), (7, 31736), (7, 29680), (4139, 28628), (5163, 27604), (7211, 25556), (27659, 5108), (6187, 26580), (3099, 17316), (3099, 21412), (8225, 24526), (8193, 24574), (15371, 17332), (7211, 9108), (15435, 17332), (16449, 16318), (16417, 16286), (16417, 16350)]
private def lf_3 : List (Nat × Nat) := [(16417, 8078), (16417, 3974), (16417, 4038), (16385, 16382), (20489, 12278), (23561, 9206), (22537, 10230), (20481, 12286), (16417, 3982), (11275, 17332), (7, 17312), (3091, 21420), (16417, 3970), (7187, 17324), (11267, 21436), (23563, 9204), (19, 24556), (16417, 898), (4115, 20460), (8195, 24572), (1043, 23532), (16417, 1922), (5139, 19436), (9219, 23548), (19459, 13308), (18435, 14332), (7, 17376), (19467, 9204), (16395, 12276), (17419, 11252), (65, 8094), (8225, 8094)]
private def lf_4 : List (Nat × Nat) := [(16417, 8094), (53, 8074), (53, 8138), (53, 32714), (53, 24522), (24661, 8106), (3075, 5004), (3091, 5004), (3107, 5004), (3139, 5004), (4109, 3970), (3587, 4492), (11299, 5004), (19491, 5004), (13, 32754), (53, 3978), (7187, 908), (45, 32722), (77, 8082), (8237, 8082), (16429, 8082), (49, 8078), (49, 8142), (49, 32718), (49, 24526), (24657, 8110), (769, 31998), (4905, 27862), (801, 31966), (833, 7326), (23, 896), (7977, 24790)]
private def lf_5 : List (Nat × Nat) := [(6953, 25814), (4897, 27870), (8993, 7326), (17185, 7326), (261, 31994), (817, 3206), (293, 31962), (325, 7322), (4389, 27866), (8485, 7322), (16677, 7322), (513, 32254), (4649, 28118), (545, 32222), (577, 7582), (7721, 25046), (6697, 26070), (4641, 28126), (8737, 7582), (16929, 7582), (517, 31994), (561, 3462), (549, 31962), (581, 7322), (4645, 27866), (8741, 7322), (16933, 7322), (3075, 5020), (3107, 5020), (3139, 5020), (3587, 4508), (7203, 924)]
private def lf_6 : List (Nat × Nat) := [(11299, 5020), (19491, 5020), (4141, 28626), (4397, 27858), (4653, 27858), (25, 3974), (25, 4070), (25, 4038), (25, 8166), (25, 28646), (25, 20454), (3123, 5004), (27731, 5036), (29, 3970), (25, 3970), (285, 3202), (541, 3202), (31, 896), (31, 3968), (31, 2944), (7, 5016), (39, 5016), (71, 5016), (1031, 5016), (2055, 5016), (4135, 920), (8231, 5016), (16423, 5016), (8225, 8158), (16417, 8158), (85, 8106), (85, 32682)]
private def lf_7 : List (Nat × Nat) := [(85, 24490), (31819, 948), (7203, 908), (7251, 940), (27723, 948), (19531, 9140), (81, 8110), (81, 32686), (81, 24494), (63, 896), (8993, 7390), (17185, 7390), (817, 3270), (3131, 900), (8485, 7386), (16677, 7386), (24853, 7402), (833, 31902), (8737, 7646), (16929, 7646), (561, 3526), (8741, 7386), (16933, 7386), (25109, 7402), (577, 32158), (3, 8092), (4139, 3988), (35, 8092), (67, 8092), (515, 7580), (6187, 1940), (4131, 3996)]
private def lf_8 : List (Nat × Nat) := [(8227, 8092), (16419, 8092), (4141, 25554), (4397, 24786), (4653, 24786), (5165, 25554), (6189, 25554), (49, 3974), (3097, 998), (49, 4038), (51, 900), (51, 3972), (51, 2948), (3097, 5094), (49, 28614), (49, 20422), (51, 5004), (51, 8076), (51, 7052), (24659, 5036), (24659, 8108), (24659, 7084), (61, 898), (57, 898), (49, 898), (317, 130), (573, 130), (1045, 898), (2109, 898), (7, 8088), (39, 8088), (71, 8088)]
private def lf_9 : List (Nat × Nat) := [(4135, 3992), (8231, 8088), (16423, 8088), (1027, 7068), (5163, 2964), (1059, 7068), (1091, 7068), (1539, 6556), (5155, 2972), (9251, 7068), (17443, 7068), (4141, 26578), (4397, 25810), (4653, 25810), (6189, 26578), (2073, 2022), (1075, 900), (1075, 2948), (2073, 6118), (1075, 5004), (1075, 7052), (25683, 5036), (25683, 7084), (61, 1922), (57, 1922), (49, 1922), (317, 1154), (573, 1154), (2069, 1922), (63, 1920), (7, 7064), (39, 7064)]
private def lf_10 : List (Nat × Nat) := [(71, 7064), (1031, 7064), (4135, 2968), (8231, 7064), (16423, 7064), (3083, 5012), (3115, 5012), (3147, 5012), (3595, 4500), (11307, 5012), (19499, 5012), (3123, 908), (13, 3970), (49, 3982), (269, 3202), (525, 3202), (4113, 3982), (15, 5008), (15, 896), (15, 3968), (15, 2944), (309, 3210), (565, 3210), (55, 904), (55, 3976), (55, 2952), (7, 5008), (39, 5008), (71, 5008), (1031, 5008), (2055, 5008), (8231, 5008)]
private def lf_11 : List (Nat × Nat) := [(16423, 5008), (561, 3470), (4625, 3470), (8225, 24542), (53, 4042), (8237, 24530), (53, 20426), (8993, 23774), (8485, 23770), (817, 19654), (16661, 7402), (8469, 7402), (17185, 15518), (17185, 15582), (8737, 24030), (8741, 23770), (561, 19910), (16917, 7402), (8725, 7402), (16929, 15774), (16929, 15838), (16417, 8142), (23563, 9140), (11291, 17316), (11291, 21412), (11283, 21420), (15379, 17324), (51, 24524), (4131, 28636), (1075, 23500), (5155, 27612), (19483, 9188)]
private def lf_12 : List (Nat × Nat) := [(51, 32716), (1075, 31692), (3131, 25540)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 182 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 182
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

private def g_s1 : Graph := extend g_0 4 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 0 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 0 13

private def g_s3 : Graph := extend g_s2 5 13

private def g_s4 : Graph := extend g_s3 2 0

private def g_s5 : Graph := extend g_s4 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 7 (extend g_s5 14 1) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24577) (b := 8190) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_1
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 28681) (b := 4086) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 31753) (b := 1014) sub' (by decide)
  · exact good_sound (a := 30729) (b := 2038) sub' (by decide)
  · exact good_sound (a := 28673) (b := 4094) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact good_sound (a := 8225) (b := 8078) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7243) (b := 25524) sub' (by decide)
  · exact good_sound (a := 8225) (b := 8078) sub' (by decide)
  · exact good_sound (a := 8225) (b := 8078) sub' (by decide)
  · exact good_sound (a := 7691) (b := 25012) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 23627) (b := 9140) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 8225) (b := 3974) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3099) (b := 25508) sub' (by decide)
  · exact good_sound (a := 8225) (b := 4038) sub' (by decide)
  · exact good_sound (a := 3099) (b := 900) sub' (by decide)
  · exact good_sound (a := 3099) (b := 900) sub' (by decide)
  · exact good_sound (a := 3099) (b := 900) sub' (by decide)
  · exact good_sound (a := 8225) (b := 3974) sub' (by decide)
  · exact good_sound (a := 8225) (b := 3974) sub' (by decide)
  · exact good_sound (a := 3099) (b := 29604) sub' (by decide)
  · exact good_sound (a := 3099) (b := 25508) sub' (by decide)
  · exact good_sound (a := 3099) (b := 25508) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 26 (extend g_s2 5 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact node_3 deg sub'
  · exact sound deg 4 26 _ sub' cert_2

private def g_s6 : Graph := extend g_s1 0 14

private def g_s7 : Graph := extend g_s6 5 14

private def g_s8 : Graph := extend g_s7 13 0

private def g_s9 : Graph := extend g_s8 12 14

private def g_s10 : Graph := extend g_s9 2 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 34 (extend g_s10 14 1) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16385) (b := 16382) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_3
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 20489) (b := 12278) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 23561) (b := 9206) sub' (by decide)
  · exact good_sound (a := 22537) (b := 10230) sub' (by decide)
  · exact good_sound (a := 20481) (b := 12286) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact absurd rfl hne

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_10 deg sub'
  · exact good_sound (a := 16417) (b := 3974) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3099) (b := 17316) sub' (by decide)
  · exact good_sound (a := 16417) (b := 4038) sub' (by decide)
  · exact good_sound (a := 3099) (b := 900) sub' (by decide)
  · exact good_sound (a := 3099) (b := 900) sub' (by decide)
  · exact good_sound (a := 3099) (b := 900) sub' (by decide)
  · exact good_sound (a := 16417) (b := 3974) sub' (by decide)
  · exact good_sound (a := 16417) (b := 3974) sub' (by decide)
  · exact good_sound (a := 3099) (b := 21412) sub' (by decide)
  · exact good_sound (a := 3099) (b := 25508) sub' (by decide)
  · exact good_sound (a := 3099) (b := 17316) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7243) (b := 25524) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 7691) (b := 25012) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact good_sound (a := 7179) (b := 25524) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15371) (b := 17332) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16417) (b := 16350) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact node_7 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 21) (b := 8170) sub' (by decide)
  · exact good_sound (a := 4137) (b := 28630) sub' (by decide)
  · exact good_sound (a := 17) (b := 8174) sub' (by decide)
  · exact good_sound (a := 33) (b := 32734) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 277) (b := 7402) sub' (by decide)
  · exact good_sound (a := 533) (b := 7402) sub' (by decide)
  · exact good_sound (a := 7209) (b := 25558) sub' (by decide)
  · exact good_sound (a := 6185) (b := 26582) sub' (by decide)
  · exact good_sound (a := 4129) (b := 28638) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_6 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 53 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 64 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 75 (extend g_0 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 92 (extend g_0 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 103 (extend g_0 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 114 (extend g_0 4 12) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_0 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 126 (extend g_s11 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 130 (extend g_s11 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 132 (extend g_s11 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 133 (extend g_s11 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 137 (extend g_s11 0 9) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 0 14

private def g_s13 : Graph := extend g_s12 13 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 143 (extend g_s13 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 144 (extend g_s13 12 13) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 12 14

private def g_s15 : Graph := extend g_s14 14 1

private def g_s16 : Graph := extend g_s15 5 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 148 (extend g_s16 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 5 167 (extend g_s16 2 13) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 148 _ sub' cert_17
  · exact good_sound (a := 16417) (b := 3974) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11291) (b := 17316) sub' (by decide)
  · exact good_sound (a := 16417) (b := 4038) sub' (by decide)
  · exact good_sound (a := 3131) (b := 900) sub' (by decide)
  · exact good_sound (a := 3131) (b := 900) sub' (by decide)
  · exact good_sound (a := 3131) (b := 900) sub' (by decide)
  · exact good_sound (a := 16417) (b := 3974) sub' (by decide)
  · exact good_sound (a := 16417) (b := 3974) sub' (by decide)
  · exact good_sound (a := 11291) (b := 21412) sub' (by decide)
  · exact sound deg 5 167 _ sub' cert_18
  · exact good_sound (a := 11291) (b := 17316) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 23563) (b := 9140) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 23563) (b := 9140) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 23563) (b := 9140) sub' (by decide)
  · exact good_sound (a := 23563) (b := 9140) sub' (by decide)
  · exact good_sound (a := 23563) (b := 9140) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 16449) (b := 16318) sub' (by decide)
  · exact good_sound (a := 23563) (b := 9140) sub' (by decide)
  · exact node_16 deg sub'

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16385) (b := 16382) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 20489) (b := 12278) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact good_sound (a := 23561) (b := 9206) sub' (by decide)
  · exact good_sound (a := 22537) (b := 10230) sub' (by decide)
  · exact good_sound (a := 20481) (b := 12286) sub' (by decide)
  · exact good_sound (a := 7211) (b := 25492) sub' (by decide)
  · exact absurd rfl hne

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 143 _ sub' cert_15
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16417) (b := 8142) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16417) (b := 8078) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 144 _ sub' cert_16
  · exact node_14 deg sub'

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_13 deg sub'
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16417) (b := 16350) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 7211) (b := 9108) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact good_sound (a := 16417) (b := 16286) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 126 _ sub' cert_10
  · exact good_sound (a := 4137) (b := 28630) sub' (by decide)
  · exact sound deg 3 130 _ sub' cert_11
  · exact good_sound (a := 33) (b := 32734) sub' (by decide)
  · exact sound deg 2 132 _ sub' cert_12
  · exact absurd (by decide) hn
  · exact sound deg 3 133 _ sub' cert_13
  · exact sound deg 3 137 _ sub' cert_14
  · exact good_sound (a := 7209) (b := 25558) sub' (by decide)
  · exact good_sound (a := 6185) (b := 26582) sub' (by decide)
  · exact good_sound (a := 4129) (b := 28638) sub' (by decide)
  · exact good_sound (a := 8225) (b := 24542) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact sound deg 5 53 _ sub' cert_4
  · exact good_sound (a := 7211) (b := 916) sub' (by decide)
  · exact sound deg 6 64 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 75 _ sub' cert_6
  · exact good_sound (a := 7211) (b := 916) sub' (by decide)
  · exact good_sound (a := 7211) (b := 916) sub' (by decide)
  · exact good_sound (a := 7211) (b := 916) sub' (by decide)
  · exact sound deg 6 92 _ sub' cert_7
  · exact sound deg 6 103 _ sub' cert_8
  · exact sound deg 5 114 _ sub' cert_9
  · exact absurd (by decide) hn
  · exact node_11 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30208

theorem PEqualNP.Outside.L_lib_30208 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30208.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
