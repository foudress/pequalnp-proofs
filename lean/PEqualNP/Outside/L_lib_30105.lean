import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30105

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [5, 11], [3, 8], [4, 10], [0, 5], [6, 7], [7, 12], [2, 13], [3, 9], [3, 4], [0, 4], [5, 6], [2, 7], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [1, 136, 136, 0, 0, 3, 136, 87, 136, 0, 111, 136, 136, 113]), (0, [0, 0, 137, 138, 2, 0, 139, 140, 141, 142, 143, 144, 145, 146]), (10, [0, 147, 147, 147, 0, 147, 147, 147, 147, 147, 0, 147, 147, 147]), (0, [0, 0, 4, 148, 149, 0, 7, 150, 29, 51, 143, 73, 78, 151]), (13, [5, 152, 0, 0, 153, 152, 152, 152, 154, 155, 6, 152, 152, 0]), (10, [0, 156, 157, 156, 0, 156, 156, 156, 157, 157, 0, 156, 156, 156]), (3, [158, 159, 158, 0, 0, 159, 160, 159, 161, 162, 0, 163, 164, 159]), (12, [165, 166, 0, 167, 168, 8, 166, 0, 27, 28, 169, 166, 0, 170]), (4, [0, 171, 171, 9, 0, 0, 171, 12, 171, 171, 13, 171, 171, 25]), (5, [172, 173, 174, 10, 175, 0, 0, 0, 176, 177, 178, 173, 179, 11]), (13, [180, 181, 0, 0, 182, 180, 181, 181, 183, 184, 185, 181, 181, 0]), (7, [186, 187, 0, 188, 188, 186, 187, 0, 189, 190, 191, 187, 187, 0]), (5, [172, 173, 174, 192, 175, 0, 0, 0, 176, 177, 178, 173, 179, 193]), (11, [14, 194, 195, 196, 197, 0, 0, 198, 199, 200, 197, 0, 24, 201]), (1, [15, 0, 202, 203, 204, 0, 19, 205, 206, 207, 204, 0, 23, 208]), (5, [172, 173, 174, 16, 175, 0, 0, 0, 176, 177, 17, 173, 179, 18]), (13, [180, 181, 0, 0, 182, 180, 181, 181, 183, 184, 209, 181, 181, 0]), (3, [210, 211, 211, 0, 0, 210, 211, 211, 211, 211, 0, 211, 211, 211]), (7, [186, 187, 0, 188, 212, 186, 187, 0, 189, 190, 212, 187, 187, 0]), (5, [172, 173, 174, 20, 175, 0, 0, 0, 176, 177, 21, 213, 179, 22]), (13, [180, 181, 0, 0, 182, 180, 181, 181, 183, 184, 209, 181, 181, 0]), (3, [210, 211, 211, 0, 0, 210, 211, 211, 211, 211, 0, 211, 211, 211]), (7, [186, 187, 0, 188, 212, 186, 187, 0, 189, 190, 212, 214, 187, 0]), (6, [215, 216, 217, 218, 219, 220, 0, 0, 221, 222, 219, 223, 0, 224]), (6, [215, 216, 225, 218, 219, 226, 0, 0, 227, 228, 219, 216, 0, 224]), (5, [172, 173, 174, 192, 175, 0, 0, 0, 176, 177, 178, 173, 179, 26]), (7, [229, 187, 0, 230, 231, 229, 187, 0, 232, 233, 234, 187, 187, 0]), (2, [235, 236, 0, 0, 237, 238, 236, 238, 0, 239, 240, 236, 236, 238]), (8, [241, 242, 242, 0, 243, 244, 242, 244, 0, 0, 245, 242, 242, 244]), (2, [30, 236, 0, 0, 246, 247, 236, 247, 0, 248, 50, 236, 236, 247]), (10, [0, 249, 249, 249, 0, 249, 249, 249, 31, 47, 0, 249, 249, 249]), (12, [32, 250, 0, 251, 252, 253, 250, 0, 251, 251, 251, 250, 0, 254])]
private def br_1 : List (Nat × List Nat) := [(6, [33, 255, 40, 256, 257, 258, 0, 0, 256, 256, 256, 255, 0, 259]), (11, [34, 260, 261, 262, 39, 0, 0, 263, 262, 262, 262, 0, 264, 265]), (13, [157, 266, 0, 0, 267, 157, 266, 157, 35, 268, 38, 266, 266, 0]), (4, [0, 171, 171, 183, 0, 0, 171, 36, 171, 171, 183, 171, 171, 37]), (5, [172, 269, 270, 192, 271, 0, 0, 0, 176, 177, 178, 269, 179, 193]), (7, [229, 272, 0, 230, 273, 229, 272, 0, 232, 233, 234, 272, 272, 0]), (3, [274, 275, 275, 0, 0, 276, 275, 276, 275, 275, 0, 275, 275, 276]), (4, [0, 277, 278, 279, 0, 0, 171, 280, 279, 279, 279, 277, 226, 281]), (11, [41, 282, 283, 284, 46, 0, 0, 285, 284, 284, 284, 0, 286, 287]), (13, [157, 266, 0, 0, 267, 157, 266, 157, 42, 268, 45, 266, 288, 0]), (4, [0, 171, 171, 183, 0, 0, 171, 43, 171, 171, 183, 171, 171, 44]), (5, [172, 269, 270, 192, 271, 0, 0, 0, 176, 177, 178, 269, 179, 193]), (7, [229, 272, 0, 230, 273, 229, 272, 0, 232, 233, 234, 272, 289, 0]), (3, [274, 275, 275, 0, 0, 276, 275, 276, 275, 275, 0, 275, 275, 276]), (4, [0, 290, 195, 291, 0, 0, 171, 292, 291, 291, 291, 290, 293, 294]), (12, [48, 250, 0, 295, 252, 253, 250, 0, 251, 295, 295, 250, 0, 296]), (13, [157, 266, 0, 0, 267, 157, 266, 157, 49, 297, 298, 266, 266, 0]), (8, [299, 242, 242, 0, 300, 301, 242, 301, 0, 0, 302, 242, 242, 301]), (3, [303, 276, 276, 0, 0, 276, 276, 304, 303, 305, 0, 276, 276, 306]), (10, [0, 307, 307, 307, 0, 307, 307, 307, 307, 52, 0, 307, 307, 307]), (3, [53, 308, 308, 0, 0, 308, 308, 308, 308, 63, 0, 308, 308, 308]), (8, [54, 309, 309, 0, 310, 311, 309, 311, 0, 0, 312, 309, 309, 311]), (13, [157, 313, 0, 0, 267, 157, 313, 157, 301, 55, 314, 313, 313, 0]), (2, [56, 315, 0, 0, 316, 317, 315, 317, 0, 60, 318, 315, 315, 317]), (12, [57, 250, 0, 295, 319, 320, 250, 0, 251, 295, 295, 250, 0, 296]), (4, [0, 321, 321, 184, 0, 0, 321, 58, 321, 321, 210, 321, 321, 59]), (5, [172, 322, 323, 324, 271, 0, 0, 0, 325, 177, 178, 322, 179, 326]), (7, [229, 327, 0, 328, 273, 229, 327, 0, 329, 233, 234, 327, 327, 0]), (4, [0, 321, 321, 184, 0, 0, 321, 61, 321, 321, 210, 321, 321, 62]), (5, [172, 322, 330, 324, 271, 0, 0, 0, 325, 177, 178, 322, 331, 326]), (7, [229, 327, 0, 328, 273, 229, 327, 0, 329, 233, 234, 327, 327, 0]), (8, [64, 242, 242, 0, 310, 311, 242, 311, 0, 0, 312, 242, 242, 311])]
private def br_2 : List (Nat × List Nat) := [(13, [157, 313, 0, 0, 267, 157, 313, 157, 301, 65, 275, 313, 313, 0]), (2, [66, 332, 0, 0, 316, 317, 332, 317, 0, 70, 318, 332, 332, 317]), (12, [67, 250, 0, 295, 319, 320, 250, 0, 251, 295, 295, 250, 0, 296]), (4, [0, 184, 184, 184, 0, 0, 184, 68, 184, 171, 184, 184, 184, 69]), (5, [172, 322, 323, 192, 271, 0, 0, 0, 325, 177, 178, 322, 179, 333]), (7, [229, 327, 0, 230, 273, 229, 327, 0, 329, 233, 234, 327, 327, 0]), (4, [0, 184, 184, 184, 0, 0, 184, 71, 184, 171, 184, 184, 184, 72]), (5, [172, 322, 334, 192, 271, 0, 0, 0, 325, 177, 178, 322, 335, 333]), (7, [229, 327, 0, 230, 273, 229, 327, 0, 329, 233, 234, 327, 327, 0]), (12, [336, 166, 0, 337, 338, 74, 166, 0, 76, 77, 339, 166, 0, 340]), (11, [341, 194, 342, 343, 344, 0, 0, 345, 346, 347, 348, 0, 75, 349]), (6, [350, 216, 351, 352, 353, 354, 0, 0, 355, 356, 357, 216, 0, 358]), (2, [359, 236, 0, 0, 360, 361, 236, 361, 0, 362, 363, 236, 236, 361]), (8, [364, 242, 242, 0, 365, 366, 242, 366, 0, 0, 367, 242, 242, 366]), (12, [368, 166, 0, 369, 370, 79, 166, 0, 85, 86, 371, 166, 0, 372]), (13, [80, 373, 0, 0, 374, 373, 373, 373, 375, 376, 81, 373, 82, 0]), (10, [0, 157, 157, 157, 0, 377, 157, 377, 157, 157, 0, 157, 157, 377]), (3, [164, 275, 275, 0, 0, 378, 275, 378, 275, 275, 0, 275, 275, 378]), (5, [379, 380, 381, 181, 382, 0, 0, 0, 383, 384, 385, 380, 83, 84]), (4, [0, 179, 179, 179, 0, 0, 179, 179, 179, 179, 179, 179, 171, 179]), (7, [386, 387, 0, 388, 389, 390, 387, 0, 391, 392, 393, 387, 187, 0]), (2, [394, 236, 0, 0, 395, 396, 236, 396, 0, 397, 398, 236, 236, 396]), (8, [399, 242, 242, 0, 400, 401, 242, 401, 0, 0, 402, 242, 242, 401]), (0, [0, 0, 88, 148, 149, 0, 97, 140, 98, 99, 143, 100, 106, 151]), (12, [89, 403, 0, 404, 405, 403, 403, 0, 406, 407, 408, 403, 0, 409]), (5, [410, 411, 90, 412, 413, 0, 0, 0, 414, 415, 416, 411, 417, 418]), (6, [91, 419, 94, 420, 421, 419, 0, 0, 422, 423, 424, 419, 0, 425]), (13, [92, 152, 0, 0, 153, 152, 152, 152, 154, 155, 93, 152, 152, 0]), (10, [0, 156, 157, 156, 0, 156, 156, 156, 157, 157, 0, 156, 156, 156]), (3, [158, 159, 158, 0, 0, 159, 426, 159, 161, 162, 0, 427, 164, 159]), (13, [95, 152, 0, 0, 153, 152, 152, 152, 154, 155, 96, 152, 152, 0]), (10, [0, 156, 157, 156, 0, 156, 156, 156, 157, 157, 0, 156, 156, 156])]
private def br_3 : List (Nat × List Nat) := [(3, [158, 159, 158, 0, 0, 159, 426, 159, 161, 162, 0, 427, 164, 159]), (5, [410, 173, 428, 429, 430, 0, 0, 0, 431, 432, 433, 173, 434, 435]), (13, [436, 266, 0, 0, 437, 266, 266, 266, 436, 297, 438, 266, 266, 0]), (13, [439, 440, 0, 0, 441, 440, 440, 440, 436, 439, 442, 440, 440, 0]), (5, [410, 443, 444, 429, 430, 0, 0, 0, 445, 446, 433, 101, 447, 435]), (12, [336, 166, 0, 337, 338, 102, 166, 0, 104, 105, 339, 166, 0, 340]), (11, [341, 194, 448, 343, 344, 0, 0, 448, 448, 448, 348, 0, 103, 448]), (6, [449, 216, 450, 451, 452, 449, 0, 0, 453, 454, 455, 216, 0, 456]), (2, [359, 236, 0, 0, 360, 361, 236, 361, 0, 362, 363, 236, 236, 361]), (8, [364, 242, 242, 0, 365, 366, 242, 366, 0, 0, 367, 242, 242, 366]), (5, [410, 380, 457, 429, 430, 0, 0, 0, 458, 459, 433, 380, 107, 435]), (6, [108, 216, 460, 461, 462, 463, 0, 0, 464, 465, 466, 216, 0, 467]), (12, [368, 166, 0, 468, 469, 417, 166, 0, 109, 110, 470, 166, 0, 471]), (2, [394, 236, 0, 0, 395, 396, 236, 472, 0, 473, 398, 236, 236, 472]), (8, [399, 242, 242, 0, 400, 401, 242, 474, 0, 0, 402, 242, 242, 474]), (0, [0, 0, 475, 138, 112, 0, 476, 140, 477, 478, 143, 479, 480, 146]), (10, [0, 147, 147, 147, 0, 147, 147, 147, 147, 147, 0, 147, 147, 147]), (0, [0, 0, 114, 148, 149, 0, 115, 140, 117, 118, 143, 119, 130, 146]), (7, [481, 482, 0, 483, 484, 482, 482, 0, 485, 486, 487, 482, 482, 0]), (5, [410, 173, 428, 429, 430, 0, 0, 0, 431, 432, 433, 173, 434, 116]), (7, [481, 187, 0, 488, 489, 481, 187, 0, 490, 491, 492, 187, 187, 0]), (13, [493, 266, 0, 0, 437, 266, 266, 266, 493, 297, 494, 266, 266, 0]), (13, [495, 440, 0, 0, 441, 440, 440, 440, 493, 495, 496, 440, 440, 0]), (5, [410, 443, 444, 429, 430, 0, 0, 0, 445, 446, 433, 120, 447, 129]), (7, [481, 497, 0, 488, 489, 481, 121, 0, 498, 499, 492, 122, 127, 0]), (11, [341, 500, 501, 343, 344, 0, 0, 502, 501, 501, 348, 0, 503, 501]), (12, [336, 166, 0, 337, 338, 123, 166, 0, 125, 126, 339, 166, 0, 504]), (11, [341, 194, 505, 343, 344, 0, 0, 448, 505, 505, 348, 0, 124, 505]), (6, [449, 216, 506, 451, 452, 449, 0, 0, 507, 508, 455, 216, 0, 509]), (2, [359, 236, 0, 0, 360, 361, 236, 361, 0, 362, 363, 236, 236, 361]), (8, [364, 242, 242, 0, 365, 366, 242, 366, 0, 0, 367, 242, 242, 366]), (6, [510, 511, 512, 513, 514, 128, 0, 0, 512, 512, 515, 511, 0, 512])]
private def br_4 : List (Nat × List Nat) := [(11, [341, 260, 516, 343, 344, 0, 0, 449, 516, 516, 348, 0, 449, 516]), (7, [481, 187, 0, 488, 489, 481, 187, 0, 498, 499, 492, 187, 187, 0]), (7, [481, 390, 0, 488, 489, 481, 390, 0, 517, 518, 492, 390, 131, 0]), (5, [410, 519, 520, 429, 430, 0, 0, 0, 521, 522, 433, 519, 132, 187]), (6, [133, 511, 512, 523, 524, 525, 0, 0, 512, 512, 526, 511, 0, 512]), (12, [368, 166, 0, 468, 469, 417, 166, 0, 134, 135, 470, 166, 0, 527]), (2, [394, 236, 0, 0, 395, 396, 236, 472, 0, 473, 398, 236, 236, 472]), (8, [399, 242, 242, 0, 400, 401, 242, 474, 0, 0, 402, 242, 242, 474])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(8377, 6982), (773, 15610), (1033, 15350), (4933, 11450), (9353, 7030), (769, 15614), (513, 15870), (1025, 15358), (6981, 9402), (4869, 11514), (9225, 7158), (17, 16366), (25, 15334), (17, 15334), (8345, 7014), (8217, 7142), (29, 14562), (1037, 14578), (29, 15330), (29, 15074), (789, 15594), (8353, 8014), (13, 15602), (789, 14570), (4173, 11442), (269, 15602), (525, 15602), (6221, 9394), (4109, 11506), (4161, 12222), (189, 6210), (4185, 11174)]
private def lf_1 : List (Nat × Nat) := [(4177, 11174), (5185, 11198), (12377, 2982), (9385, 6998), (33, 16350), (221, 2082), (805, 15578), (1229, 2098), (801, 15582), (545, 15838), (1057, 15326), (4129, 12254), (8353, 8030), (57, 14530), (5197, 10418), (9121, 7262), (8865, 7518), (9377, 7006), (161, 8030), (8253, 6338), (8997, 7386), (929, 7262), (673, 7518), (1185, 7006), (1065, 15318), (9257, 7126), (4193, 2050), (4193, 3870), (4193, 3098), (4193, 3090), (4193, 12190), (4193, 3866)]
private def lf_2 : List (Nat × Nat) := [(4193, 3610), (4193, 12062), (4193, 1822), (4193, 1050), (4193, 1042), (4193, 10142), (4193, 1818), (4193, 1562), (4193, 10014), (9409, 2106), (8361, 8022), (1057, 15310), (8997, 7378), (2081, 14302), (2209, 5982), (65, 16318), (189, 2114), (869, 13466), (933, 3162), (933, 3154), (97, 14238), (865, 13470), (609, 13726), (2145, 14238), (933, 11354), (869, 15514), (97, 16286), (865, 15518), (609, 15774), (161, 16222), (1193, 15190), (209, 11046)]
private def lf_3 : List (Nat × Nat) := [(929, 15454), (673, 15710), (1185, 15198), (4165, 11450), (8377, 6214), (5449, 10422), (4441, 10406), (4441, 10918), (5189, 10426), (4421, 11450), (8377, 6470), (5705, 10678), (4689, 10662), (5445, 10426), (1289, 14582), (281, 14566), (281, 15078), (785, 15598), (165, 6210), (165, 8010), (1289, 6258), (281, 6242), (165, 16202), (165, 2114), (165, 3914), (1289, 2162), (281, 2146), (165, 12106), (97, 2050), (97, 3854), (97, 3850), (97, 12174)]
private def lf_4 : List (Nat × Nat) := [(97, 16270), (97, 12046), (281, 14562), (8369, 8014), (8865, 7502), (281, 2082), (37, 16346), (49, 16334), (281, 6370), (177, 8014), (265, 15602), (9377, 6990), (785, 14574), (97, 2066), (97, 3870), (97, 3866), (97, 12190), (97, 12062), (101, 2050), (4193, 3854), (101, 3850), (101, 12170), (101, 16266), (101, 12042), (12449, 3918), (4257, 12126), (101, 2066), (101, 3866), (101, 12186), (101, 16282), (101, 12058), (165, 7754)]
private def lf_5 : List (Nat × Nat) := [(165, 15946), (281, 15074), (281, 16098), (257, 16126), (8625, 7758), (8609, 7758), (1281, 14590), (265, 15606), (8585, 7286), (777, 15606), (8457, 7414), (529, 15854), (529, 14830), (8361, 6470), (521, 14838), (521, 14822), (521, 15862), (521, 14562), (521, 15602), (8361, 6214), (521, 14582), (521, 14566), (521, 15606), (521, 6258), (521, 6242), (8361, 6998), (521, 2082), (37, 16090), (41, 15318), (289, 16094), (8233, 7126), (521, 6370)]
private def lf_6 : List (Nat × Nat) := [(169, 15190), (417, 15966), (45, 15058), (4141, 10962), (8865, 6214), (8737, 7646), (293, 16090), (4389, 11994), (6209, 10174), (6233, 9126), (6225, 9126), (7233, 9150), (14425, 934), (2049, 14334), (2077, 4194), (2073, 13286), (2065, 13286), (2205, 4194), (2329, 4194), (2577, 4194), (3073, 13310), (10269, 4194), (2113, 10174), (14489, 870), (2137, 9126), (2129, 9126), (6173, 98), (6173, 866), (6173, 610), (3137, 9150), (10329, 934), (6213, 9402)]
private def lf_7 : List (Nat × Nat) := [(7497, 8374), (6489, 8358), (6489, 8870), (7237, 8378), (6469, 9402), (7753, 8630), (6737, 8614), (7493, 8378), (4097, 12286), (4121, 11238), (4113, 11238), (5121, 11262), (12313, 3046), (4125, 10466), (5133, 10482), (4125, 11234), (4125, 10978), (4885, 11498), (4885, 10474), (33, 14530), (4125, 2082), (61, 14530), (49, 14530), (801, 14530), (545, 14530), (1057, 14530), (4225, 12094), (12321, 2242), (4249, 11046), (5133, 2290), (4125, 2274), (4125, 3042)]
private def lf_8 : List (Nat × Nat) := [(4125, 2786), (5249, 11070), (4101, 11514), (5385, 10486), (4377, 10470), (4377, 10982), (5125, 10490), (4357, 11514), (5641, 10742), (4625, 10726), (5381, 10490), (29, 6242), (901, 7290), (1037, 6258), (1037, 7026), (1037, 6770), (901, 7282), (901, 15482), (33, 15302), (29, 2082), (901, 3130), (1037, 2098), (1037, 2866), (1037, 2610), (901, 3122), (4129, 11206), (901, 11322), (29, 2146), (901, 3194), (1037, 2162), (1037, 2930), (1037, 2674)]
private def lf_9 : List (Nat × Nat) := [(901, 3186), (901, 11386), (77, 11442), (2125, 9394), (9417, 2870), (57, 15302), (49, 15302), (1229, 2866), (1229, 2610), (1057, 15302), (9417, 6966), (8249, 7110), (9089, 7294), (1289, 14578), (10113, 6270), (8833, 7550), (529, 14562), (1545, 14578), (9857, 6526), (2269, 34), (11465, 822), (3277, 818), (3277, 562), (11465, 4918), (4193, 11142), (97, 15238), (15497, 886), (121, 15238), (113, 15238), (7181, 882), (7181, 626), (1121, 15238)]
private def lf_10 : List (Nat × Nat) := [(8313, 7046), (13449, 2870), (5133, 2866), (5133, 2610), (13449, 2934), (4997, 3194), (5133, 2162), (4125, 2146), (5133, 2930), (5133, 2674), (4997, 3186), (4997, 11386), (4153, 11206), (4145, 11206), (5153, 11206), (12345, 3014), (4409, 10438), (4409, 10950), (4657, 10694), (1797, 14586), (5957, 10426), (1793, 14590), (1537, 14846), (8005, 8378), (5893, 10490), (161, 15174), (29, 6370), (8965, 7418), (1037, 6386), (1037, 7154), (1037, 6898), (8965, 7410)]
private def lf_11 : List (Nat × Nat) := [(185, 15174), (177, 15174), (5197, 2994), (5197, 2738), (1185, 15174), (8961, 7422), (9985, 6398), (8705, 7678), (9729, 6654), (6237, 162), (7245, 946), (7245, 690), (225, 2050), (225, 11014), (11401, 4982), (225, 15110), (15433, 950), (4193, 11014), (125, 6274), (377, 6274), (625, 6274), (8317, 6274), (2113, 14270), (4257, 2114), (4257, 11078), (2137, 13222), (2129, 13222), (3137, 13246), (97, 11014), (5133, 3058), (5133, 2802), (4225, 2082)]
private def lf_12 : List (Nat × Nat) := [(61, 6338), (313, 6338), (561, 6338), (4225, 3194), (4225, 2162), (4225, 2146), (4225, 3186), (13321, 3062)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 136 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 136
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
private theorem cert_0 : check 3 1 (extend g_0 9 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s1 0 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 0 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s2 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 27 (extend g_s2 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 28 (extend g_s2 12 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4161) (b := 12222) sub' (by decide)
  · exact good_sound (a := 189) (b := 6210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4185) (b := 11174) sub' (by decide)
  · exact good_sound (a := 4177) (b := 11174) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 189) (b := 6210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 27 _ sub' cert_3
  · exact sound deg 2 28 _ sub' cert_4
  · exact good_sound (a := 5185) (b := 11198) sub' (by decide)
  · exact good_sound (a := 189) (b := 6210) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12377) (b := 2982) sub' (by decide)

private def g_s3 : Graph := extend g_s1 0 8

private def g_s4 : Graph := extend g_s3 2 0

private def g_s5 : Graph := extend g_s4 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 32 (extend g_s5 12 0) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 32 _ sub' cert_5
  · exact good_sound (a := 165) (b := 6210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 165) (b := 8010) sub' (by decide)
  · exact good_sound (a := 1289) (b := 6258) sub' (by decide)
  · exact good_sound (a := 281) (b := 6242) sub' (by decide)
  · exact good_sound (a := 165) (b := 6210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 165) (b := 8010) sub' (by decide)
  · exact good_sound (a := 165) (b := 8010) sub' (by decide)
  · exact good_sound (a := 165) (b := 8010) sub' (by decide)
  · exact good_sound (a := 165) (b := 6210) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 165) (b := 16202) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 47 (extend g_s4 10 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 4 47 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)
  · exact good_sound (a := 785) (b := 15598) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 50 (extend g_s3 2 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 8377) (b := 6214) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1289) (b := 14582) sub' (by decide)
  · exact good_sound (a := 281) (b := 14566) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6214) sub' (by decide)
  · exact good_sound (a := 281) (b := 14566) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 281) (b := 15078) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_7
  · exact good_sound (a := 8377) (b := 6214) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6214) sub' (by decide)
  · exact good_sound (a := 281) (b := 14566) sub' (by decide)

private def g_s6 : Graph := extend g_s1 0 9

private def g_s7 : Graph := extend g_s6 10 9

private def g_s8 : Graph := extend g_s7 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 54 (extend g_s8 8 0) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 54 _ sub' cert_8
  · exact good_sound (a := 8361) (b := 6470) sub' (by decide)
  · exact good_sound (a := 8361) (b := 6470) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 521) (b := 14838) sub' (by decide)
  · exact good_sound (a := 521) (b := 14822) sub' (by decide)
  · exact good_sound (a := 8361) (b := 6470) sub' (by decide)
  · exact good_sound (a := 521) (b := 14822) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 521) (b := 15862) sub' (by decide)
  · exact good_sound (a := 8361) (b := 6470) sub' (by decide)
  · exact good_sound (a := 8361) (b := 6470) sub' (by decide)
  · exact good_sound (a := 521) (b := 14822) sub' (by decide)

private def g_s9 : Graph := extend g_s7 3 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 64 (extend g_s9 8 0) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 64 _ sub' cert_9
  · exact good_sound (a := 8377) (b := 6470) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6470) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 521) (b := 14838) sub' (by decide)
  · exact good_sound (a := 521) (b := 14822) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6470) sub' (by decide)
  · exact good_sound (a := 521) (b := 14822) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 521) (b := 15862) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6470) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6470) sub' (by decide)
  · exact good_sound (a := 521) (b := 14822) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)
  · exact good_sound (a := 529) (b := 14830) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)
  · exact good_sound (a := 529) (b := 15854) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 73 (extend g_s1 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 78 (extend g_s1 0 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 25) (b := 15334) sub' (by decide)
  · exact good_sound (a := 17) (b := 15334) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 8345) (b := 7014) sub' (by decide)
  · exact node_3 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 1025) (b := 15358) sub' (by decide)
  · exact sound deg 4 73 _ sub' cert_10
  · exact sound deg 5 78 _ sub' cert_11
  · exact good_sound (a := 8217) (b := 7142) sub' (by decide)

private def g_s10 : Graph := extend g_0 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 88 (extend g_s10 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 97 (extend g_s10 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 98 (extend g_s10 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 99 (extend g_s10 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 100 (extend g_s10 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 106 (extend g_s10 0 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 88 _ sub' cert_12
  · exact good_sound (a := 25) (b := 15334) sub' (by decide)
  · exact good_sound (a := 17) (b := 15334) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 97 _ sub' cert_13
  · exact good_sound (a := 9353) (b := 7030) sub' (by decide)
  · exact sound deg 2 98 _ sub' cert_14
  · exact sound deg 2 99 _ sub' cert_15
  · exact good_sound (a := 1025) (b := 15358) sub' (by decide)
  · exact sound deg 5 100 _ sub' cert_16
  · exact sound deg 5 106 _ sub' cert_17
  · exact good_sound (a := 8217) (b := 7142) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 111 (extend g_0 9 10) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_0 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 114 (extend g_s11 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 115 (extend g_s11 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 117 (extend g_s11 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 118 (extend g_s11 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 119 (extend g_s11 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 130 (extend g_s11 0 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 114 _ sub' cert_19
  · exact good_sound (a := 25) (b := 15334) sub' (by decide)
  · exact good_sound (a := 17) (b := 15334) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 115 _ sub' cert_20
  · exact good_sound (a := 9353) (b := 7030) sub' (by decide)
  · exact sound deg 2 117 _ sub' cert_21
  · exact sound deg 2 118 _ sub' cert_22
  · exact good_sound (a := 1025) (b := 15358) sub' (by decide)
  · exact sound deg 6 119 _ sub' cert_23
  · exact sound deg 6 130 _ sub' cert_24
  · exact good_sound (a := 9225) (b := 7158) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 8377) (b := 6982) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6982) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 8377) (b := 6982) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 8377) (b := 6982) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 111 _ sub' cert_18
  · exact good_sound (a := 8377) (b := 6982) sub' (by decide)
  · exact good_sound (a := 8377) (b := 6982) sub' (by decide)
  · exact node_11 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30105

theorem PEqualNP.Outside.L_lib_30105 : let N : List (List ℕ) := [[1, 5], [5, 11], [3, 8], [4, 10], [0, 5], [6, 7], [7, 12], [2, 13], [3, 9], [3, 4], [0, 4], [5, 6], [2, 7], [2, 3]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30105.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
