import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29788

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 11 ∧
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
  a.testBit 6 && b.testBit 11 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [108, 1, 109, 19, 110, 0, 0, 111, 112, 113, 62, 0, 114, 66]), (9, [115, 2, 115, 0, 0, 116, 115, 115, 117, 0, 118, 4, 119, 120]), (8, [121, 0, 0, 122, 123, 124, 121, 125, 0, 3, 126, 127, 128, 129]), (2, [130, 131, 0, 0, 132, 133, 130, 130, 134, 0, 135, 131, 136, 137]), (8, [121, 0, 0, 122, 123, 124, 121, 125, 0, 5, 126, 6, 128, 129]), (2, [130, 131, 0, 0, 132, 133, 130, 130, 134, 0, 135, 131, 136, 137]), (2, [130, 138, 0, 0, 7, 133, 130, 130, 134, 0, 135, 13, 136, 137]), (4, [8, 139, 139, 140, 0, 0, 139, 141, 142, 143, 144, 0, 11, 139]), (12, [0, 145, 146, 147, 9, 148, 0, 149, 150, 151, 152, 148, 0, 153]), (10, [154, 154, 154, 154, 0, 0, 154, 154, 155, 156, 0, 157, 10, 158]), (5, [159, 160, 161, 162, 163, 0, 0, 164, 165, 166, 167, 168, 0, 169]), (5, [170, 171, 172, 173, 12, 0, 0, 174, 175, 176, 177, 178, 0, 179]), (10, [180, 180, 180, 180, 0, 0, 180, 180, 181, 182, 0, 183, 163, 184]), (4, [14, 140, 140, 140, 0, 0, 140, 141, 142, 143, 144, 0, 17, 140]), (12, [0, 185, 146, 186, 15, 187, 0, 149, 188, 189, 190, 187, 0, 191]), (10, [154, 154, 154, 154, 0, 0, 154, 154, 155, 156, 0, 192, 16, 158]), (5, [159, 193, 161, 194, 163, 0, 0, 164, 195, 196, 197, 198, 0, 199]), (5, [170, 200, 172, 201, 18, 0, 0, 174, 175, 176, 177, 178, 0, 202]), (10, [180, 180, 180, 180, 0, 0, 180, 180, 181, 182, 0, 203, 163, 184]), (9, [204, 204, 204, 0, 0, 205, 204, 204, 206, 0, 207, 20, 208, 209]), (2, [210, 211, 0, 0, 21, 212, 210, 210, 213, 0, 214, 44, 215, 216]), (10, [22, 183, 29, 217, 0, 0, 218, 219, 220, 221, 0, 217, 39, 222]), (1, [223, 0, 0, 0, 224, 225, 223, 223, 226, 227, 228, 23, 229, 230]), (8, [231, 0, 0, 232, 24, 233, 231, 234, 0, 235, 236, 232, 237, 238]), (12, [0, 239, 240, 25, 154, 241, 0, 242, 243, 244, 27, 241, 0, 245]), (4, [147, 147, 147, 246, 0, 0, 147, 147, 247, 186, 248, 0, 26, 249]), (5, [250, 251, 252, 173, 180, 0, 0, 253, 254, 255, 177, 256, 0, 257]), (4, [147, 147, 147, 190, 0, 0, 147, 147, 258, 259, 248, 0, 28, 260]), (5, [250, 251, 252, 173, 180, 0, 0, 253, 254, 255, 177, 256, 0, 257]), (1, [261, 0, 0, 0, 262, 263, 261, 261, 264, 265, 266, 30, 267, 268]), (8, [269, 0, 0, 31, 270, 271, 269, 272, 0, 273, 274, 275, 276, 277]), (13, [0, 0, 278, 278, 279, 280, 281, 282, 283, 284, 285, 32, 286, 0])]
private def br_1 : List (Nat × List Nat) := [(3, [287, 288, 33, 0, 0, 36, 289, 290, 291, 292, 0, 293, 294, 295]), (4, [34, 296, 296, 246, 0, 0, 296, 297, 142, 298, 248, 0, 35, 296]), (12, [0, 299, 146, 147, 300, 301, 0, 149, 302, 303, 304, 301, 0, 305]), (5, [306, 307, 172, 173, 308, 0, 0, 174, 309, 310, 311, 312, 0, 313]), (4, [37, 296, 296, 246, 0, 0, 296, 297, 142, 298, 314, 0, 38, 296]), (12, [0, 145, 146, 147, 154, 147, 0, 149, 302, 151, 147, 147, 0, 315]), (5, [306, 251, 172, 173, 180, 0, 0, 174, 309, 255, 177, 256, 0, 316]), (1, [223, 0, 0, 0, 317, 225, 223, 223, 226, 318, 266, 40, 229, 230]), (8, [231, 0, 0, 319, 41, 233, 231, 234, 0, 320, 274, 319, 237, 238]), (5, [321, 322, 323, 42, 163, 0, 0, 324, 325, 326, 43, 327, 0, 328]), (4, [162, 162, 162, 246, 0, 0, 162, 162, 329, 194, 248, 0, 173, 330]), (4, [162, 162, 162, 197, 0, 0, 162, 162, 331, 332, 248, 0, 177, 333]), (1, [223, 0, 0, 0, 45, 225, 223, 223, 226, 46, 266, 47, 229, 230]), (10, [224, 203, 262, 334, 0, 0, 218, 335, 336, 337, 0, 334, 317, 338]), (10, [227, 203, 265, 334, 0, 0, 218, 339, 340, 341, 0, 334, 318, 338]), (4, [48, 246, 51, 246, 0, 0, 246, 342, 142, 343, 248, 0, 60, 246]), (12, [0, 344, 146, 186, 49, 187, 0, 149, 345, 189, 190, 187, 0, 346]), (10, [154, 154, 154, 154, 0, 0, 154, 154, 155, 156, 0, 347, 50, 158]), (5, [348, 349, 161, 194, 163, 0, 0, 164, 350, 196, 197, 198, 0, 351]), (8, [269, 0, 0, 298, 52, 271, 269, 272, 0, 352, 353, 140, 276, 277]), (13, [0, 0, 354, 354, 354, 280, 281, 355, 356, 357, 358, 53, 286, 0]), (6, [0, 54, 359, 359, 359, 360, 0, 361, 362, 363, 364, 57, 365, 0]), (10, [55, 192, 270, 347, 0, 0, 366, 367, 368, 369, 0, 347, 56, 370]), (12, [0, 344, 240, 186, 154, 187, 0, 242, 243, 189, 190, 187, 0, 371]), (5, [372, 349, 323, 194, 163, 0, 0, 324, 325, 196, 197, 198, 0, 373]), (10, [58, 192, 270, 347, 0, 0, 374, 367, 368, 369, 0, 347, 59, 370]), (12, [0, 344, 240, 186, 154, 187, 0, 242, 243, 189, 190, 187, 0, 371]), (5, [321, 349, 323, 194, 163, 0, 0, 324, 325, 196, 197, 198, 0, 373]), (5, [250, 375, 172, 201, 61, 0, 0, 174, 376, 176, 177, 178, 0, 377]), (10, [180, 180, 180, 180, 0, 0, 180, 180, 181, 182, 0, 334, 163, 184]), (3, [378, 378, 379, 0, 0, 380, 378, 378, 381, 382, 0, 63, 383, 384]), (9, [385, 385, 385, 0, 0, 386, 385, 385, 387, 0, 64, 65, 388, 389])]
private def br_2 : List (Nat × List Nat) := [(10, [390, 203, 391, 334, 0, 0, 218, 392, 393, 394, 0, 395, 396, 338]), (10, [390, 203, 391, 334, 0, 0, 218, 392, 393, 394, 0, 395, 396, 338]), (9, [397, 67, 397, 0, 0, 398, 397, 397, 399, 0, 400, 73, 401, 95]), (8, [402, 0, 0, 403, 404, 405, 402, 406, 0, 68, 407, 127, 408, 69]), (2, [409, 410, 0, 0, 411, 412, 409, 409, 413, 0, 414, 410, 415, 410]), (6, [0, 416, 417, 418, 419, 420, 0, 421, 422, 416, 423, 70, 424, 0]), (12, [0, 425, 425, 426, 427, 428, 0, 429, 71, 425, 430, 428, 0, 72]), (13, [0, 0, 431, 432, 433, 434, 281, 435, 434, 436, 437, 434, 434, 0]), (13, [0, 0, 431, 438, 439, 440, 281, 435, 434, 436, 441, 440, 440, 0]), (8, [402, 0, 0, 403, 404, 405, 402, 406, 0, 74, 407, 75, 408, 89]), (2, [409, 410, 0, 0, 411, 412, 409, 409, 413, 0, 414, 410, 415, 410]), (6, [0, 442, 417, 418, 419, 420, 0, 443, 444, 445, 423, 76, 424, 0]), (2, [409, 138, 0, 0, 77, 412, 409, 409, 413, 0, 414, 83, 415, 138]), (4, [78, 139, 139, 140, 0, 0, 139, 141, 142, 143, 144, 0, 81, 139]), (12, [0, 153, 146, 147, 79, 148, 0, 149, 150, 151, 152, 148, 0, 153]), (10, [154, 154, 154, 154, 0, 0, 154, 154, 155, 156, 0, 446, 80, 158]), (5, [159, 169, 161, 162, 163, 0, 0, 164, 165, 166, 167, 168, 0, 169]), (5, [170, 179, 172, 173, 82, 0, 0, 174, 175, 176, 177, 178, 0, 179]), (10, [180, 180, 180, 180, 0, 0, 180, 180, 181, 182, 0, 222, 163, 184]), (4, [84, 140, 140, 140, 0, 0, 140, 141, 142, 143, 144, 0, 87, 140]), (12, [0, 191, 146, 186, 85, 187, 0, 149, 188, 189, 190, 187, 0, 191]), (10, [154, 154, 154, 154, 0, 0, 154, 154, 155, 156, 0, 447, 86, 158]), (5, [159, 199, 161, 194, 163, 0, 0, 164, 195, 196, 197, 198, 0, 199]), (5, [170, 202, 172, 201, 88, 0, 0, 174, 175, 176, 177, 178, 0, 202]), (10, [180, 180, 180, 180, 0, 0, 180, 180, 181, 182, 0, 338, 163, 184]), (6, [0, 442, 417, 418, 419, 420, 0, 443, 444, 445, 423, 90, 424, 0]), (12, [0, 425, 448, 449, 450, 451, 0, 429, 91, 452, 453, 451, 0, 93]), (4, [345, 345, 454, 345, 0, 0, 345, 345, 142, 454, 455, 0, 92, 456]), (5, [250, 202, 172, 201, 457, 0, 0, 458, 376, 176, 177, 178, 0, 202]), (4, [191, 246, 191, 246, 0, 0, 191, 191, 459, 191, 248, 0, 94, 246]), (5, [250, 202, 172, 201, 457, 0, 0, 458, 376, 176, 177, 178, 0, 202]), (8, [402, 0, 0, 403, 404, 405, 402, 406, 0, 96, 407, 127, 408, 97])]
private def br_3 : List (Nat × List Nat) := [(2, [409, 410, 0, 0, 411, 412, 409, 409, 413, 0, 414, 410, 415, 410]), (6, [0, 442, 417, 418, 419, 420, 0, 443, 444, 445, 423, 98, 424, 0]), (12, [0, 460, 448, 461, 462, 463, 0, 429, 464, 452, 465, 463, 0, 99]), (5, [100, 466, 467, 468, 469, 0, 0, 458, 470, 471, 472, 473, 0, 104]), (1, [101, 0, 0, 0, 474, 102, 475, 476, 477, 478, 103, 479, 480, 479]), (13, [0, 0, 481, 482, 483, 484, 281, 485, 486, 487, 488, 484, 484, 0]), (10, [245, 338, 245, 245, 0, 0, 245, 245, 489, 490, 0, 338, 491, 338]), (3, [492, 493, 492, 0, 0, 494, 492, 492, 495, 496, 0, 493, 497, 493]), (1, [105, 0, 0, 0, 474, 106, 475, 476, 477, 478, 107, 479, 480, 479]), (13, [0, 0, 481, 482, 483, 484, 281, 485, 486, 487, 488, 484, 484, 0]), (10, [245, 338, 245, 245, 0, 0, 245, 245, 489, 490, 0, 338, 328, 338]), (3, [492, 493, 492, 0, 0, 494, 492, 492, 495, 496, 0, 493, 498, 493])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(9322, 2965), (1259, 2580), (1263, 2064), (1387, 2708), (1259, 2836), (1263, 2576), (9322, 7061), (709, 3098), (741, 3098), (965, 3098), (1765, 2074), (4805, 3098), (8901, 3098), (321, 3614), (505, 2566), (497, 2566), (481, 3614), (449, 3614), (1505, 2590), (8774, 6561), (4545, 3614), (8641, 3614), (197, 3098), (1017, 2054), (2025, 2070), (229, 3098), (453, 3098), (1253, 2074), (4293, 3098), (8389, 3098), (8262, 6561), (8278, 6561)]
private def lf_1 : List (Nat × Nat) := [(8286, 6561), (8414, 6433), (8538, 6821), (8798, 6561), (9310, 6561), (213, 7210), (219, 6692), (215, 7208), (215, 6176), (347, 6820), (215, 6432), (215, 7720), (215, 7200), (213, 15402), (1231, 6192), (1487, 6192), (1743, 6192), (213, 3082), (9423, 6192), (13390, 2465), (213, 3114), (219, 2596), (215, 3112), (5327, 2096), (347, 2724), (215, 2336), (215, 3624), (215, 3104), (215, 2080), (213, 11306), (12382, 2465), (4309, 3114)]
private def lf_2 : List (Nat × Nat) := [(4315, 2596), (4311, 3112), (4443, 2724), (4319, 2336), (4319, 2592), (4319, 3104), (4319, 2080), (4309, 11306), (1231, 2096), (1487, 2096), (1743, 2096), (245, 3082), (9423, 2096), (725, 7210), (727, 7208), (223, 6176), (223, 6432), (223, 6688), (223, 7200), (725, 15402), (725, 3082), (725, 3114), (727, 3112), (223, 2336), (223, 2592), (223, 3104), (223, 2080), (725, 11306), (4821, 3114), (4823, 3112), (4821, 11306), (757, 3082)]
private def lf_3 : List (Nat × Nat) := [(711, 3096), (743, 3096), (967, 3096), (1767, 2072), (4807, 3096), (8903, 3096), (197, 3096), (199, 3096), (231, 3096), (455, 3096), (1255, 2072), (4295, 3096), (8391, 3096), (247, 3080), (9290, 7093), (373, 3210), (245, 3338), (247, 3592), (245, 11274), (195, 3096), (8306, 3981), (227, 3096), (451, 3096), (8818, 3469), (1219, 2072), (4291, 3096), (8387, 3096), (321, 3096), (8310, 3465), (481, 3096), (449, 3096), (8310, 3977)]
private def lf_4 : List (Nat × Nat) := [(1473, 2072), (4545, 3096), (8641, 3096), (1229, 6178), (1227, 6708), (1231, 6176), (1355, 6836), (1231, 6448), (1231, 6704), (1229, 14370), (8282, 7077), (471, 7208), (9306, 7077), (8407, 7208), (12378, 2981), (1229, 2082), (1227, 2612), (1355, 2740), (1231, 2352), (1231, 2608), (1231, 2080), (1229, 10274), (479, 7200), (735, 7200), (8415, 7200), (195, 3612), (243, 3596), (227, 3612), (451, 3612), (755, 3084), (1251, 2072), (4291, 3612)]
private def lf_5 : List (Nat × Nat) := [(8387, 3612), (321, 3612), (497, 3596), (481, 3612), (449, 3612), (1009, 3084), (1505, 2072), (9294, 6561), (4545, 3612), (8641, 3612), (9292, 6563), (8304, 3596), (8288, 3612), (8256, 8127), (9420, 6435), (9548, 6307), (9804, 6563), (9312, 2072), (12352, 3612), (8310, 2441), (245, 2058), (8266, 7093), (373, 2186), (247, 2312), (247, 2568), (247, 2056), (8310, 6537), (247, 10248), (8278, 7593), (8406, 7465), (8790, 7593), (205, 6178)]
private def lf_6 : List (Nat × Nat) := [(207, 6192), (207, 6176), (215, 7464), (207, 6704), (207, 7216), (207, 14368), (12374, 3497), (205, 2082), (207, 2096), (4311, 3368), (207, 2608), (207, 3120), (207, 2080), (207, 10272), (9302, 6569), (215, 15400), (1231, 10272), (8306, 8077), (8818, 7565), (8310, 7561), (8310, 8073), (13390, 2481), (5325, 2082), (5323, 2612), (5451, 2740), (5327, 2352), (5327, 2608), (5327, 2080), (5325, 10274), (471, 3112), (8407, 3112), (479, 3104)]
private def lf_7 : List (Nat × Nat) := [(735, 3104), (8415, 3104), (759, 3080), (371, 3724), (243, 3852), (243, 3592), (757, 11274), (883, 3212), (755, 3340), (9802, 6565), (8410, 6949), (8794, 6565), (221, 6178), (219, 6948), (221, 14370), (727, 3080), (13386, 2997), (221, 2082), (219, 2852), (221, 10274), (8286, 7073), (1505, 2588), (8284, 6563), (8412, 6435), (8540, 6307), (8796, 6563), (9312, 2588), (92, 6563), (96, 3612), (220, 6435), (348, 6307), (604, 6563)]
private def lf_8 : List (Nat × Nat) := [(1120, 2588), (4160, 3612), (1102, 6577), (853, 3210), (725, 3338), (497, 3592), (727, 11272), (223, 14368), (5198, 2481), (223, 10272), (9294, 6577), (4317, 2082), (4315, 2852), (4317, 10274), (203, 3088), (207, 3088), (239, 3088), (463, 3088), (719, 3088), (4303, 3088), (8399, 3088), (711, 3088), (743, 3088), (967, 3088), (4807, 3088), (8903, 3088), (8314, 3973), (251, 3588), (379, 3716), (251, 3844), (255, 3584), (255, 3072)]
private def lf_9 : List (Nat × Nat) := [(8314, 8069), (709, 11290), (741, 11290), (965, 11290), (1765, 10266), (4805, 11290), (321, 11806), (505, 10758), (497, 10758), (481, 11806), (449, 11806), (1505, 10782), (4545, 11806), (197, 11290), (1017, 10246), (2025, 10262), (229, 11290), (453, 11290), (1253, 10266), (4293, 11290), (582, 14753), (124, 10625), (120, 11143), (112, 11143), (96, 12191), (710, 14625), (1386, 10901), (1120, 11167), (4160, 12191), (8641, 7742), (711, 7224), (711, 6192)]
private def lf_10 : List (Nat × Nat) := [(711, 6176), (8513, 7870), (711, 7216), (1259, 10772), (711, 15672), (711, 14640), (711, 14624), (1387, 10900), (1263, 10768), (711, 15664), (711, 15416), (711, 14384), (711, 14368), (711, 15408), (126, 10625), (254, 10497), (378, 10885), (632, 10625), (213, 11274), (725, 11274), (8641, 7740), (8641, 7224), (8641, 6192), (8641, 6176), (8641, 7736), (8641, 7216), (725, 15658), (1243, 6948), (8411, 6948), (8641, 2096), (8513, 3774), (981, 15402)]
private def lf_11 : List (Nat × Nat) := [(8901, 7226), (8903, 7224), (8903, 6192), (8903, 6176), (8901, 7482), (8903, 7216), (8901, 3130), (8641, 3644), (8903, 3128), (8903, 2096), (8901, 3386), (8641, 3640), (8903, 3120), (8903, 2080), (1261, 10258), (8258, 8125), (381, 10370), (253, 10498), (253, 10754), (253, 10242), (253, 14338), (195, 15932), (195, 15416), (195, 14384), (195, 14368), (323, 16060), (195, 16188), (195, 15928), (195, 15408), (1485, 14370), (1741, 14370), (757, 15370)]
private def lf_12 : List (Nat × Nat) := [(205, 15410), (757, 10250), (237, 11282), (461, 15410), (717, 15410), (4301, 11282), (4301, 11314)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 108 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 108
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

private def g_s1 : Graph := extend g_0 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 9 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s2 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s2 8 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 321) (b := 3614) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 505) (b := 2566) sub' (by decide)
  · exact good_sound (a := 497) (b := 2566) sub' (by decide)
  · exact good_sound (a := 481) (b := 3614) sub' (by decide)
  · exact good_sound (a := 321) (b := 3614) sub' (by decide)
  · exact good_sound (a := 449) (b := 3614) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 5 _ sub' cert_1
  · exact good_sound (a := 1505) (b := 2590) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_2
  · exact good_sound (a := 4545) (b := 3614) sub' (by decide)
  · exact good_sound (a := 8641) (b := 3614) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 709) (b := 3098) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 709) (b := 3098) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 741) (b := 3098) sub' (by decide)
  · exact good_sound (a := 709) (b := 3098) sub' (by decide)
  · exact good_sound (a := 709) (b := 3098) sub' (by decide)
  · exact good_sound (a := 965) (b := 3098) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1765) (b := 2074) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4805) (b := 3098) sub' (by decide)
  · exact good_sound (a := 8901) (b := 3098) sub' (by decide)

private def g_s3 : Graph := extend g_0 11 3

private def g_s4 : Graph := extend g_s3 9 11

private def g_s5 : Graph := extend g_s4 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 22 (extend g_s5 10 0) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 30 (extend g_s6 1 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 195) (b := 3612) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 243) (b := 3596) sub' (by decide)
  · exact good_sound (a := 227) (b := 3612) sub' (by decide)
  · exact good_sound (a := 195) (b := 3612) sub' (by decide)
  · exact good_sound (a := 195) (b := 3612) sub' (by decide)
  · exact good_sound (a := 451) (b := 3612) sub' (by decide)
  · exact good_sound (a := 755) (b := 3084) sub' (by decide)
  · exact good_sound (a := 1251) (b := 2072) sub' (by decide)
  · exact sound deg 6 30 _ sub' cert_4
  · exact good_sound (a := 4291) (b := 3612) sub' (by decide)
  · exact good_sound (a := 8387) (b := 3612) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 39 (extend g_s5 10 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 22 _ sub' cert_3
  · exact good_sound (a := 245) (b := 3082) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 247) (b := 3080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9290) (b := 7093) sub' (by decide)
  · exact good_sound (a := 373) (b := 3210) sub' (by decide)
  · exact good_sound (a := 245) (b := 3338) sub' (by decide)
  · exact good_sound (a := 247) (b := 3592) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 247) (b := 3080) sub' (by decide)
  · exact sound deg 5 39 _ sub' cert_5
  · exact good_sound (a := 245) (b := 11274) sub' (by decide)

private def g_s7 : Graph := extend g_s4 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 45 (extend g_s7 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 46 (extend g_s7 1 9) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 48 (extend g_s8 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 51 (extend g_s8 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 60 (extend g_s8 4 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 48 _ sub' cert_8
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_9
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)
  · exact good_sound (a := 8410) (b := 6949) sub' (by decide)
  · exact good_sound (a := 8538) (b := 6821) sub' (by decide)
  · exact good_sound (a := 8794) (b := 6565) sub' (by decide)
  · exact good_sound (a := 9306) (b := 7077) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 60 _ sub' cert_10
  · exact good_sound (a := 8282) (b := 7077) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 195) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 45 _ sub' cert_6
  · exact good_sound (a := 227) (b := 3096) sub' (by decide)
  · exact good_sound (a := 195) (b := 3096) sub' (by decide)
  · exact good_sound (a := 195) (b := 3096) sub' (by decide)
  · exact good_sound (a := 451) (b := 3096) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_7
  · exact good_sound (a := 1251) (b := 2072) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 4291) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8387) (b := 3096) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 197) (b := 3096) sub' (by decide)
  · exact good_sound (a := 199) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 231) (b := 3096) sub' (by decide)
  · exact good_sound (a := 197) (b := 3096) sub' (by decide)
  · exact good_sound (a := 197) (b := 3096) sub' (by decide)
  · exact good_sound (a := 455) (b := 3096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1255) (b := 2072) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 4295) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8391) (b := 3096) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 711) (b := 3096) sub' (by decide)
  · exact good_sound (a := 711) (b := 3096) sub' (by decide)
  · exact good_sound (a := 711) (b := 3096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 743) (b := 3096) sub' (by decide)
  · exact good_sound (a := 711) (b := 3096) sub' (by decide)
  · exact good_sound (a := 711) (b := 3096) sub' (by decide)
  · exact good_sound (a := 967) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1767) (b := 2072) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4807) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8903) (b := 3096) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 62 (extend g_0 11 10) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_0 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 67 (extend g_s9 9 1) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 74 (extend g_s10 8 9) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 76 (extend g_s11 6 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126) (b := 10625) sub' (by decide)
  · exact good_sound (a := 124) (b := 10625) sub' (by decide)
  · exact good_sound (a := 120) (b := 11143) sub' (by decide)
  · exact good_sound (a := 112) (b := 11143) sub' (by decide)
  · exact good_sound (a := 96) (b := 12191) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 254) (b := 10497) sub' (by decide)
  · exact good_sound (a := 378) (b := 10885) sub' (by decide)
  · exact good_sound (a := 632) (b := 10625) sub' (by decide)
  · exact good_sound (a := 1120) (b := 11167) sub' (by decide)
  · exact sound deg 6 76 _ sub' cert_14
  · exact good_sound (a := 4160) (b := 12191) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 89 (extend g_s10 8 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 321) (b := 11806) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 505) (b := 10758) sub' (by decide)
  · exact good_sound (a := 497) (b := 10758) sub' (by decide)
  · exact good_sound (a := 481) (b := 11806) sub' (by decide)
  · exact good_sound (a := 321) (b := 11806) sub' (by decide)
  · exact good_sound (a := 449) (b := 11806) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 74 _ sub' cert_13
  · exact good_sound (a := 1505) (b := 10782) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 4545) (b := 11806) sub' (by decide)
  · exact sound deg 5 89 _ sub' cert_15

private def g_s12 : Graph := extend g_s9 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 96 (extend g_s12 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 97 (extend g_s12 8 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 321) (b := 11806) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 505) (b := 10758) sub' (by decide)
  · exact good_sound (a := 497) (b := 10758) sub' (by decide)
  · exact good_sound (a := 481) (b := 11806) sub' (by decide)
  · exact good_sound (a := 321) (b := 11806) sub' (by decide)
  · exact good_sound (a := 449) (b := 11806) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 96 _ sub' cert_16
  · exact good_sound (a := 1505) (b := 10782) sub' (by decide)
  · exact good_sound (a := 8774) (b := 6561) sub' (by decide)
  · exact good_sound (a := 4545) (b := 11806) sub' (by decide)
  · exact sound deg 6 97 _ sub' cert_17

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 709) (b := 11290) sub' (by decide)
  · exact sound deg 5 67 _ sub' cert_12
  · exact good_sound (a := 709) (b := 11290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 741) (b := 11290) sub' (by decide)
  · exact good_sound (a := 709) (b := 11290) sub' (by decide)
  · exact good_sound (a := 709) (b := 11290) sub' (by decide)
  · exact good_sound (a := 965) (b := 11290) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1765) (b := 10266) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4805) (b := 11290) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9322) (b := 2965) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1259) (b := 2580) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1263) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1387) (b := 2708) sub' (by decide)
  · exact good_sound (a := 1259) (b := 2836) sub' (by decide)
  · exact good_sound (a := 1263) (b := 2576) sub' (by decide)
  · exact sound deg 4 62 _ sub' cert_11
  · exact absurd rfl hne
  · exact good_sound (a := 9322) (b := 7061) sub' (by decide)
  · exact node_9 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29788

theorem PEqualNP.Outside.L_lib_29788 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29788.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
