import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30086

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 13 ∧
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
  a.testBit 11 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [104, 0, 0, 105, 1, 106, 17, 104, 104, 0, 107, 63, 108, 104, 102]), (11, [109, 110, 111, 0, 0, 2, 112, 113, 114, 115, 116, 0, 4, 6, 117]), (5, [118, 119, 120, 121, 3, 0, 0, 122, 123, 124, 125, 126, 121, 0, 127]), (12, [128, 129, 130, 131, 0, 0, 132, 128, 128, 128, 133, 131, 0, 128, 134]), (5, [135, 119, 120, 121, 5, 0, 0, 136, 137, 138, 125, 121, 121, 0, 127]), (12, [128, 129, 130, 131, 0, 0, 132, 128, 128, 128, 133, 139, 0, 128, 134]), (13, [0, 140, 141, 142, 7, 143, 0, 9, 10, 144, 145, 11, 146, 0, 147]), (12, [148, 129, 130, 131, 0, 0, 149, 150, 151, 152, 133, 131, 0, 8, 153]), (5, [154, 119, 120, 121, 128, 0, 0, 155, 156, 157, 125, 121, 121, 0, 127]), (0, [0, 0, 158, 159, 160, 161, 160, 0, 162, 163, 164, 160, 165, 166, 167]), (7, [168, 0, 169, 170, 171, 172, 171, 0, 0, 173, 174, 171, 175, 168, 176]), (4, [177, 12, 178, 13, 0, 0, 0, 177, 177, 177, 14, 179, 15, 177, 16]), (14, [0, 0, 180, 181, 182, 183, 184, 185, 186, 187, 188, 182, 189, 184, 0]), (10, [190, 190, 0, 0, 191, 192, 190, 190, 190, 190, 0, 191, 193, 190, 190]), (1, [194, 0, 0, 195, 196, 197, 194, 194, 194, 194, 0, 196, 198, 194, 194]), (3, [199, 200, 201, 0, 0, 202, 203, 199, 199, 199, 204, 205, 0, 199, 206]), (6, [0, 207, 208, 209, 210, 211, 0, 212, 213, 214, 215, 209, 216, 217, 0]), (4, [218, 219, 220, 221, 0, 0, 0, 222, 223, 224, 225, 179, 226, 18, 227]), (13, [0, 140, 141, 142, 228, 143, 0, 19, 20, 144, 145, 21, 146, 0, 147]), (0, [0, 0, 158, 159, 229, 161, 160, 0, 162, 163, 164, 160, 165, 166, 167]), (7, [168, 0, 169, 170, 230, 172, 171, 0, 0, 173, 174, 171, 175, 168, 176]), (5, [22, 231, 232, 233, 233, 0, 0, 33, 53, 59, 234, 233, 235, 0, 236]), (11, [109, 237, 111, 0, 0, 118, 23, 113, 114, 115, 238, 0, 135, 26, 239]), (14, [0, 0, 180, 24, 240, 241, 242, 243, 244, 245, 25, 182, 246, 242, 0]), (10, [247, 248, 0, 0, 249, 250, 248, 247, 247, 251, 0, 191, 252, 248, 248]), (1, [253, 0, 0, 254, 255, 256, 257, 253, 253, 258, 0, 196, 259, 257, 257]), (12, [27, 260, 261, 262, 0, 0, 154, 31, 32, 263, 264, 262, 0, 154, 265]), (14, [0, 0, 266, 28, 267, 268, 242, 243, 244, 245, 29, 269, 30, 242, 0]), (10, [247, 248, 0, 0, 270, 250, 248, 247, 247, 251, 0, 271, 272, 248, 248]), (1, [253, 0, 0, 273, 274, 256, 257, 253, 253, 258, 0, 275, 276, 257, 257]), (3, [277, 200, 201, 0, 0, 278, 279, 280, 281, 282, 204, 205, 0, 279, 283]), (0, [0, 0, 284, 159, 229, 161, 285, 0, 286, 287, 164, 288, 165, 166, 285])]
private def br_1 : List (Nat × List Nat) := [(7, [168, 0, 289, 170, 230, 172, 290, 0, 0, 291, 174, 292, 175, 168, 290]), (11, [109, 237, 111, 0, 0, 122, 34, 113, 114, 115, 238, 0, 136, 39, 239]), (0, [0, 0, 35, 159, 229, 161, 293, 0, 294, 295, 164, 36, 165, 166, 293]), (10, [296, 296, 0, 0, 297, 298, 296, 299, 300, 301, 0, 191, 302, 296, 296]), (10, [296, 296, 0, 0, 297, 298, 296, 37, 38, 301, 0, 191, 302, 296, 296]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 304, 305, 306, 247, 307, 308, 0]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 309, 310, 311, 247, 307, 308, 0]), (0, [0, 0, 40, 159, 229, 161, 293, 0, 294, 295, 164, 43, 165, 166, 293]), (2, [312, 41, 0, 0, 313, 314, 315, 312, 312, 312, 42, 0, 316, 312, 315]), (14, [0, 0, 180, 317, 317, 317, 317, 318, 319, 320, 321, 317, 322, 308, 0]), (1, [323, 0, 0, 324, 324, 324, 324, 325, 326, 327, 0, 324, 328, 323, 324]), (12, [155, 260, 261, 262, 0, 0, 155, 44, 52, 329, 264, 262, 0, 155, 265]), (3, [330, 331, 332, 0, 0, 45, 330, 48, 51, 333, 334, 335, 0, 330, 283]), (10, [296, 296, 0, 0, 336, 337, 296, 46, 47, 301, 0, 271, 338, 296, 296]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 304, 305, 306, 247, 307, 308, 0]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 309, 310, 311, 247, 307, 308, 0]), (10, [296, 296, 0, 0, 339, 340, 296, 49, 50, 301, 0, 271, 341, 296, 296]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 304, 305, 306, 247, 307, 308, 0]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 309, 310, 311, 247, 307, 308, 0]), (7, [168, 0, 342, 343, 344, 172, 345, 0, 0, 346, 347, 348, 349, 168, 345]), (7, [168, 0, 350, 170, 230, 172, 290, 0, 0, 291, 174, 351, 175, 168, 290]), (12, [156, 260, 261, 262, 0, 0, 156, 156, 54, 352, 264, 262, 0, 156, 265]), (3, [353, 331, 332, 0, 0, 55, 353, 353, 57, 354, 334, 335, 0, 353, 283]), (10, [355, 355, 0, 0, 356, 357, 355, 355, 56, 358, 0, 271, 359, 355, 355]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 186, 360, 361, 247, 307, 362, 0]), (10, [355, 355, 0, 0, 363, 364, 355, 355, 58, 358, 0, 271, 365, 355, 355]), (14, [0, 0, 303, 247, 247, 247, 247, 185, 186, 360, 361, 247, 307, 362, 0]), (2, [312, 60, 0, 0, 313, 314, 366, 312, 312, 312, 61, 0, 316, 312, 366]), (14, [0, 0, 180, 317, 317, 317, 317, 318, 319, 320, 321, 317, 322, 367, 0]), (1, [368, 0, 0, 324, 324, 324, 324, 368, 62, 327, 0, 324, 328, 368, 324]), (14, [0, 0, 369, 317, 317, 317, 317, 318, 319, 320, 253, 317, 322, 367, 0]), (13, [0, 140, 141, 142, 64, 143, 0, 80, 81, 144, 145, 82, 146, 0, 147])]
private def br_2 : List (Nat × List Nat) := [(12, [148, 370, 371, 372, 0, 0, 149, 150, 151, 373, 374, 372, 0, 65, 153]), (3, [375, 376, 377, 0, 0, 66, 378, 379, 380, 381, 382, 383, 0, 73, 384]), (11, [385, 386, 111, 0, 0, 67, 387, 388, 114, 389, 390, 0, 68, 69, 391]), (4, [218, 392, 178, 393, 0, 0, 0, 222, 223, 394, 395, 179, 396, 397, 398]), (4, [218, 399, 178, 400, 0, 0, 0, 222, 223, 394, 401, 179, 396, 397, 402]), (14, [0, 0, 266, 70, 269, 269, 269, 403, 404, 405, 71, 269, 406, 72, 0]), (10, [247, 247, 0, 0, 271, 250, 271, 247, 247, 247, 0, 271, 272, 247, 271]), (1, [253, 0, 0, 273, 275, 256, 275, 253, 253, 253, 0, 275, 276, 253, 275]), (4, [407, 184, 408, 409, 0, 0, 0, 410, 411, 412, 413, 179, 414, 397, 415]), (11, [385, 386, 111, 0, 0, 74, 387, 388, 114, 389, 390, 0, 75, 76, 391]), (4, [218, 392, 178, 393, 0, 0, 0, 222, 223, 394, 395, 179, 199, 228, 398]), (4, [218, 399, 178, 400, 0, 0, 0, 222, 223, 394, 401, 179, 199, 228, 402]), (14, [0, 0, 266, 77, 269, 269, 269, 403, 404, 405, 78, 269, 416, 79, 0]), (10, [247, 247, 0, 0, 271, 250, 271, 247, 247, 247, 0, 271, 272, 247, 271]), (1, [253, 0, 0, 273, 275, 256, 275, 253, 253, 253, 0, 275, 276, 253, 275]), (4, [407, 184, 408, 409, 0, 0, 0, 410, 411, 412, 413, 179, 414, 228, 417]), (0, [0, 0, 158, 159, 160, 161, 160, 0, 162, 163, 164, 160, 165, 166, 167]), (7, [168, 0, 169, 170, 171, 172, 171, 0, 0, 173, 174, 171, 175, 168, 176]), (2, [312, 83, 0, 0, 86, 314, 91, 312, 312, 312, 96, 0, 316, 312, 100]), (14, [0, 0, 180, 317, 317, 317, 317, 318, 319, 320, 321, 317, 322, 84, 0]), (5, [242, 418, 419, 420, 420, 0, 0, 308, 362, 421, 422, 420, 423, 0, 85]), (6, [0, 424, 424, 425, 425, 426, 0, 427, 428, 429, 430, 425, 431, 432, 0]), (5, [433, 434, 87, 435, 90, 0, 0, 436, 437, 438, 439, 435, 435, 0, 440]), (12, [441, 442, 88, 443, 0, 0, 444, 445, 446, 447, 448, 443, 0, 449, 450]), (10, [451, 451, 0, 0, 452, 453, 451, 451, 451, 451, 0, 271, 89, 451, 451]), (3, [454, 455, 456, 0, 0, 457, 458, 341, 365, 459, 460, 461, 0, 462, 463]), (12, [441, 442, 128, 443, 0, 0, 444, 445, 446, 447, 448, 443, 0, 128, 450]), (4, [464, 465, 178, 466, 0, 0, 0, 467, 468, 469, 470, 179, 471, 92, 472]), (5, [473, 474, 93, 420, 420, 0, 0, 475, 476, 421, 422, 420, 423, 0, 477]), (12, [478, 479, 94, 480, 0, 0, 449, 481, 482, 483, 484, 480, 0, 449, 485]), (10, [451, 451, 0, 0, 452, 453, 451, 451, 451, 451, 0, 271, 95, 451, 451]), (3, [454, 486, 456, 0, 0, 457, 462, 341, 365, 459, 487, 461, 0, 462, 488])]
private def br_3 : List (Nat × List Nat) := [(14, [0, 0, 180, 317, 317, 317, 317, 318, 319, 320, 97, 317, 322, 98, 0]), (1, [253, 0, 0, 324, 324, 324, 324, 253, 253, 253, 0, 324, 328, 253, 324]), (5, [242, 418, 419, 420, 420, 0, 0, 308, 362, 421, 489, 420, 423, 0, 99]), (6, [0, 424, 490, 425, 425, 426, 0, 427, 428, 429, 490, 425, 431, 432, 0]), (6, [0, 491, 492, 493, 493, 494, 0, 495, 496, 497, 498, 493, 499, 101, 0]), (5, [500, 501, 502, 420, 420, 0, 0, 503, 504, 421, 422, 420, 423, 0, 432]), (6, [0, 505, 506, 507, 507, 508, 0, 212, 213, 509, 510, 507, 511, 103, 0]), (5, [500, 231, 232, 233, 233, 0, 0, 503, 504, 512, 234, 233, 235, 0, 432])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(18558, 9089), (18518, 13225), (18526, 9121), (18518, 14249), (18526, 13217), (2437, 29818), (2054, 25585), (2052, 30715), (18502, 9137), (2436, 29819), (2308, 29947), (2564, 29947), (3076, 25585), (18438, 9201), (2469, 29786), (6190, 25553), (6188, 25553), (6184, 25553), (2468, 29787), (2340, 29915), (2596, 29915), (7208, 25553), (2080, 30687), (22574, 9169), (2096, 30671), (6158, 25585), (6156, 25585), (6152, 25585), (22606, 9137), (7176, 25585), (22542, 9201), (6565, 25690)]
private def lf_1 : List (Nat × Nat) := [(6564, 25691), (6436, 25819), (6692, 25819), (6144, 26623), (2517, 13354), (3025, 12332), (2135, 12328), (2143, 8224), (2517, 13866), (2135, 13352), (2143, 12320), (2517, 29738), (6159, 8240), (6223, 8240), (6286, 8240), (6412, 8240), (6668, 8240), (22543, 8240), (2485, 29770), (2484, 29771), (2356, 29899), (2608, 30159), (2133, 14250), (18518, 12329), (2129, 14254), (18526, 8225), (2389, 13482), (2641, 13742), (18518, 13353), (18526, 12321), (18558, 8193), (18513, 14254)]
private def lf_2 : List (Nat × Nat) := [(18558, 8321), (2261, 14122), (18518, 12457), (2257, 14126), (18526, 8353), (2769, 12588), (18518, 13481), (18526, 12449), (18641, 14126), (22638, 9105), (2068, 30699), (2064, 30703), (18516, 14251), (2070, 28776), (18512, 14255), (2078, 24672), (2078, 24640), (18900, 13355), (18772, 13483), (19024, 13743), (2070, 29800), (2078, 28768), (2072, 26563), (19538, 13229), (2072, 26595), (2072, 30691), (3096, 25539), (3092, 29675), (18514, 13229), (3096, 25571), (3096, 29667), (6160, 26575)]
private def lf_3 : List (Nat × Nat) := [(2062, 29681), (2060, 29681), (18542, 13201), (18510, 13233), (3080, 29681), (2056, 29681), (18446, 13297), (6254, 25489), (6252, 25489), (6248, 25489), (2128, 14255), (18463, 8288), (2516, 13355), (2388, 13483), (2640, 13743), (7272, 25489), (18463, 12384), (18463, 8256), (2453, 29802), (2078, 25537), (2076, 25537), (2072, 25537), (2452, 29803), (2324, 29931), (2580, 29931), (3096, 25537), (6168, 25537), (18462, 9153), (6255, 8208), (22638, 8209), (22638, 8337), (2110, 25537)]
private def lf_4 : List (Nat × Nat) := [(2108, 25537), (2104, 25537), (3128, 25537), (6200, 25537), (18494, 9153), (2054, 25537), (3076, 25537), (18438, 9153), (6191, 24656), (18528, 14239), (2111, 24640), (2111, 25536), (2111, 25408), (2111, 25152), (22624, 10143), (18552, 10115), (2493, 25666), (6573, 25682), (18520, 10147), (2493, 26178), (18520, 14243), (19576, 9091), (19540, 13227), (6573, 24658), (19544, 9123), (2493, 24642), (2493, 25154), (19544, 13219), (6158, 25537), (6156, 25537), (6152, 25537), (2485, 30282)]
private def lf_5 : List (Nat × Nat) := [(7176, 25537), (22542, 9153), (18548, 14219), (6159, 24688), (6159, 24672), (18544, 14223), (6541, 25714), (19570, 13197), (18552, 14211), (19572, 13195), (6541, 24690), (18546, 13197), (19576, 13187), (2063, 28784), (2095, 28752), (2485, 25674), (2190, 28784), (2316, 28784), (2572, 28784), (18446, 9153), (2101, 30666), (6286, 24641), (6286, 25409), (6286, 25153), (2097, 30670), (2229, 30538), (6412, 24769), (6412, 25281), (2225, 30542), (2238, 24641), (2238, 25409), (2238, 25153)]
private def lf_6 : List (Nat × Nat) := [(2492, 25667), (6572, 25683), (19554, 13213), (19666, 12333), (20306, 12333), (2492, 26179), (23650, 9117), (18556, 10115), (18812, 9347), (19064, 9347), (20432, 12335), (22648, 10115), (2238, 24640), (2238, 25408), (2238, 25152), (2238, 26432), (19578, 9093), (23658, 9109), (19546, 9125), (3258, 24645), (19546, 13221), (18552, 10119), (19448, 9223), (19320, 9351), (19064, 9607), (19576, 9095), (22648, 10119), (2492, 24643), (18554, 10117), (18682, 9221), (19322, 9221), (19066, 9605)]
private def lf_7 : List (Nat × Nat) := [(22650, 10117), (2484, 30283), (2484, 25675), (2062, 25537), (2060, 25537), (2484, 26187), (3080, 25537), (2056, 25537), (2476, 25683), (6540, 25699), (2476, 29779), (2444, 25715), (2444, 25699), (2444, 29811), (2228, 26443), (18550, 12425), (2316, 24817), (2316, 24769), (2316, 25281), (18550, 13449), (2224, 26447), (18558, 12417), (2228, 30539), (2224, 30543), (2356, 30411), (2356, 25803), (2356, 26315), (2364, 25795), (2348, 25811), (6412, 25827), (2364, 26307), (2348, 29907)]
private def lf_8 : List (Nat × Nat) := [(2364, 25152), (20304, 12463), (2364, 24640), (2316, 25843), (2316, 25827), (2316, 29939), (3642, 25029), (2620, 24640), (2620, 24771), (18556, 9091), (6158, 8240), (6156, 8240), (6152, 8240), (6664, 8240), (7176, 8240), (2063, 8240), (2062, 8240), (2060, 8240), (2127, 8240), (2190, 8240), (2316, 8240), (2568, 8240), (3080, 8240), (2056, 8240), (18447, 8240), (2055, 8240), (2054, 8240), (2119, 8240), (2182, 8240), (2560, 30207), (3076, 8240), (18439, 8240)]
private def lf_9 : List (Nat × Nat) := [(2533, 13338), (2151, 12312), (2576, 30191), (2151, 13336), (2159, 12304), (2159, 8208), (2533, 29722), (6629, 9242), (6247, 8216), (6247, 9240), (6629, 25626), (18932, 13323), (18804, 13451), (19056, 13711), (22608, 10159), (2079, 24640), (2076, 24640), (2072, 24640), (2206, 24640), (2332, 24640), (2584, 24640), (3096, 24640), (6168, 24640), (2159, 24592), (22640, 10127), (6255, 24592), (2110, 24640), (2108, 24640), (2104, 26567), (2616, 26055), (3128, 25543), (6200, 26567)]
private def lf_10 : List (Nat × Nat) := [(19385, 9286), (2136, 10119), (2168, 10119), (3064, 9223), (2936, 9351), (2680, 9607), (3192, 9095), (6264, 10119), (18495, 8256), (7081, 25686), (7210, 25557), (6184, 26583), (7080, 25687), (6952, 25815), (6696, 26071), (7208, 25559), (23594, 9173), (7049, 25718), (7178, 25589), (6152, 26615), (23626, 9141), (7048, 25719), (6920, 25847), (6664, 26103), (7176, 25591), (2100, 30667), (23562, 9205), (2108, 26563), (6156, 26611), (6156, 26595), (2445, 29810), (3082, 25589)]
private def lf_11 : List (Nat × Nat) := [(2060, 30707), (2092, 30675), (19530, 9141), (2568, 30199), (3080, 25591), (2056, 30711), (2100, 26571), (19466, 9205), (2969, 25670), (3098, 25541), (2072, 26567), (2968, 25671), (2840, 25799), (2584, 26055), (3096, 25543), (6168, 26567), (19482, 9157), (3001, 25670), (3130, 25541), (3000, 25671), (2872, 25799), (19514, 9157), (7049, 25670), (7178, 25541), (6152, 26567), (7048, 25671), (6920, 25799), (6664, 26055), (7176, 25543), (23562, 9157), (3082, 25541), (3080, 25543)]
private def lf_12 : List (Nat × Nat) := [(19466, 9157), (3128, 24640), (19385, 9284), (3194, 25477), (2132, 14251), (2136, 26503), (2168, 26503), (3064, 25607), (2936, 25735), (2680, 25991), (3192, 25479), (6264, 26503), (2111, 8256), (2110, 8256), (2108, 8256), (2238, 8256), (2364, 8256), (2174, 25473), (2172, 25473), (2136, 25473), (2168, 25473), (2644, 13483), (3192, 25473), (6264, 25473), (2620, 8256)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 104 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 104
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
private theorem cert_0 : check 5 1 (extend g_0 9 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 6

private def g_s2 : Graph := extend g_s1 4 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 19 (extend g_s2 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s2 13 8) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 22 (extend g_s3 5 0) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 34 (extend g_s4 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 39 (extend g_s4 11 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 29818) sub' (by decide)
  · exact good_sound (a := 2054) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2052) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2468) (b := 29787) sub' (by decide)
  · exact sound deg 4 34 _ sub' cert_4
  · exact good_sound (a := 2436) (b := 29819) sub' (by decide)
  · exact good_sound (a := 2308) (b := 29947) sub' (by decide)
  · exact good_sound (a := 2564) (b := 29947) sub' (by decide)
  · exact good_sound (a := 3076) (b := 25537) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6564) (b := 25691) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_5
  · exact good_sound (a := 18438) (b := 9153) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 53 (extend g_s3 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 59 (extend g_s3 5 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 22 _ sub' cert_3
  · exact good_sound (a := 2110) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2108) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2104) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2104) (b := 25537) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact sound deg 5 53 _ sub' cert_6
  · exact sound deg 4 59 _ sub' cert_7
  · exact good_sound (a := 3128) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2104) (b := 25537) sub' (by decide)
  · exact good_sound (a := 6200) (b := 25537) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18494) (b := 9153) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2517) (b := 13354) sub' (by decide)
  · exact good_sound (a := 3025) (b := 12332) sub' (by decide)
  · exact good_sound (a := 2135) (b := 12328) sub' (by decide)
  · exact good_sound (a := 6255) (b := 8208) sub' (by decide)
  · exact good_sound (a := 2143) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 19 _ sub' cert_1
  · exact sound deg 2 20 _ sub' cert_2
  · exact good_sound (a := 2517) (b := 13866) sub' (by decide)
  · exact good_sound (a := 2135) (b := 13352) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2143) (b := 12320) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2517) (b := 29738) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2453) (b := 29802) sub' (by decide)
  · exact good_sound (a := 2078) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2076) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2072) (b := 25537) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2452) (b := 29803) sub' (by decide)
  · exact good_sound (a := 2324) (b := 29931) sub' (by decide)
  · exact good_sound (a := 2580) (b := 29931) sub' (by decide)
  · exact good_sound (a := 3096) (b := 25537) sub' (by decide)
  · exact good_sound (a := 2064) (b := 30703) sub' (by decide)
  · exact good_sound (a := 6168) (b := 25537) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 18462) (b := 9153) sub' (by decide)

private def g_s5 : Graph := extend g_0 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 64 (extend g_s5 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 80 (extend g_s5 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 81 (extend g_s5 13 8) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 83 (extend g_s6 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 86 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 91 (extend g_s6 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 96 (extend g_s6 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 100 (extend g_s6 2 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19578) (b := 9093) sub' (by decide)
  · exact sound deg 4 83 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 86 _ sub' cert_12
  · exact good_sound (a := 19546) (b := 9125) sub' (by decide)
  · exact sound deg 6 91 _ sub' cert_13
  · exact good_sound (a := 19578) (b := 9093) sub' (by decide)
  · exact good_sound (a := 19578) (b := 9093) sub' (by decide)
  · exact good_sound (a := 19578) (b := 9093) sub' (by decide)
  · exact sound deg 4 96 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 19546) (b := 13221) sub' (by decide)
  · exact good_sound (a := 19578) (b := 9093) sub' (by decide)
  · exact sound deg 3 100 _ sub' cert_15

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2517) (b := 13354) sub' (by decide)
  · exact good_sound (a := 3025) (b := 12332) sub' (by decide)
  · exact good_sound (a := 2135) (b := 12328) sub' (by decide)
  · exact sound deg 6 64 _ sub' cert_8
  · exact good_sound (a := 2143) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 80 _ sub' cert_9
  · exact sound deg 2 81 _ sub' cert_10
  · exact good_sound (a := 2517) (b := 13866) sub' (by decide)
  · exact good_sound (a := 2135) (b := 13352) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2143) (b := 12320) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2517) (b := 29738) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 102 (extend g_0 9 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18558) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18518) (b := 13225) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 18526) (b := 9121) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 18558) (b := 9089) sub' (by decide)
  · exact good_sound (a := 18558) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18518) (b := 14249) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 18526) (b := 13217) sub' (by decide)
  · exact good_sound (a := 18558) (b := 9089) sub' (by decide)
  · exact sound deg 3 102 _ sub' cert_16

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30086

theorem PEqualNP.Outside.L_lib_30086 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30086.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
