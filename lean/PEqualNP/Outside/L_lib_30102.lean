import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30102

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 10], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [4, 5], [5, 6], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 10 ∧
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
  a.testBit 3 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [96, 0, 0, 1, 3, 96, 22, 96, 0, 61, 96, 63, 96, 96]), (3, [97, 98, 2, 0, 0, 99, 100, 101, 102, 103, 0, 104, 105, 106]), (9, [107, 107, 0, 0, 107, 107, 107, 107, 107, 0, 107, 107, 107, 107]), (2, [108, 4, 0, 0, 0, 108, 9, 108, 108, 12, 108, 19, 108, 108]), (11, [109, 5, 7, 110, 110, 0, 0, 111, 112, 113, 8, 0, 114, 115]), (6, [0, 0, 6, 116, 116, 117, 0, 118, 119, 120, 117, 116, 117, 117]), (3, [121, 122, 123, 0, 0, 124, 125, 126, 127, 103, 0, 128, 129, 130]), (3, [131, 122, 123, 0, 0, 132, 133, 134, 135, 103, 0, 136, 137, 138]), (3, [139, 122, 123, 0, 0, 140, 141, 142, 143, 103, 0, 144, 145, 146]), (11, [109, 147, 10, 110, 110, 0, 0, 111, 112, 113, 11, 0, 114, 115]), (3, [131, 122, 123, 0, 0, 132, 133, 134, 135, 103, 0, 136, 137, 138]), (3, [139, 122, 123, 0, 0, 140, 141, 142, 143, 103, 0, 144, 145, 146]), (11, [109, 13, 16, 110, 110, 0, 0, 111, 112, 17, 18, 0, 114, 115]), (6, [0, 0, 14, 116, 116, 117, 0, 118, 119, 15, 117, 116, 117, 117]), (1, [148, 0, 0, 149, 149, 150, 151, 152, 153, 0, 150, 149, 154, 155]), (1, [148, 0, 0, 149, 149, 156, 151, 152, 153, 0, 156, 149, 154, 155]), (1, [157, 0, 0, 151, 151, 157, 157, 157, 157, 0, 157, 151, 157, 157]), (1, [158, 0, 0, 151, 151, 158, 158, 158, 158, 0, 158, 151, 158, 158]), (3, [139, 122, 123, 0, 0, 140, 141, 142, 143, 103, 0, 144, 145, 146]), (4, [159, 160, 20, 161, 0, 0, 162, 163, 164, 165, 21, 0, 166, 167]), (3, [168, 122, 123, 0, 0, 169, 170, 171, 172, 103, 0, 173, 174, 175]), (3, [176, 122, 123, 0, 0, 177, 178, 179, 180, 103, 0, 181, 182, 183]), (3, [23, 122, 123, 0, 0, 32, 100, 33, 34, 103, 0, 104, 35, 44]), (13, [0, 184, 185, 24, 186, 186, 0, 187, 188, 189, 186, 186, 186, 0]), (11, [25, 190, 131, 191, 139, 0, 0, 192, 193, 194, 139, 0, 195, 196]), (4, [26, 197, 168, 198, 0, 0, 29, 199, 200, 201, 176, 0, 202, 203]), (6, [0, 0, 121, 27, 204, 204, 0, 205, 206, 28, 204, 204, 204, 204]), (9, [207, 208, 0, 0, 208, 208, 208, 207, 207, 0, 208, 208, 208, 208]), (1, [209, 0, 0, 209, 210, 211, 210, 212, 213, 0, 210, 214, 215, 216]), (6, [0, 0, 121, 30, 204, 204, 0, 205, 206, 31, 204, 204, 204, 204]), (9, [217, 208, 0, 0, 208, 208, 208, 217, 217, 0, 208, 208, 208, 208]), (1, [209, 0, 0, 209, 210, 211, 210, 212, 213, 0, 210, 214, 215, 216])]
private def br_1 : List (Nat × List Nat) := [(11, [218, 219, 220, 191, 191, 0, 0, 221, 222, 223, 140, 0, 224, 225]), (6, [0, 0, 126, 226, 227, 227, 0, 226, 228, 229, 227, 227, 227, 227]), (6, [0, 0, 127, 230, 231, 231, 0, 226, 230, 232, 231, 231, 231, 231]), (5, [233, 234, 235, 36, 236, 0, 0, 237, 238, 239, 240, 236, 0, 241]), (11, [242, 219, 220, 191, 191, 0, 0, 243, 244, 223, 145, 0, 37, 245]), (4, [246, 247, 248, 198, 0, 0, 38, 249, 250, 251, 182, 0, 41, 252]), (13, [0, 253, 254, 195, 195, 255, 0, 39, 40, 256, 255, 257, 255, 0]), (0, [0, 0, 258, 259, 260, 261, 262, 0, 263, 264, 261, 265, 261, 261]), (7, [266, 0, 267, 268, 269, 266, 270, 0, 0, 271, 266, 272, 266, 266]), (13, [0, 253, 254, 195, 195, 273, 0, 42, 43, 256, 273, 195, 273, 0]), (0, [0, 0, 258, 259, 260, 274, 262, 0, 263, 264, 274, 275, 274, 274]), (7, [276, 0, 267, 268, 269, 276, 270, 0, 0, 271, 276, 277, 276, 276]), (12, [278, 279, 280, 45, 281, 282, 0, 283, 284, 285, 282, 281, 0, 0]), (11, [286, 219, 220, 191, 191, 0, 0, 287, 288, 223, 146, 0, 289, 46]), (4, [290, 247, 248, 198, 0, 0, 47, 291, 292, 251, 183, 0, 293, 54]), (5, [294, 295, 296, 48, 297, 0, 0, 298, 299, 300, 301, 302, 0, 51]), (13, [0, 303, 304, 305, 196, 255, 0, 49, 50, 306, 255, 257, 255, 0]), (0, [0, 0, 307, 308, 309, 261, 310, 0, 311, 312, 261, 265, 261, 261]), (7, [266, 0, 313, 314, 315, 266, 316, 0, 0, 317, 266, 272, 266, 266]), (13, [0, 303, 304, 305, 196, 255, 0, 52, 53, 306, 255, 257, 255, 0]), (0, [0, 0, 307, 308, 309, 261, 310, 0, 311, 312, 261, 265, 261, 261]), (7, [266, 0, 313, 314, 315, 266, 316, 0, 0, 317, 266, 272, 266, 266]), (5, [294, 295, 296, 55, 297, 0, 0, 298, 299, 300, 240, 318, 0, 58]), (13, [0, 303, 304, 305, 203, 273, 0, 56, 57, 306, 273, 196, 273, 0]), (0, [0, 0, 307, 308, 309, 274, 310, 0, 311, 312, 274, 319, 274, 274]), (7, [276, 0, 313, 314, 315, 276, 316, 0, 0, 317, 276, 320, 276, 276]), (13, [0, 303, 304, 305, 203, 273, 0, 59, 60, 306, 273, 196, 273, 0]), (0, [0, 0, 307, 308, 309, 274, 310, 0, 311, 312, 274, 319, 274, 274]), (7, [276, 0, 313, 314, 315, 276, 316, 0, 0, 317, 276, 320, 276, 276]), (3, [321, 98, 62, 0, 0, 322, 100, 323, 324, 103, 0, 104, 325, 326]), (9, [107, 107, 0, 0, 107, 107, 107, 107, 107, 0, 107, 107, 107, 107]), (2, [108, 64, 0, 0, 0, 108, 69, 108, 108, 72, 108, 79, 108, 108])]
private def br_2 : List (Nat × List Nat) := [(11, [109, 65, 67, 110, 110, 0, 0, 111, 112, 113, 68, 0, 114, 115]), (6, [0, 0, 66, 116, 116, 117, 0, 118, 119, 120, 117, 116, 117, 117]), (3, [121, 122, 123, 0, 0, 124, 125, 126, 127, 103, 0, 327, 129, 130]), (3, [131, 122, 123, 0, 0, 132, 133, 134, 135, 103, 0, 104, 137, 138]), (3, [139, 122, 123, 0, 0, 140, 141, 142, 143, 103, 0, 104, 145, 146]), (11, [109, 147, 70, 110, 110, 0, 0, 111, 112, 113, 71, 0, 114, 115]), (3, [131, 122, 123, 0, 0, 132, 133, 134, 135, 103, 0, 104, 137, 138]), (3, [139, 122, 123, 0, 0, 140, 141, 142, 143, 103, 0, 104, 145, 146]), (11, [109, 73, 76, 110, 110, 0, 0, 111, 112, 77, 78, 0, 114, 115]), (6, [0, 0, 74, 116, 116, 117, 0, 118, 119, 75, 117, 116, 117, 117]), (1, [148, 0, 0, 149, 149, 150, 151, 152, 153, 0, 150, 149, 154, 155]), (1, [148, 0, 0, 149, 149, 156, 151, 152, 153, 0, 156, 149, 154, 155]), (1, [157, 0, 0, 151, 151, 157, 157, 157, 157, 0, 157, 151, 157, 157]), (1, [158, 0, 0, 151, 151, 158, 158, 158, 158, 0, 158, 151, 158, 158]), (3, [139, 122, 123, 0, 0, 140, 141, 142, 143, 103, 0, 104, 145, 146]), (3, [80, 122, 123, 0, 0, 86, 328, 87, 88, 103, 0, 104, 89, 94]), (11, [329, 81, 131, 329, 139, 0, 0, 330, 331, 332, 139, 0, 333, 334]), (13, [0, 335, 185, 82, 186, 186, 0, 336, 337, 338, 186, 186, 186, 0]), (4, [83, 339, 168, 161, 0, 0, 340, 199, 200, 341, 176, 0, 342, 343]), (6, [0, 0, 121, 84, 204, 204, 0, 205, 206, 85, 204, 204, 204, 204]), (9, [207, 208, 0, 0, 208, 208, 208, 207, 207, 0, 208, 208, 208, 208]), (1, [209, 0, 0, 209, 344, 211, 210, 212, 213, 0, 210, 214, 215, 216]), (4, [345, 346, 347, 161, 0, 0, 348, 349, 350, 165, 177, 0, 351, 352]), (6, [0, 0, 126, 353, 227, 227, 0, 353, 228, 354, 227, 227, 227, 227]), (6, [0, 0, 127, 355, 231, 231, 0, 353, 355, 356, 231, 231, 231, 231]), (4, [246, 346, 347, 161, 0, 0, 348, 249, 250, 165, 182, 0, 90, 252]), (5, [357, 358, 359, 91, 236, 0, 0, 360, 361, 362, 240, 363, 0, 364]), (10, [365, 365, 365, 92, 0, 0, 365, 365, 365, 365, 0, 365, 366, 367]), (11, [368, 93, 137, 333, 145, 0, 0, 369, 370, 371, 145, 0, 333, 372]), (6, [0, 0, 373, 374, 375, 117, 0, 376, 377, 378, 117, 379, 117, 117]), (11, [334, 95, 138, 334, 146, 0, 0, 380, 381, 382, 146, 0, 333, 334]), (6, [0, 0, 130, 383, 384, 117, 0, 385, 386, 387, 117, 384, 117, 117])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(2142, 13729), (393, 15990), (522, 15861), (12713, 3670), (586, 15797), (392, 15991), (264, 16119), (520, 15863), (2634, 13749), (12681, 3702), (8585, 7798), (12, 16371), (2650, 13733), (2457, 13926), (2072, 14311), (2456, 13927), (2328, 14055), (2584, 13799), (14745, 1638), (10649, 5734), (2136, 14247), (2078, 13408), (2520, 13863), (2392, 13991), (2648, 13735), (523, 15476), (14, 15857), (12, 15857), (12843, 3156), (76, 15793), (650, 15476), (778, 15476)]
private def lf_1 : List (Nat × Nat) := [(2062, 13809), (12811, 3188), (8715, 7284), (523, 3092), (619, 3092), (587, 3092), (650, 3092), (778, 3092), (2060, 13809), (4683, 3092), (8715, 3092), (15, 3088), (111, 3088), (79, 3088), (142, 3088), (268, 3088), (2126, 13745), (4175, 3088), (8207, 3088), (2586, 13797), (2075, 13924), (2074, 14309), (2140, 13731), (2138, 14245), (2202, 13924), (2330, 13924), (14363, 1636), (10267, 5732), (2648, 13731), (2076, 13795), (2584, 13795), (409, 15974)]
private def lf_2 : List (Nat × Nat) := [(538, 15845), (24, 16359), (602, 15781), (408, 15975), (280, 16103), (536, 15847), (12697, 3686), (8601, 7782), (523, 1044), (619, 1044), (587, 1044), (650, 1044), (778, 1044), (2667, 1044), (4683, 1044), (8715, 1044), (15, 1040), (111, 1040), (79, 1040), (142, 1040), (268, 1040), (2159, 1040), (4175, 1040), (8207, 1040), (457, 15926), (523, 15412), (15, 15408), (523, 15796), (523, 15668), (457, 15924), (457, 3606), (2072, 13793)]
private def lf_3 : List (Nat × Nat) := [(523, 3476), (523, 3348), (457, 3604), (14360, 1505), (10264, 5601), (457, 1558), (24, 13793), (523, 1428), (523, 1300), (457, 1556), (12312, 1505), (8216, 5601), (15, 15472), (15, 15856), (15, 15728), (2136, 14243), (397, 15986), (11, 15988), (397, 15474), (12331, 3668), (139, 15988), (267, 15988), (2059, 13940), (12299, 3700), (8203, 7796), (88, 14243), (618, 3477), (2078, 13793), (2076, 13793), (619, 3476), (619, 3348), (2584, 13793)]
private def lf_4 : List (Nat × Nat) := [(618, 15765), (618, 11669), (456, 15927), (142, 15472), (142, 15728), (968, 15415), (328, 16055), (268, 15472), (840, 15543), (4682, 3509), (4553, 3638), (4683, 3124), (4175, 3120), (4683, 3508), (4683, 3380), (4553, 3636), (2143, 1056), (4682, 11701), (4682, 3477), (4683, 3476), (4683, 3348), (4682, 11669), (4682, 1429), (30, 13793), (28, 13793), (4683, 1428), (4683, 1300), (536, 13793), (4682, 9621), (14366, 1505), (14364, 1505), (95, 13344)]
private def lf_5 : List (Nat × Nat) := [(14872, 1505), (95, 15392), (12938, 3189), (12297, 3702), (12430, 3185), (94, 13345), (14494, 1121), (14494, 1377), (12809, 3190), (94, 15393), (94, 13473), (13066, 3317), (12425, 3702), (12556, 3313), (14620, 1249), (12937, 3190), (94, 15521), (2143, 13344), (2142, 13345), (12446, 3169), (2142, 13473), (12572, 3297), (8778, 7605), (8649, 7734), (8715, 7220), (8207, 7216), (2143, 5152), (8715, 7604), (8715, 7476), (8649, 7732), (8778, 3477), (8715, 3476)]
private def lf_6 : List (Nat × Nat) := [(8715, 3348), (6168, 1505), (8778, 1429), (8715, 1428), (8715, 1300), (4120, 1505), (8778, 3509), (8649, 3638), (8715, 3124), (8207, 3120), (8715, 3508), (8715, 3380), (8649, 3636), (95, 1056), (95, 3104), (10270, 5601), (10268, 5601), (8200, 8183), (10776, 5601), (8842, 7285), (8201, 7798), (8334, 7281), (10398, 5217), (10398, 5473), (8713, 7286), (8970, 7413), (8329, 7798), (8460, 7409), (10524, 5345), (8841, 7286), (8223, 3104), (8350, 7265)]
private def lf_7 : List (Nat × Nat) := [(8476, 7393), (905, 15478), (13225, 3158), (904, 15479), (776, 15607), (13193, 3190), (9097, 7286), (2570, 13813), (78, 15793), (2441, 13942), (15, 3472), (15, 3344), (2953, 13430), (14729, 1654), (10633, 5750), (2505, 13878), (15, 15792), (15, 15664), (2505, 13876), (2505, 1558), (14761, 1622), (2505, 1556), (12312, 4071), (8216, 8167), (27, 15972), (618, 1429), (30, 15841), (28, 15841), (94, 15777), (619, 1428), (619, 1300), (618, 13717)]
private def lf_8 : List (Nat × Nat) := [(618, 9621), (2504, 13879), (3016, 13367), (2376, 14007), (2888, 13495), (4190, 3489), (6601, 1590), (4699, 3108), (4191, 3488), (4191, 3360), (6601, 1588), (4191, 3104), (4190, 11681), (56, 4039), (56, 16327), (56, 12231), (4174, 3473), (4175, 3472), (4175, 3344), (15241, 1142), (4174, 11665), (12827, 3172), (4168, 3606), (12303, 3184), (12319, 3552), (12319, 3424), (4680, 3094), (12319, 3168), (8207, 3472), (8207, 3344), (11145, 5238), (8264, 3606)]
private def lf_9 : List (Nat × Nat) := [(8207, 7280), (8207, 7664), (8207, 7536), (8776, 3094)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 96 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 96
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
private theorem cert_0 : check 3 1 (extend g_0 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_0 8 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 23 (extend g_s1 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 32 (extend g_s1 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 33 (extend g_s1 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 34 (extend g_s1 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 35 (extend g_s1 3 12) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 3 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 45 (extend g_s2 12 3) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8778) (b := 7605) sub' (by decide)
  · exact good_sound (a := 8649) (b := 7734) sub' (by decide)
  · exact good_sound (a := 8715) (b := 7220) sub' (by decide)
  · exact sound deg 6 45 _ sub' cert_7
  · exact good_sound (a := 8207) (b := 7216) sub' (by decide)
  · exact good_sound (a := 2143) (b := 5152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8715) (b := 7604) sub' (by decide)
  · exact good_sound (a := 8715) (b := 7476) sub' (by decide)
  · exact good_sound (a := 8649) (b := 7732) sub' (by decide)
  · exact good_sound (a := 2143) (b := 5152) sub' (by decide)
  · exact good_sound (a := 8207) (b := 7216) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 23 _ sub' cert_2
  · exact good_sound (a := 14) (b := 15857) sub' (by decide)
  · exact good_sound (a := 12) (b := 15857) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 32 _ sub' cert_3
  · exact good_sound (a := 586) (b := 15797) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_4
  · exact sound deg 2 34 _ sub' cert_5
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2634) (b := 13749) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_6
  · exact node_2 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 61 (extend g_0 8 9) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 64 (extend g_s3 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 69 (extend g_s3 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 72 (extend g_s3 2 9) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 80 (extend g_s4 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 86 (extend g_s4 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 87 (extend g_s4 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 88 (extend g_s4 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 89 (extend g_s4 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 94 (extend g_s4 3 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 80 _ sub' cert_12
  · exact good_sound (a := 14) (b := 15857) sub' (by decide)
  · exact good_sound (a := 12) (b := 15857) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 86 _ sub' cert_13
  · exact good_sound (a := 78) (b := 15793) sub' (by decide)
  · exact sound deg 2 87 _ sub' cert_14
  · exact sound deg 2 88 _ sub' cert_15
  · exact good_sound (a := 520) (b := 15863) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2634) (b := 13749) sub' (by decide)
  · exact sound deg 6 89 _ sub' cert_16
  · exact sound deg 3 94 _ sub' cert_17

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2650) (b := 13733) sub' (by decide)
  · exact sound deg 4 64 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2650) (b := 13733) sub' (by decide)
  · exact sound deg 3 69 _ sub' cert_10
  · exact good_sound (a := 2650) (b := 13733) sub' (by decide)
  · exact good_sound (a := 2650) (b := 13733) sub' (by decide)
  · exact sound deg 4 72 _ sub' cert_11
  · exact good_sound (a := 2650) (b := 13733) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2650) (b := 13733) sub' (by decide)
  · exact good_sound (a := 2650) (b := 13733) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2142) (b := 13729) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 1 _ sub' cert_0
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 2142) (b := 13729) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2142) (b := 13729) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 61 _ sub' cert_8
  · exact good_sound (a := 2142) (b := 13729) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2142) (b := 13729) sub' (by decide)
  · exact good_sound (a := 2142) (b := 13729) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30102

theorem PEqualNP.Outside.L_lib_30102 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 10], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [4, 5], [5, 6], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30102.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
