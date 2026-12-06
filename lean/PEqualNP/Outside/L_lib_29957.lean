import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29957

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 10], [3, 7], [4, 5], [5, 8], [8, 13], [1, 9], [3, 12], [0, 1], [1, 2], [2, 11], [2, 3], [3, 4], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 7 ∧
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
  a.testBit 6 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 111, 0, 0, 111, 51, 61, 111, 111, 67, 111, 0, 111, 97]), (8, [0, 0, 112, 113, 114, 113, 2, 114, 0, 115, 49, 50, 114, 113]), (4, [116, 116, 117, 118, 0, 0, 3, 119, 0, 120, 116, 116, 119, 121]), (12, [122, 122, 123, 0, 0, 124, 4, 125, 126, 127, 122, 122, 0, 128]), (6, [129, 0, 5, 130, 131, 132, 0, 25, 133, 0, 134, 135, 136, 137]), (9, [138, 0, 0, 139, 140, 141, 142, 6, 143, 0, 144, 145, 146, 147]), (7, [148, 148, 149, 0, 7, 150, 16, 0, 151, 152, 148, 148, 0, 153]), (2, [154, 8, 0, 0, 155, 156, 157, 0, 158, 159, 10, 12, 160, 161]), (0, [0, 0, 9, 162, 162, 162, 0, 162, 162, 163, 164, 165, 162, 162]), (13, [0, 166, 167, 168, 168, 168, 166, 168, 0, 169, 170, 171, 168, 0]), (1, [172, 0, 0, 172, 172, 172, 11, 172, 172, 173, 0, 174, 172, 172]), (0, [0, 0, 175, 176, 176, 176, 0, 176, 176, 177, 175, 175, 176, 176]), (10, [178, 178, 0, 178, 178, 178, 13, 178, 178, 179, 0, 0, 178, 178]), (0, [0, 0, 180, 181, 181, 181, 0, 181, 181, 182, 14, 180, 181, 181]), (1, [183, 0, 0, 183, 184, 183, 175, 183, 185, 186, 0, 15, 187, 183]), (13, [0, 188, 189, 190, 190, 190, 188, 190, 0, 191, 192, 189, 190, 0]), (2, [154, 17, 0, 0, 155, 156, 157, 0, 158, 159, 19, 21, 160, 161]), (0, [0, 0, 18, 162, 162, 162, 0, 162, 162, 163, 164, 165, 162, 162]), (13, [0, 166, 167, 168, 168, 168, 166, 168, 0, 169, 170, 171, 168, 0]), (1, [172, 0, 0, 172, 172, 172, 20, 172, 172, 173, 0, 174, 172, 172]), (0, [0, 0, 175, 176, 176, 176, 0, 176, 176, 177, 175, 175, 176, 176]), (10, [178, 178, 0, 178, 178, 178, 22, 178, 178, 179, 0, 0, 178, 178]), (0, [0, 0, 180, 181, 181, 181, 0, 181, 181, 182, 23, 180, 181, 181]), (1, [183, 0, 0, 183, 184, 183, 175, 183, 185, 186, 0, 24, 187, 183]), (13, [0, 188, 189, 190, 190, 190, 188, 190, 0, 191, 192, 189, 190, 0]), (9, [138, 0, 0, 139, 140, 141, 142, 26, 143, 0, 144, 145, 146, 147]), (7, [193, 193, 149, 0, 27, 194, 38, 0, 195, 152, 193, 193, 0, 196]), (2, [197, 28, 0, 0, 198, 199, 159, 0, 200, 159, 30, 33, 201, 202]), (0, [0, 0, 29, 162, 162, 162, 0, 162, 162, 163, 164, 165, 162, 162]), (13, [0, 166, 167, 168, 168, 168, 166, 168, 0, 169, 170, 171, 168, 0]), (0, [0, 0, 31, 203, 203, 203, 0, 203, 203, 204, 32, 205, 203, 203]), (1, [206, 0, 0, 206, 184, 206, 175, 206, 185, 186, 0, 207, 187, 206])]
private def br_1 : List (Nat × List Nat) := [(1, [206, 0, 0, 206, 184, 206, 175, 206, 185, 186, 0, 207, 187, 206]), (10, [208, 208, 0, 208, 208, 208, 34, 208, 208, 37, 0, 0, 208, 208]), (0, [0, 0, 180, 181, 181, 181, 0, 181, 181, 182, 35, 180, 181, 181]), (1, [209, 0, 0, 209, 184, 209, 175, 209, 185, 186, 0, 36, 187, 209]), (13, [0, 188, 189, 190, 190, 190, 188, 190, 0, 191, 192, 189, 190, 0]), (0, [0, 0, 210, 211, 211, 211, 0, 211, 211, 212, 213, 210, 211, 211]), (2, [197, 39, 0, 0, 198, 199, 159, 0, 200, 159, 41, 44, 201, 202]), (0, [0, 0, 40, 162, 162, 162, 0, 162, 162, 163, 164, 165, 162, 162]), (13, [0, 166, 167, 168, 168, 168, 166, 168, 0, 169, 170, 171, 168, 0]), (0, [0, 0, 42, 203, 203, 203, 0, 203, 203, 204, 43, 205, 203, 203]), (1, [206, 0, 0, 206, 184, 206, 175, 206, 185, 186, 0, 207, 187, 206]), (1, [206, 0, 0, 206, 184, 206, 175, 206, 185, 186, 0, 207, 187, 206]), (10, [208, 208, 0, 208, 208, 208, 45, 208, 208, 48, 0, 0, 208, 208]), (0, [0, 0, 180, 181, 181, 181, 0, 181, 181, 182, 46, 180, 181, 181]), (1, [209, 0, 0, 209, 184, 209, 175, 209, 185, 186, 0, 47, 187, 209]), (13, [0, 188, 189, 190, 190, 190, 188, 190, 0, 191, 192, 189, 190, 0]), (0, [0, 0, 210, 211, 211, 211, 0, 211, 211, 212, 213, 210, 211, 211]), (1, [214, 0, 0, 215, 216, 217, 218, 216, 216, 219, 0, 220, 216, 221]), (10, [222, 223, 0, 224, 225, 226, 223, 225, 225, 227, 0, 0, 225, 228]), (3, [229, 52, 230, 0, 0, 0, 231, 232, 54, 233, 57, 59, 232, 234]), (0, [0, 0, 235, 53, 236, 236, 0, 236, 236, 237, 238, 239, 236, 236]), (2, [197, 162, 0, 0, 240, 241, 162, 0, 242, 243, 203, 211, 244, 202]), (0, [0, 0, 245, 55, 246, 246, 0, 246, 56, 247, 248, 249, 246, 246]), (2, [197, 162, 0, 0, 240, 199, 162, 0, 242, 243, 203, 211, 244, 202]), (13, [0, 250, 250, 250, 251, 251, 250, 251, 0, 252, 253, 254, 251, 0]), (1, [255, 0, 0, 58, 256, 257, 258, 259, 260, 261, 0, 262, 263, 264]), (2, [265, 266, 0, 0, 267, 268, 266, 0, 269, 270, 206, 209, 271, 272]), (2, [273, 274, 0, 0, 275, 276, 274, 0, 277, 278, 279, 60, 280, 281]), (10, [282, 283, 0, 208, 284, 285, 283, 208, 286, 287, 0, 0, 288, 289]), (0, [0, 0, 290, 291, 291, 291, 0, 291, 291, 292, 62, 65, 291, 291]), (2, [197, 164, 0, 0, 293, 199, 164, 0, 294, 295, 63, 64, 296, 202]), (1, [206, 0, 0, 206, 297, 206, 175, 206, 185, 186, 0, 298, 299, 206])]
private def br_2 : List (Nat × List Nat) := [(1, [209, 0, 0, 209, 297, 209, 175, 209, 185, 186, 0, 298, 299, 209]), (2, [197, 165, 0, 0, 300, 199, 165, 0, 301, 302, 205, 66, 303, 202]), (10, [208, 180, 0, 208, 304, 208, 180, 208, 305, 210, 0, 0, 306, 208]), (0, [0, 0, 307, 308, 308, 308, 0, 308, 308, 68, 92, 95, 308, 308]), (13, [0, 309, 310, 311, 311, 311, 309, 311, 0, 69, 309, 309, 311, 0]), (3, [312, 237, 313, 0, 0, 0, 237, 314, 247, 70, 237, 237, 314, 91]), (5, [71, 315, 316, 317, 318, 0, 315, 318, 0, 81, 315, 315, 318, 0]), (6, [319, 0, 320, 321, 322, 323, 0, 72, 324, 0, 325, 326, 327, 328]), (10, [329, 330, 0, 73, 331, 332, 330, 333, 334, 77, 0, 0, 335, 336]), (8, [0, 0, 337, 338, 339, 339, 74, 339, 0, 340, 76, 341, 339, 339]), (9, [138, 0, 0, 342, 343, 344, 142, 75, 143, 0, 345, 346, 347, 348]), (2, [349, 163, 0, 0, 350, 351, 163, 0, 352, 159, 204, 212, 353, 354]), (1, [355, 0, 0, 356, 357, 358, 177, 359, 360, 219, 0, 361, 362, 363]), (8, [0, 0, 364, 365, 339, 339, 78, 339, 0, 366, 80, 227, 339, 339]), (9, [138, 0, 0, 342, 343, 344, 142, 79, 143, 0, 367, 346, 347, 348]), (2, [349, 163, 0, 0, 350, 351, 163, 0, 352, 159, 204, 212, 353, 354]), (1, [355, 0, 0, 356, 357, 358, 177, 359, 360, 219, 0, 361, 362, 363]), (6, [319, 0, 368, 369, 370, 371, 0, 82, 324, 0, 372, 373, 374, 328]), (10, [329, 330, 0, 83, 331, 375, 330, 333, 334, 87, 0, 0, 335, 376]), (8, [0, 0, 337, 338, 339, 339, 84, 339, 0, 377, 86, 341, 339, 339]), (9, [138, 0, 0, 342, 343, 378, 142, 85, 143, 0, 345, 346, 347, 348]), (2, [349, 163, 0, 0, 350, 379, 163, 0, 352, 159, 204, 212, 353, 380]), (1, [355, 0, 0, 356, 357, 381, 177, 359, 360, 219, 0, 361, 362, 363]), (8, [0, 0, 364, 365, 339, 339, 88, 339, 0, 382, 90, 227, 339, 339]), (9, [138, 0, 0, 342, 343, 378, 142, 89, 143, 0, 367, 346, 347, 348]), (2, [349, 163, 0, 0, 350, 379, 163, 0, 352, 159, 204, 212, 353, 380]), (1, [355, 0, 0, 356, 357, 381, 177, 359, 360, 219, 0, 361, 362, 363]), (5, [383, 315, 316, 317, 384, 0, 315, 384, 0, 385, 315, 315, 384, 0]), (2, [197, 164, 0, 0, 293, 199, 164, 0, 294, 295, 93, 94, 296, 202]), (1, [206, 0, 0, 206, 386, 206, 177, 206, 387, 186, 0, 388, 389, 206]), (1, [209, 0, 0, 209, 386, 209, 177, 209, 387, 186, 0, 388, 389, 209]), (2, [197, 165, 0, 0, 300, 199, 165, 0, 301, 302, 205, 96, 303, 202])]
private def br_3 : List (Nat × List Nat) := [(10, [208, 182, 0, 208, 390, 208, 182, 208, 391, 210, 0, 0, 392, 208]), (5, [393, 98, 394, 395, 395, 0, 396, 395, 0, 397, 105, 109, 395, 0]), (8, [0, 0, 398, 399, 400, 399, 99, 400, 0, 401, 402, 403, 400, 404]), (4, [121, 121, 405, 406, 0, 0, 100, 407, 0, 408, 121, 121, 407, 121]), (9, [138, 0, 0, 139, 140, 141, 142, 101, 143, 0, 409, 410, 411, 147]), (12, [128, 128, 412, 0, 0, 124, 102, 125, 128, 413, 128, 128, 0, 128]), (0, [0, 0, 414, 103, 415, 104, 0, 415, 415, 416, 417, 418, 415, 419]), (2, [197, 162, 0, 0, 420, 421, 162, 0, 242, 243, 203, 211, 422, 202]), (2, [197, 162, 0, 0, 420, 199, 162, 0, 242, 243, 203, 211, 422, 202]), (9, [138, 0, 0, 423, 424, 423, 142, 106, 425, 0, 423, 423, 426, 147]), (1, [427, 0, 0, 107, 428, 108, 429, 430, 431, 432, 0, 433, 434, 435]), (2, [436, 437, 0, 0, 438, 439, 437, 0, 440, 441, 206, 209, 442, 443]), (2, [436, 437, 0, 0, 438, 199, 437, 0, 440, 441, 206, 209, 442, 443]), (2, [444, 445, 0, 0, 446, 199, 445, 0, 447, 448, 449, 110, 450, 451]), (10, [452, 453, 0, 208, 454, 208, 453, 208, 455, 456, 0, 0, 457, 458])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(8813, 7570), (3139, 12732), (3139, 12728), (8303, 4496), (3139, 13244), (876, 7315), (3139, 4252), (3139, 4248), (366, 4240), (3139, 4764), (876, 15507), (604, 7299), (3139, 4228), (604, 15779), (94, 4224), (604, 7555), (3139, 4740), (604, 15747), (65, 15806), (8297, 7574), (80, 15791), (8289, 7582), (320, 15551), (3137, 12734), (2113, 13758), (4160, 11711), (8257, 7614), (577, 15806), (8809, 7574), (592, 15791), (8801, 7582), (576, 15807)]
private def lf_1 : List (Nat × Nat) := [(832, 15551), (3649, 12734), (2625, 13758), (4672, 11711), (8769, 7614), (92, 3203), (3139, 132), (92, 11683), (92, 3459), (94, 640), (92, 11651), (69, 15802), (84, 15787), (8293, 7578), (68, 15803), (324, 15547), (580, 15803), (4164, 11707), (8261, 7610), (70, 12729), (70, 13241), (70, 15801), (70, 14777), (11370, 4501), (3139, 12476), (70, 12472), (70, 12984), (70, 15544), (70, 14520), (1092, 12731), (1092, 13243), (1092, 14779)]
private def lf_2 : List (Nat × Nat) := [(66, 15805), (66, 12729), (66, 16317), (2116, 13755), (2116, 14267), (1090, 14781), (1090, 12729), (1090, 15293), (2116, 12731), (82, 15789), (322, 15549), (578, 15805), (4162, 11709), (8302, 7569), (1090, 14524), (1090, 12472), (1090, 15036), (2115, 13500), (604, 3203), (604, 11683), (604, 3459), (604, 11651), (581, 15802), (596, 15787), (8805, 7578), (836, 15547), (4676, 11707), (8773, 7610), (1094, 12729), (1094, 13241), (1094, 14777), (1604, 12731)]
private def lf_3 : List (Nat × Nat) := [(1604, 14779), (2628, 13755), (2628, 12731), (1602, 14781), (2118, 12729), (2118, 13241), (2118, 14265), (67, 15804), (8299, 7572), (8813, 4498), (8291, 7580), (66, 15804), (578, 15804), (2115, 13756), (8259, 7612), (1091, 14780), (1090, 14780), (9323, 6548), (8813, 5522), (9315, 6556), (1602, 14780), (9283, 6588), (589, 15794), (3426, 4236), (588, 15795), (3426, 4232), (3426, 4748), (8781, 7602), (3146, 12725), (78, 12721), (3146, 13237), (78, 15793)]
private def lf_4 : List (Nat × Nat) := [(78, 14769), (342, 12457), (869, 7306), (326, 12473), (582, 12729), (4438, 8361), (3402, 12469), (334, 12465), (3402, 12981), (334, 15537), (334, 14513), (8302, 4497), (334, 12464), (8814, 4497), (334, 15536), (334, 14512), (67, 7308), (338, 7308), (354, 7308), (66, 7308), (1612, 12723), (322, 7308), (578, 7308), (2402, 5260), (4434, 3212), (8259, 7308), (71, 7304), (70, 7304), (342, 7304), (358, 7304), (326, 7304), (582, 7304)]
private def lf_5 : List (Nat × Nat) := [(4438, 3208), (8263, 7304), (71, 6280), (70, 6280), (342, 6280), (358, 6280), (326, 6280), (582, 6280), (1094, 6280), (4438, 2184), (8263, 6280), (1091, 6284), (1090, 6284), (1362, 6284), (1378, 6284), (1346, 6284), (1602, 6284), (5458, 2188), (9283, 6284), (3138, 12733), (3138, 12729), (3138, 13245), (342, 15529), (326, 15545), (582, 15801), (4438, 11433), (338, 15533), (2114, 13757), (4434, 11437), (342, 14505), (326, 14521), (582, 14777)]
private def lf_6 : List (Nat × Nat) := [(4438, 10409), (1362, 14509), (1346, 14525), (5458, 10413), (3650, 12733), (3650, 12729), (11370, 5013), (3650, 12476), (3650, 12472), (3147, 12980), (3650, 4236), (3650, 4232), (3178, 5013), (3650, 4284), (3650, 4280), (590, 4272), (65, 16318), (109, 8082), (105, 8086), (113, 7822), (97, 8094), (321, 16062), (3177, 4502), (2153, 5526), (4209, 3726), (8257, 8126), (1091, 12988), (1090, 13245), (1362, 12973), (1123, 4748), (588, 13747), (1346, 12989)]
private def lf_7 : List (Nat × Nat) := [(5458, 8877), (9283, 4748), (1610, 12724), (3650, 12728), (590, 12720), (1131, 5012), (1610, 14772), (584, 15799), (848, 15535), (609, 7582), (1608, 12727), (2624, 13759), (4944, 11439), (8768, 7615), (71, 12984), (342, 12969), (103, 4744), (326, 12985), (4438, 8873), (8263, 4744), (67, 16316), (586, 15796), (338, 12973), (99, 8092), (588, 12723), (322, 12989), (2626, 13756), (4434, 8877), (8259, 8124), (1602, 12732), (1602, 12728), (3179, 5012)]
private def lf_8 : List (Nat × Nat) := [(1600, 12735), (8301, 8082), (8297, 8086), (369, 7822), (353, 7822), (11369, 4502), (10345, 5526), (4465, 3726), (1378, 4748), (9283, 4796), (9323, 5012), (608, 7583), (358, 4744), (8263, 4792), (354, 4748), (11371, 5012), (11594, 4789), (8271, 4272), (11339, 4788), (338, 16045), (322, 16061), (2626, 13757), (4434, 11949), (1362, 15021), (1346, 15037), (5458, 10925), (621, 15762), (11331, 4284), (11331, 4280), (620, 15763), (11331, 4796), (3178, 4500)]
private def lf_9 : List (Nat × Nat) := [(11331, 4536), (110, 4496), (3178, 5012), (110, 15760), (110, 14736), (110, 12688), (3178, 4244), (11331, 4248), (110, 4240), (3178, 4756), (11881, 4502), (10857, 5526), (4688, 11695), (3162, 4228), (94, 4736), (3178, 4501), (110, 4497), (110, 5009), (110, 15761), (110, 14737), (110, 12689), (86, 12713), (102, 4505), (4166, 8633), (3688, 4503), (849, 7340), (833, 7356), (4945, 3244), (67, 7356), (338, 7340), (66, 7356), (1644, 4499)]
private def lf_10 : List (Nat × Nat) := [(322, 7356), (578, 7356), (10307, 5308), (4434, 3244), (8259, 7356), (71, 7352), (70, 7352), (342, 7336), (1636, 4507), (326, 7352), (582, 7352), (4438, 3240), (8263, 7352), (71, 6328), (70, 6328), (342, 6312), (326, 6328), (582, 6328), (1094, 6328), (4438, 2216), (8263, 6328), (1091, 6332), (1090, 6332), (1362, 6316), (1346, 6332), (1602, 6332), (5458, 2220), (9283, 6332)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 111 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 111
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

private def g_s1 : Graph := extend g_0 11 0

private def g_s2 : Graph := extend g_s1 8 6

private def g_s3 : Graph := extend g_s2 4 6

private def g_s4 : Graph := extend g_s3 12 6

private def g_s5 : Graph := extend g_s4 6 2

private def g_s6 : Graph := extend g_s5 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 7 (extend g_s6 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 16 (extend g_s6 7 6) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 92) (b := 3203) sub' (by decide)
  · exact good_sound (a := 92) (b := 3203) sub' (by decide)
  · exact good_sound (a := 3139) (b := 132) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_0
  · exact good_sound (a := 92) (b := 11683) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 92) (b := 3459) sub' (by decide)
  · exact good_sound (a := 94) (b := 640) sub' (by decide)
  · exact good_sound (a := 92) (b := 3203) sub' (by decide)
  · exact good_sound (a := 92) (b := 3203) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 92) (b := 11651) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 577) (b := 15806) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8809) (b := 7574) sub' (by decide)
  · exact good_sound (a := 592) (b := 15791) sub' (by decide)
  · exact good_sound (a := 8801) (b := 7582) sub' (by decide)
  · exact good_sound (a := 576) (b := 15807) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 832) (b := 15551) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3649) (b := 12734) sub' (by decide)
  · exact good_sound (a := 2625) (b := 13758) sub' (by decide)
  · exact good_sound (a := 4672) (b := 11711) sub' (by decide)
  · exact good_sound (a := 8769) (b := 7614) sub' (by decide)

private def g_s7 : Graph := extend g_s4 6 7

private def g_s8 : Graph := extend g_s7 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 27 (extend g_s8 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 38 (extend g_s8 7 6) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 604) (b := 3203) sub' (by decide)
  · exact good_sound (a := 604) (b := 3203) sub' (by decide)
  · exact good_sound (a := 3139) (b := 132) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 27 _ sub' cert_2
  · exact good_sound (a := 604) (b := 11683) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 604) (b := 3459) sub' (by decide)
  · exact good_sound (a := 94) (b := 640) sub' (by decide)
  · exact good_sound (a := 604) (b := 3203) sub' (by decide)
  · exact good_sound (a := 604) (b := 3203) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 604) (b := 11651) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 577) (b := 15806) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8809) (b := 7574) sub' (by decide)
  · exact good_sound (a := 592) (b := 15791) sub' (by decide)
  · exact good_sound (a := 8801) (b := 7582) sub' (by decide)
  · exact good_sound (a := 576) (b := 15807) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 832) (b := 15551) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3649) (b := 12734) sub' (by decide)
  · exact good_sound (a := 2625) (b := 13758) sub' (by decide)
  · exact good_sound (a := 4672) (b := 11711) sub' (by decide)
  · exact good_sound (a := 8769) (b := 7614) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 65) (b := 15806) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 8297) (b := 7574) sub' (by decide)
  · exact good_sound (a := 80) (b := 15791) sub' (by decide)
  · exact good_sound (a := 8289) (b := 7582) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact good_sound (a := 320) (b := 15551) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3137) (b := 12734) sub' (by decide)
  · exact good_sound (a := 2113) (b := 13758) sub' (by decide)
  · exact good_sound (a := 4160) (b := 11711) sub' (by decide)
  · exact good_sound (a := 8257) (b := 7614) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 604) (b := 7299) sub' (by decide)
  · exact good_sound (a := 604) (b := 7299) sub' (by decide)
  · exact good_sound (a := 3139) (b := 4228) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 604) (b := 15779) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 94) (b := 4224) sub' (by decide)
  · exact good_sound (a := 604) (b := 7555) sub' (by decide)
  · exact good_sound (a := 3139) (b := 4740) sub' (by decide)
  · exact good_sound (a := 604) (b := 7299) sub' (by decide)
  · exact good_sound (a := 604) (b := 7299) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 604) (b := 15747) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 876) (b := 7315) sub' (by decide)
  · exact good_sound (a := 876) (b := 7315) sub' (by decide)
  · exact good_sound (a := 3139) (b := 4252) sub' (by decide)
  · exact good_sound (a := 3139) (b := 4248) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 366) (b := 4240) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3139) (b := 4764) sub' (by decide)
  · exact good_sound (a := 876) (b := 7315) sub' (by decide)
  · exact good_sound (a := 876) (b := 7315) sub' (by decide)
  · exact good_sound (a := 366) (b := 4240) sub' (by decide)
  · exact good_sound (a := 876) (b := 15507) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 49 (extend g_s1 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 50 (extend g_s1 8 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3139) (b := 12732) sub' (by decide)
  · exact good_sound (a := 3139) (b := 12728) sub' (by decide)
  · exact good_sound (a := 8303) (b := 4496) sub' (by decide)
  · exact good_sound (a := 3139) (b := 12728) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 8303) (b := 4496) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3139) (b := 13244) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_4
  · exact sound deg 2 50 _ sub' cert_5
  · exact good_sound (a := 8303) (b := 4496) sub' (by decide)
  · exact good_sound (a := 3139) (b := 12728) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 51 (extend g_0 11 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 61 (extend g_0 11 6) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_0 11 9

private def g_s10 : Graph := extend g_s9 0 9

private def g_s11 : Graph := extend g_s10 13 9

private def g_s12 : Graph := extend g_s11 3 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 71 (extend g_s12 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 81 (extend g_s12 5 9) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 71 _ sub' cert_8
  · exact good_sound (a := 3178) (b := 5013) sub' (by decide)
  · exact good_sound (a := 3650) (b := 4284) sub' (by decide)
  · exact good_sound (a := 3650) (b := 4280) sub' (by decide)
  · exact good_sound (a := 590) (b := 4272) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3178) (b := 5013) sub' (by decide)
  · exact good_sound (a := 590) (b := 4272) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 81 _ sub' cert_9
  · exact good_sound (a := 3178) (b := 5013) sub' (by decide)
  · exact good_sound (a := 3178) (b := 5013) sub' (by decide)
  · exact good_sound (a := 590) (b := 4272) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 91 (extend g_s11 3 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3147) (b := 12980) sub' (by decide)
  · exact good_sound (a := 3146) (b := 13237) sub' (by decide)
  · exact good_sound (a := 3650) (b := 4236) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3146) (b := 13237) sub' (by decide)
  · exact good_sound (a := 3650) (b := 4232) sub' (by decide)
  · exact good_sound (a := 3402) (b := 12981) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 3146) (b := 13237) sub' (by decide)
  · exact good_sound (a := 3146) (b := 13237) sub' (by decide)
  · exact good_sound (a := 3650) (b := 4232) sub' (by decide)
  · exact sound deg 2 91 _ sub' cert_10

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 11370) (b := 5013) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12476) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12472) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12472) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12472) sub' (by decide)
  · exact good_sound (a := 11370) (b := 5013) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12472) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 11370) (b := 5013) sub' (by decide)
  · exact good_sound (a := 11370) (b := 5013) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12472) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 92 (extend g_s9 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 95 (extend g_s9 0 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3650) (b := 12733) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12729) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12729) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12729) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3650) (b := 12729) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12729) sub' (by decide)
  · exact node_10 deg sub'
  · exact sound deg 3 92 _ sub' cert_11
  · exact sound deg 3 95 _ sub' cert_12
  · exact good_sound (a := 3650) (b := 12729) sub' (by decide)
  · exact good_sound (a := 3650) (b := 12729) sub' (by decide)

private def g_s13 : Graph := extend g_0 11 13

private def g_s14 : Graph := extend g_s13 5 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 99 (extend g_s14 8 6) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3178) (b := 4500) sub' (by decide)
  · exact good_sound (a := 11331) (b := 4536) sub' (by decide)
  · exact good_sound (a := 110) (b := 4496) sub' (by decide)
  · exact good_sound (a := 11331) (b := 4536) sub' (by decide)
  · exact sound deg 6 99 _ sub' cert_13
  · exact good_sound (a := 110) (b := 4496) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3178) (b := 5012) sub' (by decide)
  · exact good_sound (a := 110) (b := 15760) sub' (by decide)
  · exact good_sound (a := 110) (b := 14736) sub' (by decide)
  · exact good_sound (a := 110) (b := 4496) sub' (by decide)
  · exact good_sound (a := 110) (b := 12688) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 105 (extend g_s13 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 109 (extend g_s13 5 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 621) (b := 15762) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 11331) (b := 4284) sub' (by decide)
  · exact good_sound (a := 11331) (b := 4280) sub' (by decide)
  · exact good_sound (a := 11331) (b := 4280) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 620) (b := 15763) sub' (by decide)
  · exact good_sound (a := 11331) (b := 4280) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11331) (b := 4796) sub' (by decide)
  · exact sound deg 4 105 _ sub' cert_14
  · exact sound deg 3 109 _ sub' cert_15
  · exact good_sound (a := 11331) (b := 4280) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 8813) (b := 7570) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8813) (b := 7570) sub' (by decide)
  · exact sound deg 4 51 _ sub' cert_6
  · exact sound deg 4 61 _ sub' cert_7
  · exact good_sound (a := 8813) (b := 7570) sub' (by decide)
  · exact good_sound (a := 8813) (b := 7570) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 8813) (b := 7570) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8813) (b := 7570) sub' (by decide)
  · exact node_13 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29957

theorem PEqualNP.Outside.L_lib_29957 : let N : List (List ℕ) := [[1, 6], [2, 10], [3, 7], [4, 5], [5, 8], [8, 13], [1, 9], [3, 12], [0, 1], [1, 2], [2, 11], [2, 3], [3, 4], [0, 8]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29957.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
