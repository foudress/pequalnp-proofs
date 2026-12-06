import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30069

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 3], [3, 10], [4, 13], [6, 11], [2, 9], [0, 7], [0, 1], [1, 5], [1, 2], [3, 4], [6, 12], [7, 14], [4, 6], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 13 ∧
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
  a.testBit 5 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [0, 0, 77, 1, 77, 77, 23, 0, 78, 79, 77, 77, 77, 73, 80]), (14, [81, 82, 83, 2, 83, 83, 0, 0, 84, 85, 83, 83, 83, 16, 0]), (10, [86, 87, 88, 0, 0, 88, 89, 90, 91, 92, 0, 3, 4, 5, 93]), (4, [94, 95, 96, 97, 0, 96, 0, 98, 99, 100, 96, 0, 101, 102, 103]), (11, [104, 105, 106, 107, 106, 106, 0, 108, 109, 110, 106, 0, 0, 111, 112]), (9, [113, 0, 0, 114, 114, 115, 116, 117, 118, 0, 6, 114, 114, 11, 119]), (1, [120, 0, 0, 0, 7, 121, 120, 122, 120, 123, 124, 9, 10, 120, 125]), (3, [126, 8, 127, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134, 0, 135]), (8, [136, 0, 137, 138, 136, 0, 136, 136, 0, 139, 140, 136, 136, 136, 136]), (4, [141, 95, 142, 142, 0, 142, 0, 143, 144, 145, 146, 0, 147, 148, 149]), (11, [150, 105, 151, 151, 151, 151, 0, 152, 153, 154, 155, 0, 0, 156, 157]), (1, [120, 0, 0, 0, 12, 121, 120, 122, 120, 158, 124, 14, 15, 120, 125]), (3, [126, 13, 127, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134, 0, 135]), (8, [136, 0, 137, 138, 136, 0, 136, 136, 0, 159, 140, 136, 136, 136, 136]), (4, [141, 95, 142, 142, 0, 142, 0, 143, 144, 145, 146, 0, 147, 148, 149]), (11, [150, 105, 151, 151, 151, 151, 0, 152, 153, 154, 155, 0, 0, 156, 157]), (3, [160, 161, 162, 0, 0, 162, 163, 164, 165, 166, 167, 17, 20, 0, 22]), (1, [120, 0, 0, 0, 133, 121, 120, 168, 120, 158, 169, 18, 19, 120, 125]), (4, [141, 170, 142, 142, 0, 142, 0, 143, 144, 145, 146, 0, 147, 171, 172]), (4, [173, 174, 175, 175, 0, 175, 0, 176, 177, 178, 179, 0, 180, 171, 181]), (1, [120, 0, 0, 0, 134, 121, 120, 168, 120, 158, 182, 134, 21, 120, 125]), (11, [150, 183, 151, 151, 151, 151, 0, 152, 153, 154, 155, 0, 0, 184, 185]), (1, [120, 0, 0, 0, 186, 121, 120, 187, 120, 158, 188, 186, 187, 120, 125]), (14, [189, 190, 191, 191, 191, 191, 0, 0, 192, 193, 194, 191, 191, 24, 0]), (3, [195, 196, 197, 0, 0, 197, 163, 198, 199, 200, 201, 25, 38, 0, 66]), (4, [202, 203, 204, 204, 0, 204, 0, 26, 205, 206, 207, 0, 180, 171, 181]), (1, [208, 0, 0, 0, 209, 210, 211, 209, 212, 213, 214, 27, 215, 209, 216]), (10, [217, 218, 88, 0, 0, 88, 219, 220, 91, 92, 0, 221, 222, 28, 223]), (13, [224, 225, 226, 227, 0, 29, 0, 228, 229, 230, 231, 232, 233, 0, 234]), (2, [235, 236, 0, 0, 30, 237, 238, 239, 240, 241, 0, 242, 243, 34, 244]), (6, [0, 245, 246, 247, 248, 31, 0, 0, 33, 249, 250, 251, 252, 253, 254]), (8, [255, 0, 256, 257, 258, 0, 255, 258, 0, 32, 259, 260, 261, 255, 262])]
private def br_1 : List (Nat × List Nat) := [(9, [263, 0, 0, 264, 265, 115, 263, 265, 263, 0, 266, 267, 268, 263, 269]), (0, [0, 0, 270, 270, 270, 270, 271, 270, 0, 272, 273, 274, 275, 271, 276]), (6, [0, 245, 246, 277, 248, 35, 0, 0, 37, 249, 250, 251, 252, 253, 254]), (8, [255, 0, 256, 278, 258, 0, 255, 258, 0, 36, 259, 260, 261, 255, 262]), (9, [263, 0, 0, 279, 265, 115, 263, 265, 263, 0, 266, 267, 268, 263, 269]), (0, [0, 0, 270, 270, 270, 270, 271, 270, 0, 272, 273, 274, 275, 271, 276]), (11, [280, 281, 282, 282, 282, 282, 0, 39, 283, 284, 285, 0, 0, 286, 287]), (4, [202, 203, 204, 204, 0, 204, 0, 40, 205, 206, 207, 0, 53, 288, 289]), (10, [217, 218, 88, 0, 0, 88, 219, 220, 91, 92, 0, 290, 291, 41, 223]), (13, [292, 293, 226, 294, 0, 42, 0, 295, 296, 297, 231, 232, 233, 0, 234]), (1, [208, 0, 0, 0, 298, 210, 211, 298, 212, 299, 300, 298, 43, 298, 52]), (2, [235, 236, 0, 0, 44, 237, 238, 239, 240, 241, 0, 301, 302, 48, 244]), (6, [0, 303, 246, 304, 305, 45, 0, 0, 47, 306, 250, 251, 252, 253, 254]), (8, [255, 0, 256, 307, 308, 0, 255, 309, 0, 46, 259, 260, 261, 255, 262]), (9, [263, 0, 0, 310, 311, 115, 263, 312, 263, 0, 266, 267, 268, 263, 269]), (0, [0, 0, 313, 313, 313, 313, 271, 313, 0, 314, 273, 274, 275, 271, 276]), (6, [0, 303, 246, 315, 305, 49, 0, 0, 51, 306, 250, 251, 252, 253, 254]), (8, [255, 0, 256, 316, 308, 0, 255, 309, 0, 50, 259, 260, 261, 255, 262]), (9, [263, 0, 0, 317, 311, 115, 263, 312, 263, 0, 266, 267, 268, 263, 269]), (0, [0, 0, 313, 313, 313, 313, 271, 313, 0, 314, 273, 274, 275, 271, 276]), (12, [318, 319, 320, 320, 321, 320, 322, 0, 323, 324, 325, 321, 0, 326, 0]), (10, [217, 218, 88, 0, 0, 88, 219, 220, 91, 92, 0, 327, 291, 54, 223]), (13, [292, 293, 328, 294, 0, 55, 0, 295, 296, 297, 231, 232, 233, 0, 234]), (1, [208, 0, 0, 0, 298, 210, 211, 298, 212, 299, 300, 298, 56, 298, 65]), (2, [235, 236, 0, 0, 57, 237, 238, 239, 240, 241, 0, 329, 302, 61, 244]), (6, [0, 330, 331, 332, 305, 58, 0, 0, 60, 333, 334, 335, 336, 337, 338]), (8, [339, 0, 340, 341, 308, 0, 339, 309, 0, 59, 342, 343, 344, 339, 345]), (9, [346, 0, 0, 347, 311, 115, 346, 312, 346, 0, 348, 349, 350, 346, 351]), (0, [0, 0, 352, 352, 352, 352, 353, 352, 0, 354, 355, 352, 356, 353, 357]), (6, [0, 330, 331, 358, 305, 62, 0, 0, 64, 333, 334, 335, 336, 337, 338]), (8, [339, 0, 340, 359, 308, 0, 339, 309, 0, 63, 342, 343, 344, 339, 345]), (9, [346, 0, 0, 360, 311, 115, 346, 312, 346, 0, 348, 349, 350, 346, 351])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 352, 352, 352, 352, 353, 352, 0, 354, 355, 352, 356, 353, 357]), (12, [318, 319, 320, 320, 361, 320, 322, 0, 323, 324, 325, 321, 0, 326, 0]), (1, [208, 0, 0, 0, 187, 210, 211, 187, 212, 362, 363, 187, 187, 187, 67]), (12, [318, 319, 321, 321, 321, 321, 68, 0, 323, 324, 325, 321, 0, 364, 0]), (13, [365, 366, 367, 368, 0, 69, 0, 369, 370, 371, 372, 232, 233, 0, 234]), (6, [0, 373, 374, 375, 376, 70, 0, 0, 72, 377, 378, 376, 376, 379, 380]), (8, [381, 0, 382, 383, 384, 0, 381, 384, 0, 71, 385, 384, 384, 381, 386]), (9, [387, 0, 0, 388, 389, 115, 387, 389, 387, 0, 390, 389, 389, 387, 391]), (0, [0, 0, 392, 392, 392, 392, 393, 392, 0, 394, 395, 392, 392, 393, 396]), (14, [189, 190, 191, 191, 191, 191, 0, 0, 192, 193, 194, 191, 191, 74, 0]), (3, [195, 196, 197, 0, 0, 197, 397, 198, 199, 200, 201, 75, 76, 0, 398]), (4, [202, 203, 204, 204, 0, 204, 0, 399, 205, 206, 207, 0, 400, 401, 402]), (11, [280, 281, 282, 282, 282, 282, 0, 403, 283, 284, 285, 0, 0, 286, 287])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(7348, 8523), (7604, 8267), (7860, 8523), (23732, 8523), (23607, 8392), (23606, 8392), (23604, 8651), (23860, 8395), (24116, 8651), (1063, 30936), (1062, 30936), (1060, 31195), (1127, 30872), (1190, 30744), (1316, 30939), (1572, 31195), (17511, 14488), (1079, 8392), (1078, 8392), (1076, 8651), (3175, 8216), (3175, 8344), (1332, 8395), (1588, 8651), (3175, 28824), (3175, 8208), (3175, 24728), (3127, 8392), (3126, 8392), (3124, 8651), (5286, 10264), (21607, 10392)]
private def lf_1 : List (Nat × Nat) := [(3380, 8395), (3636, 8651), (5286, 10256), (5286, 26648), (801, 31966), (6840, 9543), (544, 32223), (865, 31902), (929, 30744), (800, 31967), (23096, 9671), (6332, 8515), (546, 30936), (22588, 8643), (6332, 10051), (6332, 9539), (6332, 24899), (301, 30930), (44, 31187), (365, 30866), (172, 31059), (300, 30931), (556, 31187), (1068, 31187), (6316, 8531), (4268, 10579), (16428, 14803), (46, 31185), (554, 32213), (7350, 8521), (46, 32721), (46, 32209)]
private def lf_2 : List (Nat × Nat) := [(317, 30914), (60, 31171), (188, 31043), (316, 30915), (572, 31171), (1084, 31171), (4284, 10563), (2659, 8208), (16444, 14787), (2365, 28866), (2108, 29123), (2236, 28995), (2364, 28867), (2620, 29123), (3132, 29123), (4770, 10256), (18492, 12739), (6332, 9027), (46, 31697), (47, 30736), (46, 30736), (44, 30736), (236, 30736), (172, 30736), (300, 30736), (556, 30736), (1068, 30736), (674, 30736), (6316, 9555), (1078, 30920), (2284, 8208), (16572, 10563)]
private def lf_3 : List (Nat × Nat) := [(317, 28866), (2284, 28690), (60, 29123), (188, 28995), (316, 28867), (572, 29123), (1084, 29123), (2284, 28688), (2284, 24592), (4268, 11603), (3126, 28872), (4268, 10256), (4268, 26640), (16556, 10579), (16749, 14482), (16556, 11603), (22591, 8384), (22590, 8384), (22588, 8384), (22844, 8384), (23100, 8384), (23612, 8384), (47, 30928), (46, 30928), (44, 30928), (174, 30736), (300, 30928), (556, 30928), (1068, 30928), (63, 8384), (62, 8384), (60, 8384)]
private def lf_4 : List (Nat × Nat) := [(316, 8384), (572, 8384), (1084, 8384), (547, 30928), (2413, 8338), (546, 30928), (611, 30736), (802, 30928), (2413, 8850), (2413, 9362), (2413, 28818), (2413, 24722), (1063, 30928), (1062, 30928), (1252, 30736), (1190, 30736), (3429, 8346), (21861, 8346), (17765, 14490), (252, 30979), (252, 30722), (698, 9220), (1268, 30728), (381, 30850), (252, 30978), (252, 31234), (252, 9216), (252, 30720), (252, 28672), (252, 24576), (39, 30928), (38, 30928)]
private def lf_5 : List (Nat × Nat) := [(36, 31195), (228, 30736), (166, 30736), (292, 30939), (548, 31195), (2405, 8346), (20837, 8346), (16741, 14490), (445, 30786), (698, 9284), (182, 30792), (6318, 8272), (445, 31298), (190, 9280), (190, 30784), (190, 28736), (190, 8256), (190, 24640), (190, 8513), (698, 9541), (182, 31049), (2156, 8593), (190, 9537), (190, 31041), (190, 28993), (190, 24897), (190, 9025), (182, 31561), (2156, 9105), (190, 10049), (190, 31553), (190, 29505)]
private def lf_6 : List (Nat × Nat) := [(190, 25409), (189, 31042), (190, 8257), (701, 31042), (190, 9281), (190, 30785), (190, 28737), (190, 24641), (1206, 30792), (1206, 31049), (1206, 31561), (2111, 8384), (2110, 8384), (2108, 8384), (2364, 8384), (2620, 8384), (3132, 8384), (4270, 10256), (4270, 26640), (4270, 8208), (4270, 24592), (3429, 28826), (21861, 10394), (1268, 28939), (1268, 28682), (1268, 28680), (1397, 28810), (1268, 28938), (1268, 29194), (20845, 10386), (20845, 10898), (20845, 11410)]
private def lf_7 : List (Nat × Nat) := [(2405, 28826), (20837, 10394), (445, 28738), (182, 28744), (4270, 10320), (445, 29250), (182, 29001), (4270, 10577), (20588, 10641), (182, 29513), (4270, 11089), (20588, 11153), (189, 28994), (701, 28994), (1206, 28744), (1206, 29001), (1206, 29513), (6207, 8384), (6206, 8384), (4140, 27091), (6204, 25027), (4461, 26770), (6460, 24771), (6716, 25027), (7228, 25027), (17058, 14352), (3300, 28688), (635, 9220), (2276, 28688), (2493, 28738), (2746, 9284), (2230, 28744)]
private def lf_8 : List (Nat × Nat) := [(2493, 29250), (2238, 9280), (4286, 10304), (2238, 28736), (2238, 8256), (2238, 24640), (2238, 8513), (2746, 9541), (2230, 29001), (2238, 9537), (4286, 10561), (2238, 28993), (2238, 24897), (2238, 9025), (2230, 29513), (2238, 10049), (4286, 11073), (2238, 29505), (2238, 25409), (2237, 28994), (2238, 8257), (2749, 28994), (2238, 9281), (2238, 28737), (2238, 24641), (3254, 28744), (3254, 29001), (3254, 29513), (4156, 25027), (16749, 14994), (16749, 15506), (16620, 14352)]
private def lf_9 : List (Nat × Nat) := [(252, 24835), (252, 24578), (17058, 9228), (1268, 24584), (381, 24706), (252, 24834), (252, 25090), (17058, 9224), (6589, 24642), (17066, 15444), (7350, 24648), (16558, 14416), (6589, 25154), (16558, 15440), (6334, 8256), (6334, 24640), (6334, 8513), (17002, 15765), (7350, 24905), (16492, 14737), (16492, 15761), (6334, 24897), (6334, 9025), (7350, 25417), (16492, 15249), (16492, 16273), (6334, 25409), (6333, 24898), (6334, 8257), (6845, 24898), (7357, 24898), (6334, 24641)]
private def lf_10 : List (Nat × Nat) := [(111, 30864), (16495, 14480), (2159, 8336), (2159, 28816), (2159, 8208), (2159, 24720), (20591, 10384)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 77 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 77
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

private def g_s1 : Graph := extend g_0 7 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 14 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 16 (extend g_s1 14 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23607) (b := 8392) sub' (by decide)
  · exact good_sound (a := 23606) (b := 8392) sub' (by decide)
  · exact good_sound (a := 23604) (b := 8651) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 23604) (b := 8651) sub' (by decide)
  · exact good_sound (a := 23604) (b := 8651) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 23860) (b := 8395) sub' (by decide)
  · exact good_sound (a := 24116) (b := 8651) sub' (by decide)
  · exact good_sound (a := 23604) (b := 8651) sub' (by decide)
  · exact good_sound (a := 23604) (b := 8651) sub' (by decide)
  · exact good_sound (a := 23604) (b := 8651) sub' (by decide)
  · exact sound deg 4 16 _ sub' cert_1
  · exact absurd rfl hne

private def g_s2 : Graph := extend g_0 7 6

private def g_s3 : Graph := extend g_s2 14 13

private def g_s4 : Graph := extend g_s3 3 11

private def g_s5 : Graph := extend g_s4 4 7

private def g_s6 : Graph := extend g_s5 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 28 (extend g_s6 10 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1063) (b := 30928) sub' (by decide)
  · exact good_sound (a := 1062) (b := 30928) sub' (by decide)
  · exact good_sound (a := 1060) (b := 31195) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1060) (b := 31195) sub' (by decide)
  · exact good_sound (a := 1252) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1190) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1316) (b := 30939) sub' (by decide)
  · exact good_sound (a := 1572) (b := 31195) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3429) (b := 8346) sub' (by decide)
  · exact good_sound (a := 21861) (b := 8346) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_2
  · exact good_sound (a := 17765) (b := 14490) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 547) (b := 30928) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2413) (b := 8338) sub' (by decide)
  · exact good_sound (a := 546) (b := 30928) sub' (by decide)
  · exact good_sound (a := 611) (b := 30736) sub' (by decide)
  · exact good_sound (a := 2413) (b := 8338) sub' (by decide)
  · exact good_sound (a := 802) (b := 30928) sub' (by decide)
  · exact good_sound (a := 2413) (b := 8850) sub' (by decide)
  · exact good_sound (a := 2413) (b := 9362) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2413) (b := 28818) sub' (by decide)
  · exact good_sound (a := 2413) (b := 8338) sub' (by decide)
  · exact good_sound (a := 2413) (b := 24722) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 63) (b := 8384) sub' (by decide)
  · exact good_sound (a := 62) (b := 8384) sub' (by decide)
  · exact good_sound (a := 60) (b := 8384) sub' (by decide)
  · exact good_sound (a := 60) (b := 8384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 60) (b := 8384) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 316) (b := 8384) sub' (by decide)
  · exact good_sound (a := 572) (b := 8384) sub' (by decide)
  · exact good_sound (a := 1084) (b := 8384) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2284) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2284) (b := 8208) sub' (by decide)
  · exact good_sound (a := 2284) (b := 24592) sub' (by decide)

private def g_s7 : Graph := extend g_s3 3 12

private def g_s8 : Graph := extend g_s7 11 7

private def g_s9 : Graph := extend g_s8 4 7

private def g_s10 : Graph := extend g_s9 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 42 (extend g_s10 13 5) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1268) (b := 28939) sub' (by decide)
  · exact good_sound (a := 1268) (b := 28682) sub' (by decide)
  · exact good_sound (a := 698) (b := 9220) sub' (by decide)
  · exact good_sound (a := 1268) (b := 28680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 42 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 1397) (b := 28810) sub' (by decide)
  · exact good_sound (a := 1268) (b := 28938) sub' (by decide)
  · exact good_sound (a := 1268) (b := 29194) sub' (by decide)
  · exact good_sound (a := 252) (b := 9216) sub' (by decide)
  · exact good_sound (a := 252) (b := 30720) sub' (by decide)
  · exact good_sound (a := 252) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 252) (b := 24576) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1063) (b := 30928) sub' (by decide)
  · exact good_sound (a := 1062) (b := 30928) sub' (by decide)
  · exact good_sound (a := 1060) (b := 31195) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1060) (b := 31195) sub' (by decide)
  · exact good_sound (a := 1252) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1190) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1316) (b := 30939) sub' (by decide)
  · exact good_sound (a := 1572) (b := 31195) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3429) (b := 28826) sub' (by decide)
  · exact good_sound (a := 21861) (b := 10394) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 17765) (b := 14490) sub' (by decide)

private def g_s11 : Graph := extend g_s8 4 12

private def g_s12 : Graph := extend g_s11 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 55 (extend g_s12 13 5) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1268) (b := 28939) sub' (by decide)
  · exact good_sound (a := 1268) (b := 28682) sub' (by decide)
  · exact good_sound (a := 635) (b := 9220) sub' (by decide)
  · exact good_sound (a := 1268) (b := 28680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 55 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 1397) (b := 28810) sub' (by decide)
  · exact good_sound (a := 1268) (b := 28938) sub' (by decide)
  · exact good_sound (a := 1268) (b := 29194) sub' (by decide)
  · exact good_sound (a := 252) (b := 9216) sub' (by decide)
  · exact good_sound (a := 252) (b := 30720) sub' (by decide)
  · exact good_sound (a := 252) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 252) (b := 24576) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1063) (b := 30928) sub' (by decide)
  · exact good_sound (a := 1062) (b := 30928) sub' (by decide)
  · exact good_sound (a := 1060) (b := 31195) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1060) (b := 31195) sub' (by decide)
  · exact good_sound (a := 1252) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1190) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1316) (b := 30939) sub' (by decide)
  · exact good_sound (a := 1572) (b := 31195) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3300) (b := 28688) sub' (by decide)
  · exact good_sound (a := 21861) (b := 10394) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 17765) (b := 14490) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 63) (b := 8384) sub' (by decide)
  · exact good_sound (a := 62) (b := 8384) sub' (by decide)
  · exact good_sound (a := 60) (b := 8384) sub' (by decide)
  · exact good_sound (a := 60) (b := 8384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 60) (b := 8384) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 316) (b := 8384) sub' (by decide)
  · exact good_sound (a := 572) (b := 8384) sub' (by decide)
  · exact good_sound (a := 1084) (b := 8384) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 4270) (b := 8208) sub' (by decide)
  · exact good_sound (a := 4270) (b := 24592) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2111) (b := 8384) sub' (by decide)
  · exact good_sound (a := 2110) (b := 8384) sub' (by decide)
  · exact good_sound (a := 2108) (b := 8384) sub' (by decide)
  · exact good_sound (a := 2108) (b := 8384) sub' (by decide)
  · exact good_sound (a := 2108) (b := 8384) sub' (by decide)
  · exact good_sound (a := 2108) (b := 8384) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 2364) (b := 8384) sub' (by decide)
  · exact good_sound (a := 2620) (b := 8384) sub' (by decide)
  · exact good_sound (a := 3132) (b := 8384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4270) (b := 10256) sub' (by decide)
  · exact good_sound (a := 4270) (b := 26640) sub' (by decide)

private def g_s13 : Graph := extend g_s3 3 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 67 (extend g_s13 1 14) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 547) (b := 30928) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16749) (b := 14482) sub' (by decide)
  · exact good_sound (a := 546) (b := 30928) sub' (by decide)
  · exact good_sound (a := 611) (b := 30736) sub' (by decide)
  · exact good_sound (a := 16749) (b := 14482) sub' (by decide)
  · exact good_sound (a := 802) (b := 30928) sub' (by decide)
  · exact good_sound (a := 16749) (b := 14994) sub' (by decide)
  · exact good_sound (a := 16749) (b := 15506) sub' (by decide)
  · exact good_sound (a := 16749) (b := 14482) sub' (by decide)
  · exact good_sound (a := 16749) (b := 14482) sub' (by decide)
  · exact good_sound (a := 16749) (b := 14482) sub' (by decide)
  · exact sound deg 6 67 _ sub' cert_5

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 47) (b := 30928) sub' (by decide)
  · exact good_sound (a := 46) (b := 30928) sub' (by decide)
  · exact good_sound (a := 44) (b := 30928) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 44) (b := 30928) sub' (by decide)
  · exact good_sound (a := 236) (b := 30736) sub' (by decide)
  · exact good_sound (a := 174) (b := 30736) sub' (by decide)
  · exact good_sound (a := 300) (b := 30928) sub' (by decide)
  · exact good_sound (a := 556) (b := 30928) sub' (by decide)
  · exact good_sound (a := 1068) (b := 30928) sub' (by decide)
  · exact node_4 deg sub'
  · exact node_7 deg sub'
  · exact absurd (by decide) hn
  · exact node_13 deg sub'

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 22591) (b := 8384) sub' (by decide)
  · exact good_sound (a := 22590) (b := 8384) sub' (by decide)
  · exact good_sound (a := 22588) (b := 8384) sub' (by decide)
  · exact good_sound (a := 22588) (b := 8384) sub' (by decide)
  · exact good_sound (a := 22588) (b := 8384) sub' (by decide)
  · exact good_sound (a := 22588) (b := 8384) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22844) (b := 8384) sub' (by decide)
  · exact good_sound (a := 23100) (b := 8384) sub' (by decide)
  · exact good_sound (a := 23612) (b := 8384) sub' (by decide)
  · exact good_sound (a := 22588) (b := 8384) sub' (by decide)
  · exact good_sound (a := 22588) (b := 8384) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 73 (extend g_0 7 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7348) (b := 8523) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 7348) (b := 8523) sub' (by decide)
  · exact good_sound (a := 7348) (b := 8523) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 7604) (b := 8267) sub' (by decide)
  · exact good_sound (a := 7860) (b := 8523) sub' (by decide)
  · exact good_sound (a := 7348) (b := 8523) sub' (by decide)
  · exact good_sound (a := 7348) (b := 8523) sub' (by decide)
  · exact good_sound (a := 7348) (b := 8523) sub' (by decide)
  · exact sound deg 4 73 _ sub' cert_6
  · exact good_sound (a := 23732) (b := 8523) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30069

theorem PEqualNP.Outside.L_lib_30069 : let N : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 13], [6, 11], [2, 9], [0, 7], [0, 1], [1, 5], [1, 2], [3, 4], [6, 12], [7, 14], [4, 6], [6, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30069.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
