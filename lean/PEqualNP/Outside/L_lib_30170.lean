import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30170

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 11 ∧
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
  a.testBit 7 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 88, 0, 0, 88, 10, 88, 68, 71, 89, 0, 88, 88, 88, 78, 88]), (15, [0, 0, 90, 91, 92, 91, 92, 2, 93, 94, 9, 92, 92, 92, 91, 0]), (9, [95, 0, 0, 96, 97, 98, 99, 100, 100, 0, 101, 3, 102, 103, 104, 105]), (2, [106, 4, 0, 0, 107, 108, 109, 110, 110, 111, 6, 0, 112, 113, 114, 115]), (0, [0, 0, 5, 116, 116, 116, 116, 0, 117, 118, 119, 116, 116, 116, 116, 116]), (14, [0, 120, 121, 122, 122, 122, 0, 120, 123, 124, 125, 122, 122, 122, 0, 126]), (0, [0, 0, 7, 127, 127, 127, 127, 0, 128, 129, 8, 127, 127, 127, 127, 127]), (1, [130, 0, 0, 130, 131, 130, 132, 133, 134, 135, 0, 130, 136, 137, 130, 138]), (1, [130, 0, 0, 130, 131, 130, 132, 133, 134, 135, 0, 130, 136, 137, 130, 138]), (1, [139, 0, 0, 140, 141, 142, 141, 143, 144, 145, 0, 141, 141, 141, 146, 141]), (15, [0, 0, 147, 148, 92, 11, 92, 36, 149, 150, 43, 92, 92, 92, 44, 0]), (1, [151, 0, 0, 12, 141, 24, 141, 152, 153, 154, 0, 141, 141, 141, 155, 141]), (3, [156, 157, 158, 0, 0, 0, 13, 157, 159, 160, 161, 162, 18, 20, 163, 22]), (2, [164, 165, 0, 0, 166, 108, 14, 165, 167, 168, 169, 0, 170, 171, 172, 17]), (13, [173, 174, 175, 176, 177, 0, 0, 15, 178, 179, 180, 177, 177, 0, 181, 182]), (14, [0, 183, 184, 185, 186, 186, 0, 16, 187, 188, 189, 186, 186, 186, 0, 190]), (0, [0, 0, 191, 192, 193, 194, 193, 0, 195, 196, 197, 193, 193, 193, 194, 193]), (6, [0, 198, 199, 200, 200, 200, 0, 201, 202, 203, 204, 200, 200, 200, 200, 0]), (13, [205, 206, 206, 206, 177, 0, 0, 206, 207, 208, 209, 177, 177, 0, 210, 19]), (6, [0, 211, 199, 212, 213, 214, 0, 215, 202, 203, 216, 213, 213, 213, 214, 0]), (13, [217, 218, 218, 218, 177, 0, 0, 218, 219, 220, 221, 177, 177, 0, 222, 21]), (6, [0, 223, 199, 212, 213, 224, 0, 225, 202, 203, 226, 213, 213, 213, 224, 0]), (2, [164, 165, 0, 0, 227, 228, 229, 165, 167, 168, 169, 0, 230, 231, 172, 23]), (14, [0, 232, 233, 234, 234, 234, 0, 235, 236, 237, 238, 234, 234, 234, 0, 235]), (3, [156, 158, 158, 0, 0, 0, 25, 158, 159, 160, 161, 239, 30, 32, 163, 34]), (2, [164, 165, 0, 0, 166, 108, 26, 165, 167, 168, 169, 0, 170, 171, 172, 29]), (13, [173, 174, 240, 176, 177, 0, 0, 27, 241, 242, 180, 177, 177, 0, 181, 182]), (14, [0, 183, 243, 185, 186, 186, 0, 28, 244, 245, 189, 186, 186, 186, 0, 190]), (0, [0, 0, 246, 192, 193, 194, 193, 0, 247, 248, 197, 193, 193, 193, 194, 193]), (6, [0, 198, 249, 200, 200, 200, 0, 201, 250, 251, 204, 200, 200, 200, 200, 0]), (13, [205, 206, 206, 206, 177, 0, 0, 206, 207, 208, 209, 177, 177, 0, 210, 31]), (6, [0, 211, 249, 252, 213, 214, 0, 215, 250, 251, 216, 213, 213, 213, 214, 0])]
private def br_1 : List (Nat × List Nat) := [(13, [217, 218, 218, 218, 177, 0, 0, 218, 219, 220, 221, 177, 177, 0, 222, 33]), (6, [0, 223, 249, 252, 213, 224, 0, 225, 250, 251, 226, 213, 213, 213, 224, 0]), (2, [164, 165, 0, 0, 227, 228, 229, 165, 167, 168, 169, 0, 230, 231, 172, 35]), (14, [0, 232, 253, 234, 234, 234, 0, 235, 254, 255, 238, 234, 234, 234, 0, 235]), (9, [95, 0, 0, 96, 97, 98, 99, 100, 100, 0, 256, 37, 102, 103, 104, 105]), (2, [106, 38, 0, 0, 107, 108, 109, 110, 110, 111, 40, 0, 112, 113, 114, 115]), (0, [0, 0, 39, 116, 116, 116, 116, 0, 117, 118, 119, 116, 116, 116, 116, 116]), (3, [257, 258, 259, 0, 0, 0, 260, 258, 261, 262, 263, 264, 265, 266, 267, 268]), (0, [0, 0, 41, 127, 127, 127, 127, 0, 128, 129, 42, 127, 127, 127, 127, 127]), (1, [130, 0, 0, 130, 131, 130, 132, 133, 134, 135, 0, 130, 136, 137, 130, 138]), (1, [130, 0, 0, 130, 131, 130, 132, 133, 134, 135, 0, 130, 136, 137, 130, 138]), (1, [139, 0, 0, 140, 141, 142, 141, 143, 144, 145, 0, 141, 141, 141, 146, 141]), (1, [151, 0, 0, 45, 141, 55, 141, 152, 153, 154, 0, 141, 141, 141, 65, 141]), (3, [156, 157, 158, 0, 0, 0, 46, 157, 159, 160, 161, 162, 47, 49, 269, 54]), (5, [270, 271, 271, 271, 272, 0, 0, 271, 273, 274, 275, 272, 272, 272, 0, 276]), (13, [205, 206, 206, 206, 177, 0, 0, 206, 207, 208, 209, 177, 177, 0, 277, 48]), (6, [0, 211, 199, 212, 213, 214, 0, 215, 202, 203, 216, 213, 213, 213, 214, 0]), (5, [270, 271, 271, 271, 278, 0, 0, 271, 273, 274, 275, 278, 278, 50, 0, 279]), (2, [164, 165, 0, 0, 280, 108, 281, 165, 167, 168, 169, 0, 282, 51, 283, 284]), (12, [285, 286, 287, 288, 289, 0, 290, 52, 291, 292, 293, 289, 0, 0, 290, 290]), (13, [217, 294, 294, 218, 177, 0, 0, 294, 219, 220, 221, 177, 177, 0, 295, 53]), (6, [0, 223, 199, 296, 213, 224, 0, 225, 202, 203, 226, 213, 213, 213, 224, 0]), (14, [0, 232, 233, 297, 298, 298, 0, 299, 236, 237, 300, 298, 298, 298, 0, 297]), (3, [156, 158, 158, 0, 0, 0, 56, 158, 159, 160, 161, 239, 57, 59, 269, 64]), (5, [270, 301, 271, 271, 272, 0, 0, 301, 273, 274, 275, 272, 272, 272, 0, 276]), (13, [205, 206, 206, 206, 177, 0, 0, 206, 207, 208, 209, 177, 177, 0, 277, 58]), (6, [0, 211, 249, 252, 213, 214, 0, 215, 250, 251, 216, 213, 213, 213, 214, 0]), (5, [270, 301, 271, 271, 278, 0, 0, 301, 273, 274, 275, 278, 278, 60, 0, 279]), (2, [164, 165, 0, 0, 280, 108, 281, 165, 167, 168, 169, 0, 282, 61, 283, 284]), (12, [285, 286, 302, 288, 289, 0, 290, 62, 303, 304, 293, 289, 0, 0, 290, 290]), (13, [217, 294, 294, 218, 177, 0, 0, 294, 219, 220, 221, 177, 177, 0, 295, 63]), (6, [0, 223, 249, 296, 213, 224, 0, 225, 250, 251, 226, 213, 213, 213, 224, 0])]
private def br_2 : List (Nat × List Nat) := [(14, [0, 232, 305, 306, 298, 298, 0, 299, 307, 308, 300, 298, 298, 298, 0, 306]), (5, [270, 271, 271, 271, 309, 0, 0, 271, 273, 274, 275, 309, 309, 309, 0, 66]), (2, [164, 165, 0, 0, 310, 108, 311, 165, 167, 168, 169, 0, 312, 313, 114, 67]), (14, [0, 314, 315, 234, 234, 234, 0, 315, 315, 316, 238, 234, 234, 234, 0, 315]), (0, [0, 0, 317, 318, 318, 318, 318, 0, 319, 320, 69, 318, 318, 318, 318, 318]), (2, [106, 119, 0, 0, 321, 108, 322, 119, 323, 324, 70, 0, 325, 326, 114, 327]), (1, [130, 0, 0, 130, 131, 130, 132, 133, 134, 135, 0, 130, 136, 137, 130, 138]), (15, [0, 0, 147, 328, 92, 328, 92, 72, 149, 150, 77, 92, 92, 92, 328, 0]), (9, [95, 0, 0, 96, 97, 98, 99, 100, 100, 0, 329, 73, 102, 103, 104, 105]), (2, [106, 74, 0, 0, 107, 108, 109, 110, 110, 111, 75, 0, 112, 113, 114, 115]), (0, [0, 0, 330, 116, 116, 116, 116, 0, 117, 118, 331, 116, 116, 116, 116, 116]), (0, [0, 0, 330, 127, 127, 127, 127, 0, 128, 129, 76, 127, 127, 127, 127, 127]), (1, [130, 0, 0, 130, 332, 130, 333, 334, 134, 335, 0, 130, 336, 337, 130, 338]), (1, [339, 0, 0, 340, 141, 341, 141, 342, 144, 343, 0, 141, 141, 141, 344, 141]), (5, [345, 79, 346, 347, 347, 0, 0, 348, 349, 350, 84, 347, 347, 347, 0, 86]), (9, [95, 0, 0, 96, 351, 98, 352, 100, 100, 0, 256, 80, 353, 354, 104, 355]), (15, [0, 0, 356, 357, 358, 357, 358, 81, 359, 360, 361, 358, 358, 358, 271, 0]), (0, [0, 0, 362, 82, 363, 83, 363, 0, 364, 365, 366, 363, 363, 363, 367, 363]), (2, [106, 116, 0, 0, 368, 369, 192, 116, 370, 371, 127, 0, 372, 373, 114, 374]), (2, [106, 116, 0, 0, 368, 108, 192, 116, 370, 371, 127, 0, 372, 373, 114, 374]), (2, [375, 376, 0, 0, 377, 108, 378, 376, 379, 380, 85, 0, 381, 382, 383, 384]), (1, [385, 0, 0, 130, 386, 130, 387, 388, 389, 390, 0, 130, 391, 392, 393, 394]), (6, [0, 395, 396, 397, 398, 397, 0, 87, 399, 400, 401, 398, 398, 398, 402, 0]), (0, [0, 0, 403, 404, 405, 404, 405, 0, 406, 407, 408, 405, 405, 405, 409, 404])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(16813, 48210), (16813, 48722), (1155, 63612), (1155, 63608), (16559, 47184), (1155, 64380), (1155, 64124), (897, 64638), (17321, 48214), (46032, 19503), (17313, 48222), (33728, 31807), (896, 64639), (1921, 63614), (46016, 19519), (41920, 23615), (17281, 48254), (33664, 31871), (389, 64634), (45524, 19499), (16805, 48218), (33220, 31803), (388, 64635), (900, 64635), (45508, 19515), (41412, 23611), (16773, 48250), (33156, 31867), (134, 63609), (134, 64377), (134, 64121), (134, 64633)]
private def lf_1 : List (Nat × Nat) := [(17578, 47189), (1155, 30780), (134, 30776), (134, 31544), (134, 31288), (134, 31800), (50346, 14421), (1158, 63609), (1158, 64377), (1158, 64121), (1412, 63611), (45266, 19501), (32962, 31805), (130, 64637), (898, 64637), (642, 64637), (45250, 19517), (41154, 23613), (32898, 31869), (131, 64636), (16555, 48212), (16813, 47186), (16547, 48220), (130, 64636), (898, 64636), (642, 64636), (16515, 48252), (17579, 47188), (17571, 47192), (17579, 47956), (17579, 47700), (131, 63608)]
private def lf_2 : List (Nat × Nat) := [(130, 63608), (898, 63608), (642, 63608), (16515, 47224), (143, 63600), (138, 63600), (142, 63600), (398, 63600), (654, 63600), (1166, 63600), (1251, 2056), (16527, 47216), (135, 63608), (134, 63608), (16821, 35914), (390, 63608), (646, 63608), (1158, 63608), (20901, 35914), (24997, 35914), (16519, 47224), (33252, 15387), (453, 15386), (235, 14356), (199, 14360), (239, 14352), (235, 15124), (235, 14868), (199, 15384), (33252, 31771), (453, 48154), (461, 31794)]
private def lf_3 : List (Nat × Nat) := [(203, 30772), (199, 30776), (207, 30768), (203, 31540), (203, 31284), (207, 31792), (207, 63536), (16554, 47189), (32966, 30777), (16558, 47185), (32974, 30769), (16554, 47957), (16554, 47701), (32974, 31793), (33157, 31866), (16555, 14420), (32902, 30840), (460, 31795), (16555, 15188), (16555, 14932), (32902, 31864), (12431, 51312), (12430, 51312), (12686, 51312), (12942, 51312), (13454, 51312), (28815, 34928), (45453, 19570), (17571, 14424), (16559, 14416), (45198, 18544), (12748, 19507)]
private def lf_4 : List (Nat × Nat) := [(45198, 19568), (8335, 55408), (8334, 55408), (8590, 55408), (8846, 55408), (9358, 55408), (24719, 39024), (41357, 23666), (41102, 22640), (8652, 23603), (41102, 23664), (501, 35850), (485, 35850), (453, 35850), (4581, 35850), (8677, 35850), (33165, 31794), (32906, 30772), (32902, 30776), (49572, 15451), (32906, 31540), (32906, 31284), (32902, 31800), (227, 2056), (227, 14364), (227, 15132), (227, 14876), (1227, 30772), (1227, 31540), (1227, 31284), (16546, 47197), (16546, 47965)]
private def lf_5 : List (Nat × Nat) := [(16546, 47709), (16547, 14428), (16547, 15196), (16547, 14940), (16547, 14424), (33930, 30772), (33930, 31540), (33930, 31284), (18345, 47190), (34018, 2061), (1162, 63605), (1251, 2060), (33994, 30773), (134, 2824), (134, 2568), (134, 3080), (134, 2056), (46282, 18485), (42186, 22581), (34018, 18445), (33930, 30837), (16781, 48242), (175, 63568), (174, 63568), (207, 14384), (430, 63568), (686, 63568), (1198, 63568), (461, 48178), (29069, 35954), (8399, 6192), (8653, 39986)]
private def lf_6 : List (Nat × Nat) := [(16821, 44106), (199, 14392), (20901, 44106), (16519, 14392), (32902, 14392), (8612, 7195), (8612, 7194), (8362, 6164), (8358, 6168), (8366, 6160), (8366, 55376), (8362, 6932), (8362, 6676), (8358, 7192), (8326, 55416), (24973, 40050), (41094, 22648), (1251, 51208), (32910, 30768), (49548, 15475), (32910, 31792), (162, 63576), (8354, 6172), (8354, 6940), (8354, 6684), (227, 51212), (227, 51208), (227, 51980), (227, 51724), (16515, 14392), (12757, 35882), (453, 48186)]
private def lf_7 : List (Nat × Nat) := [(12741, 35898), (8645, 39994), (33157, 31802), (49540, 15483), (33157, 32314), (1154, 63613), (1154, 63609), (1154, 64381), (1154, 64125), (45270, 19497), (32966, 31801), (390, 64633), (646, 64633), (45254, 19513), (41158, 23609), (32902, 31865), (1922, 63608), (1920, 63615), (1922, 63613), (134, 65401), (45266, 20269), (32962, 32573), (130, 65405), (642, 64893), (45250, 20285), (41154, 24381), (32898, 32637), (131, 65404), (16555, 48980), (16547, 48988), (130, 65404), (642, 64892)]
private def lf_8 : List (Nat × Nat) := [(16515, 49020), (429, 64594), (17539, 14396), (17539, 14392), (428, 64595), (17539, 15164), (17539, 14908), (13265, 3118), (961, 15422), (13249, 3134), (9153, 7230), (33665, 15422), (1194, 47188), (17539, 47224), (174, 47184), (174, 47952), (174, 47696), (174, 64592), (1194, 47189), (174, 47185), (174, 47953), (174, 47697), (174, 64593), (174, 63569), (45270, 18473), (166, 47193), (390, 63609), (646, 63609), (45254, 18489), (41158, 22585), (32902, 30841), (135, 15416)]
private def lf_9 : List (Nat × Nat) := [(134, 15416), (12503, 3112), (199, 15416), (390, 15416), (646, 15416), (12487, 3128), (8391, 7224), (16519, 15416), (32902, 15416), (131, 15420), (12499, 3116), (195, 15420), (130, 15420), (898, 15420), (642, 15420), (12483, 3132), (8387, 7228), (16515, 15420), (32898, 15420), (33197, 31826), (33962, 14420), (17539, 14456), (32942, 14416), (33962, 15188), (33962, 14932), (32942, 31824), (32942, 30800), (33962, 14421), (17602, 47161), (32942, 14417), (33962, 15189), (33962, 14933)]
private def lf_10 : List (Nat × Nat) := [(32942, 31825), (32942, 30801)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 88 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 88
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 1 (extend g_0 10 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 5

private def g_s2 : Graph := extend g_s1 15 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 12 (extend g_s2 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 24 (extend g_s2 1 5) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 63608) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 12 _ sub' cert_1
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_2
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact good_sound (a := 130) (b := 63608) sub' (by decide)
  · exact good_sound (a := 898) (b := 63608) sub' (by decide)
  · exact good_sound (a := 642) (b := 63608) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact good_sound (a := 16515) (b := 47224) sub' (by decide)
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 36 (extend g_s1 15 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 43 (extend g_s1 15 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 15 14

private def g_s4 : Graph := extend g_s3 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 46 (extend g_s4 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 47 (extend g_s4 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 49 (extend g_s4 3 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 54 (extend g_s4 3 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 63600) sub' (by decide)
  · exact good_sound (a := 138) (b := 63600) sub' (by decide)
  · exact good_sound (a := 142) (b := 63600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 46 _ sub' cert_5
  · exact good_sound (a := 138) (b := 63600) sub' (by decide)
  · exact good_sound (a := 398) (b := 63600) sub' (by decide)
  · exact good_sound (a := 654) (b := 63600) sub' (by decide)
  · exact good_sound (a := 1166) (b := 63600) sub' (by decide)
  · exact good_sound (a := 1251) (b := 2056) sub' (by decide)
  · exact sound deg 3 47 _ sub' cert_6
  · exact sound deg 6 49 _ sub' cert_7
  · exact good_sound (a := 16781) (b := 48242) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_8

private def g_s5 : Graph := extend g_s3 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 56 (extend g_s5 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 57 (extend g_s5 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 59 (extend g_s5 3 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 64 (extend g_s5 3 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 63600) sub' (by decide)
  · exact good_sound (a := 142) (b := 63600) sub' (by decide)
  · exact good_sound (a := 142) (b := 63600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 56 _ sub' cert_9
  · exact good_sound (a := 142) (b := 63600) sub' (by decide)
  · exact good_sound (a := 398) (b := 63600) sub' (by decide)
  · exact good_sound (a := 654) (b := 63600) sub' (by decide)
  · exact good_sound (a := 1166) (b := 63600) sub' (by decide)
  · exact good_sound (a := 227) (b := 2056) sub' (by decide)
  · exact sound deg 3 57 _ sub' cert_10
  · exact sound deg 6 59 _ sub' cert_11
  · exact good_sound (a := 16781) (b := 48242) sub' (by decide)
  · exact sound deg 2 64 _ sub' cert_12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 65 (extend g_s3 1 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 63608) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact good_sound (a := 130) (b := 63608) sub' (by decide)
  · exact good_sound (a := 898) (b := 63608) sub' (by decide)
  · exact good_sound (a := 642) (b := 63608) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)
  · exact sound deg 4 65 _ sub' cert_13
  · exact good_sound (a := 16813) (b := 47186) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17579) (b := 47188) sub' (by decide)
  · exact good_sound (a := 17571) (b := 47192) sub' (by decide)
  · exact good_sound (a := 16559) (b := 47184) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 16559) (b := 47184) sub' (by decide)
  · exact sound deg 5 36 _ sub' cert_3
  · exact good_sound (a := 17579) (b := 47956) sub' (by decide)
  · exact good_sound (a := 17579) (b := 47700) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_4
  · exact good_sound (a := 16559) (b := 47184) sub' (by decide)
  · exact good_sound (a := 16559) (b := 47184) sub' (by decide)
  · exact good_sound (a := 16559) (b := 47184) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 68 (extend g_0 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 71 (extend g_0 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 78 (extend g_0 10 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 16813) (b := 48210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16813) (b := 48210) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 16813) (b := 48210) sub' (by decide)
  · exact sound deg 4 68 _ sub' cert_14
  · exact sound deg 6 71 _ sub' cert_15
  · exact good_sound (a := 16813) (b := 48722) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16813) (b := 48210) sub' (by decide)
  · exact good_sound (a := 16813) (b := 48210) sub' (by decide)
  · exact good_sound (a := 16813) (b := 48210) sub' (by decide)
  · exact sound deg 6 78 _ sub' cert_16
  · exact good_sound (a := 16813) (b := 48210) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30170

theorem PEqualNP.Outside.L_lib_30170 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30170.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
