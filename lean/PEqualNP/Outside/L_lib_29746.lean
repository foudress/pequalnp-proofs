import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29746

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [13, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 14], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 80, 1, 80, 28, 80, 0, 81, 82, 83, 80, 59, 80, 84, 0, 85]), (15, [0, 0, 86, 2, 87, 5, 88, 89, 90, 91, 7, 92, 21, 93, 94, 0]), (11, [95, 96, 96, 0, 0, 97, 3, 98, 99, 100, 101, 0, 102, 103, 104, 4]), (4, [105, 106, 106, 107, 0, 0, 0, 108, 109, 110, 111, 106, 112, 113, 114, 115]), (9, [116, 0, 0, 117, 118, 119, 116, 116, 116, 0, 120, 121, 122, 123, 124, 116]), (4, [125, 126, 126, 126, 0, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134, 6]), (9, [135, 0, 0, 136, 118, 137, 135, 135, 135, 0, 138, 139, 140, 141, 142, 116]), (1, [143, 0, 0, 144, 8, 145, 9, 146, 147, 148, 0, 20, 149, 150, 151, 152]), (11, [153, 154, 154, 0, 0, 155, 156, 157, 158, 159, 156, 0, 160, 161, 162, 156]), (10, [10, 163, 0, 0, 164, 18, 165, 166, 167, 168, 0, 169, 19, 170, 171, 165]), (6, [0, 11, 172, 172, 173, 172, 0, 174, 175, 176, 15, 177, 172, 178, 179, 0]), (11, [153, 154, 154, 0, 0, 155, 12, 157, 158, 159, 13, 0, 160, 161, 162, 14]), (4, [180, 181, 181, 107, 0, 0, 0, 182, 183, 184, 107, 181, 112, 185, 186, 115]), (9, [187, 0, 0, 188, 189, 190, 187, 187, 187, 0, 187, 191, 192, 193, 194, 187]), (9, [187, 0, 0, 117, 189, 119, 187, 187, 187, 0, 187, 191, 122, 193, 124, 187]), (11, [153, 154, 154, 0, 0, 155, 16, 157, 158, 159, 17, 0, 160, 161, 162, 195]), (4, [180, 181, 181, 107, 0, 0, 0, 182, 183, 184, 107, 181, 112, 185, 186, 196]), (9, [187, 0, 0, 188, 189, 190, 187, 187, 187, 0, 187, 191, 192, 193, 194, 187]), (12, [197, 198, 198, 198, 0, 0, 199, 200, 201, 202, 199, 203, 0, 204, 205, 199]), (3, [206, 207, 207, 0, 0, 208, 209, 210, 211, 212, 209, 213, 0, 214, 215, 209]), (2, [216, 217, 0, 0, 218, 219, 220, 221, 222, 223, 220, 0, 224, 225, 226, 220]), (3, [227, 228, 228, 0, 0, 229, 22, 230, 231, 232, 233, 234, 0, 235, 236, 237]), (4, [238, 239, 239, 239, 0, 0, 0, 240, 241, 242, 243, 244, 23, 245, 246, 27]), (9, [247, 0, 0, 248, 118, 249, 247, 247, 247, 0, 250, 139, 24, 251, 252, 247]), (10, [253, 163, 0, 0, 254, 255, 25, 166, 167, 168, 0, 256, 254, 257, 258, 259]), (11, [260, 261, 261, 0, 0, 262, 112, 263, 264, 265, 192, 0, 26, 266, 267, 122]), (12, [268, 269, 270, 271, 0, 0, 268, 268, 268, 268, 272, 273, 0, 274, 275, 268]), (9, [135, 0, 0, 136, 118, 137, 135, 135, 135, 0, 138, 139, 140, 141, 142, 116]), (15, [0, 0, 86, 29, 276, 30, 88, 89, 90, 91, 32, 277, 55, 93, 94, 0]), (11, [95, 96, 96, 0, 0, 278, 279, 98, 99, 100, 101, 0, 280, 281, 282, 279]), (4, [125, 126, 126, 126, 0, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134, 31]), (11, [283, 284, 284, 0, 0, 285, 115, 286, 287, 288, 289, 0, 290, 291, 292, 279])]
private def br_1 : List (Nat × List Nat) := [(11, [153, 154, 154, 0, 0, 293, 279, 157, 158, 159, 33, 0, 294, 295, 296, 279]), (2, [216, 217, 0, 0, 34, 297, 298, 221, 222, 223, 46, 0, 299, 300, 301, 298]), (1, [143, 0, 0, 302, 303, 145, 35, 146, 147, 148, 0, 218, 304, 150, 151, 305]), (6, [0, 36, 306, 307, 308, 309, 0, 310, 311, 312, 41, 313, 314, 178, 179, 0]), (9, [116, 0, 0, 188, 315, 315, 116, 116, 116, 0, 37, 40, 192, 123, 315, 116]), (12, [316, 269, 38, 316, 0, 0, 316, 316, 316, 316, 316, 317, 0, 318, 319, 316]), (10, [320, 163, 0, 0, 321, 321, 320, 320, 320, 320, 0, 322, 39, 321, 321, 320]), (3, [206, 323, 323, 0, 0, 324, 325, 326, 327, 212, 325, 328, 0, 329, 330, 331]), (12, [317, 332, 332, 332, 0, 0, 317, 333, 334, 317, 335, 317, 0, 336, 319, 337]), (9, [116, 0, 0, 188, 315, 315, 116, 116, 116, 0, 42, 45, 192, 123, 315, 116]), (12, [316, 269, 43, 316, 0, 0, 316, 316, 316, 316, 316, 317, 0, 318, 319, 316]), (10, [320, 163, 0, 0, 321, 321, 320, 320, 320, 320, 0, 322, 44, 321, 321, 320]), (3, [206, 323, 323, 0, 0, 324, 325, 326, 327, 212, 325, 328, 0, 329, 330, 331]), (12, [317, 332, 332, 332, 0, 0, 317, 333, 334, 317, 335, 317, 0, 336, 319, 337]), (1, [143, 0, 0, 302, 303, 145, 47, 146, 147, 148, 0, 338, 304, 150, 151, 305]), (9, [339, 0, 0, 340, 341, 341, 339, 339, 339, 0, 48, 342, 343, 341, 341, 339]), (6, [0, 49, 306, 344, 345, 345, 0, 310, 311, 312, 52, 346, 347, 345, 345, 0]), (10, [187, 163, 0, 0, 348, 50, 187, 187, 187, 187, 0, 191, 51, 193, 171, 187]), (12, [349, 321, 321, 321, 0, 0, 350, 351, 352, 353, 350, 354, 0, 355, 356, 357]), (3, [206, 323, 323, 0, 0, 324, 358, 326, 327, 212, 358, 328, 0, 329, 330, 331]), (10, [187, 163, 0, 0, 348, 53, 187, 187, 187, 187, 0, 191, 54, 193, 171, 187]), (12, [349, 321, 321, 321, 0, 0, 350, 351, 352, 353, 350, 354, 0, 355, 356, 357]), (3, [206, 323, 323, 0, 0, 324, 358, 326, 327, 212, 358, 328, 0, 329, 330, 331]), (3, [227, 228, 228, 0, 0, 359, 56, 230, 231, 232, 233, 234, 0, 360, 361, 237]), (10, [362, 163, 0, 0, 363, 255, 57, 166, 167, 168, 0, 364, 365, 366, 258, 259]), (11, [260, 367, 367, 0, 0, 368, 279, 369, 370, 265, 371, 0, 58, 372, 373, 279]), (12, [374, 269, 374, 375, 0, 0, 376, 374, 374, 374, 377, 378, 0, 379, 275, 376]), (15, [0, 0, 86, 60, 276, 61, 380, 89, 90, 91, 63, 277, 73, 381, 94, 0]), (2, [382, 383, 0, 0, 384, 385, 386, 387, 388, 389, 390, 0, 391, 392, 393, 386]), (4, [125, 126, 126, 126, 0, 0, 0, 127, 128, 129, 130, 131, 132, 133, 394, 62]), (2, [382, 383, 0, 0, 384, 395, 396, 387, 388, 389, 390, 0, 397, 392, 398, 386]), (2, [399, 400, 0, 0, 384, 297, 386, 401, 402, 403, 64, 0, 299, 404, 301, 386])]
private def br_2 : List (Nat × List Nat) := [(1, [143, 0, 0, 405, 406, 145, 65, 146, 147, 148, 0, 338, 407, 150, 151, 305]), (9, [339, 0, 0, 342, 342, 342, 339, 339, 339, 0, 66, 342, 342, 342, 342, 339]), (6, [0, 67, 306, 346, 346, 346, 0, 310, 311, 312, 70, 346, 346, 346, 346, 0]), (10, [408, 163, 0, 0, 348, 68, 409, 410, 411, 412, 0, 413, 69, 414, 171, 409]), (12, [415, 322, 322, 322, 0, 0, 350, 416, 417, 418, 350, 419, 0, 420, 421, 422]), (3, [423, 424, 424, 0, 0, 324, 358, 425, 426, 427, 358, 328, 0, 428, 429, 430]), (10, [408, 163, 0, 0, 348, 71, 409, 410, 411, 412, 0, 413, 72, 414, 171, 409]), (12, [415, 322, 322, 322, 0, 0, 350, 416, 417, 418, 350, 419, 0, 420, 421, 422]), (3, [423, 424, 424, 0, 0, 324, 358, 425, 426, 427, 358, 328, 0, 428, 429, 430]), (2, [382, 383, 0, 0, 384, 431, 386, 387, 388, 389, 390, 0, 74, 392, 432, 386]), (3, [433, 434, 434, 0, 0, 359, 75, 435, 436, 437, 438, 234, 0, 439, 440, 441]), (4, [238, 239, 239, 239, 0, 0, 0, 240, 241, 242, 243, 244, 76, 245, 442, 397]), (9, [247, 0, 0, 248, 443, 249, 247, 247, 247, 0, 250, 444, 77, 251, 252, 247]), (10, [445, 163, 0, 0, 254, 255, 78, 166, 167, 168, 0, 256, 254, 446, 258, 259]), (11, [260, 261, 261, 0, 0, 262, 112, 263, 264, 265, 192, 0, 79, 266, 267, 122]), (12, [447, 269, 270, 271, 0, 0, 448, 449, 450, 451, 452, 453, 0, 454, 455, 448])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(21546, 35797), (29866, 35669), (29994, 35541), (30250, 35285), (29738, 35797), (62506, 3029), (13483, 34900), (20526, 32848), (16446, 32832), (13611, 35540), (13483, 35668), (13483, 35412), (20526, 34896), (16446, 41024), (8383, 49216), (2183, 61560), (2054, 61560), (18470, 36952), (2182, 61560), (2310, 61560), (2566, 61560), (3078, 61560), (22566, 32856), (26630, 36952), (18438, 45176), (2199, 61544), (2070, 61544), (1050, 35781), (2198, 61544), (2326, 61544), (2582, 61544), (3094, 61544)]
private def lf_1 : List (Nat × Nat) := [(5146, 35781), (10391, 53352), (18454, 45160), (33818, 3013), (16446, 33729), (34822, 29689), (20526, 33745), (34822, 25569), (34822, 30713), (16446, 35777), (34822, 29681), (16446, 41921), (34822, 17345), (159, 57440), (30, 57440), (158, 57440), (286, 57440), (542, 57440), (1054, 57440), (2078, 57440), (4126, 57440), (8351, 49248), (16414, 41056), (32798, 961), (34838, 29673), (32798, 25569), (34838, 30697), (20526, 35793), (32798, 29665), (32798, 25537), (32798, 17345), (131, 64636)]
private def lf_2 : List (Nat × Nat) := [(12459, 35924), (8355, 40028), (130, 65405), (258, 65277), (514, 65021), (12451, 35932), (8323, 56444), (16515, 48252), (32770, 31741), (2183, 62584), (2054, 62584), (18470, 37976), (8371, 35908), (2182, 62584), (2310, 62584), (2566, 62584), (22566, 33880), (26630, 37976), (18438, 46200), (1026, 64509), (20526, 33872), (16446, 33856), (1154, 64381), (1282, 64253), (1538, 63997), (20526, 35920), (16446, 42048), (8383, 50240), (1155, 30844), (20526, 80), (1283, 31484), (1155, 31612)]
private def lf_3 : List (Nat × Nat) := [(1155, 31356), (20526, 2128), (16446, 8256), (8383, 16448), (2199, 62568), (2070, 62568), (2198, 62568), (2326, 62568), (2582, 62568), (10391, 54376), (18454, 46184), (16446, 34753), (3078, 62457), (20526, 34769), (3078, 58337), (16446, 36801), (3078, 62449), (16446, 42945), (3078, 50113), (34822, 29816), (34838, 29800), (4239, 58464), (4110, 58464), (18486, 37960), (4238, 58464), (4366, 58464), (4622, 58464), (6158, 58464), (12431, 50272), (20494, 42080), (143, 62576), (14, 62576)]
private def lf_4 : List (Nat × Nat) := [(16430, 37968), (18486, 33864), (142, 62576), (270, 62576), (526, 62576), (2062, 62576), (24590, 37968), (16398, 46192), (135, 62584), (6, 62584), (14507, 33876), (16422, 37976), (10427, 33860), (134, 62584), (262, 62584), (518, 62584), (20518, 33880), (24582, 37976), (16390, 46200), (143, 61552), (14, 61552), (16430, 36944), (142, 61552), (270, 61552), (526, 61552), (1038, 61552), (2062, 61552), (24590, 36944), (16398, 45168), (33802, 27637), (159, 61536), (30, 61536)]
private def lf_5 : List (Nat × Nat) := [(158, 61536), (286, 61536), (542, 61536), (1054, 61536), (2078, 61536), (8351, 53344), (16414, 45152), (4126, 33729), (6166, 33737), (4126, 58337), (6166, 34761), (4126, 58305), (4126, 50113), (1155, 63612), (5138, 35789), (9379, 36944), (7186, 33741), (9347, 55420), (17539, 45168), (33794, 31741), (2183, 61552), (2054, 62449), (18470, 37841), (2182, 62321), (2310, 62193), (2566, 61552), (26630, 37841), (18438, 46065), (16446, 37825), (5130, 60405), (9403, 38980), (18486, 37833)]
private def lf_6 : List (Nat × Nat) := [(16446, 38849), (16446, 39873), (16446, 46017), (8383, 53312), (12463, 32848), (12463, 34896), (10407, 36952), (17466, 35781), (14503, 32856), (10375, 53368), (18567, 45176), (2183, 57456), (2054, 57456), (33818, 27621), (2182, 57456), (2310, 57456), (2566, 57456), (3078, 57456), (33818, 31717), (10375, 49264), (18567, 41056), (10407, 37976), (14503, 33880), (10375, 54392), (18567, 46200), (8359, 37976), (17466, 33733), (12455, 33880), (8327, 54392), (16519, 46200), (16442, 36805), (16434, 36805)]
private def lf_7 : List (Nat × Nat) := [(20530, 36805), (32770, 32765), (13483, 2132), (3078, 28792), (12463, 80), (3078, 24688), (13611, 2772), (13483, 2900), (13483, 2644), (12463, 2128), (3078, 28784), (3078, 58353), (16438, 38857), (16438, 40905), (16438, 47049), (8375, 54344), (4110, 34753), (4110, 59377), (4110, 61425), (14, 63473), (8367, 37968), (16438, 34761), (142, 63345), (270, 63217), (2062, 63473), (8335, 54384), (16527, 46192), (32782, 30705), (4110, 60401), (4238, 60273), (4366, 60145), (5134, 60401)]
private def lf_8 : List (Nat × Nat) := [(16438, 49097), (36878, 27633), (18490, 34757), (1030, 33729), (1030, 62457), (1030, 58353), (1030, 64505), (1030, 62449), (1030, 28792), (1030, 24688), (1030, 30840), (1030, 28784), (12463, 33872), (4239, 58480), (18486, 38857), (4238, 59249), (4366, 59121), (4622, 58480), (6158, 59377), (12431, 50288), (20623, 42080), (36878, 26609), (18486, 34761), (8367, 36944), (8335, 53360), (16527, 45168), (1155, 61552), (17458, 35789), (19506, 33741), (21554, 35789), (9347, 53360), (2054, 61552)]
private def lf_9 : List (Nat × Nat) := [(10407, 36944), (2182, 61552), (2310, 61552), (3078, 61552), (10375, 53360), (18567, 45168), (17466, 39877), (18486, 36936), (16446, 36928), (16446, 37952), (16446, 38976), (16446, 45120), (8383, 32832), (18494, 41024), (135, 63608), (6, 63608), (31786, 33749), (8359, 36952), (27706, 33733), (134, 63608), (262, 63608), (518, 63608), (1030, 63608), (12455, 32856), (8327, 55416), (16519, 45176), (18462, 41056), (33818, 25573), (33818, 965), (33818, 29669), (16519, 41056), (135, 64632)]
private def lf_10 : List (Nat × Nat) := [(6, 64632), (134, 64632), (262, 64632), (518, 64632), (8327, 56440), (8379, 33860), (8371, 33860), (12467, 33860), (26686, 34753), (8383, 33856), (8511, 34496), (8383, 34624), (8383, 34368), (12463, 35920), (18494, 42945), (4239, 60528), (4238, 61297), (4366, 61169), (4622, 60528), (6158, 59361), (12431, 52336), (22542, 42977), (36878, 28657), (143, 64624), (14, 65521), (142, 65393), (270, 65265), (526, 64624), (8335, 56432), (18446, 47089), (32782, 32753), (8359, 36944)]
private def lf_11 : List (Nat × Nat) := [(16519, 45168), (143, 63600), (14, 63600), (142, 63600), (270, 63600), (526, 63600), (1038, 63600), (8335, 55408), (18446, 45168), (33802, 31733), (18462, 45152), (30766, 33745), (4118, 35785), (1155, 63608), (9347, 55416), (26686, 37825), (8383, 36928), (8511, 37568), (8383, 37696), (8383, 37440), (8383, 37952), (8383, 38976), (18494, 46017), (8383, 55360)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 80 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 80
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

private def g_s1 : Graph := extend g_0 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 15 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s1 15 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 15 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 22 (extend g_s2 3 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 61552) sub' (by decide)
  · exact good_sound (a := 14) (b := 61552) sub' (by decide)
  · exact good_sound (a := 14) (b := 61552) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16430) (b := 36944) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_3
  · exact good_sound (a := 142) (b := 61552) sub' (by decide)
  · exact good_sound (a := 270) (b := 61552) sub' (by decide)
  · exact good_sound (a := 526) (b := 61552) sub' (by decide)
  · exact good_sound (a := 1038) (b := 61552) sub' (by decide)
  · exact good_sound (a := 2062) (b := 61552) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24590) (b := 36944) sub' (by decide)
  · exact good_sound (a := 16398) (b := 45168) sub' (by decide)
  · exact good_sound (a := 33802) (b := 27637) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13483) (b := 34900) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 20526) (b := 32848) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 16446) (b := 32832) sub' (by decide)
  · exact good_sound (a := 13611) (b := 35540) sub' (by decide)
  · exact good_sound (a := 13483) (b := 35668) sub' (by decide)
  · exact good_sound (a := 13483) (b := 35412) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_2
  · exact good_sound (a := 20526) (b := 34896) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 16446) (b := 41024) sub' (by decide)
  · exact good_sound (a := 8383) (b := 49216) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 14 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 29 (extend g_s3 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 30 (extend g_s3 15 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 15 10

private def g_s5 : Graph := extend g_s4 11 10

private def g_s6 : Graph := extend g_s5 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 35 (extend g_s6 1 6) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 64636) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16442) (b := 36805) sub' (by decide)
  · exact good_sound (a := 16434) (b := 36805) sub' (by decide)
  · exact good_sound (a := 8355) (b := 40028) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_6
  · exact good_sound (a := 130) (b := 65405) sub' (by decide)
  · exact good_sound (a := 258) (b := 65277) sub' (by decide)
  · exact good_sound (a := 514) (b := 65021) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 14507) (b := 33876) sub' (by decide)
  · exact good_sound (a := 20530) (b := 36805) sub' (by decide)
  · exact good_sound (a := 8323) (b := 56444) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 32770) (b := 32765) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 46 (extend g_s5 2 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 62584) sub' (by decide)
  · exact good_sound (a := 6) (b := 62584) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 8359) (b := 37976) sub' (by decide)
  · exact good_sound (a := 17466) (b := 33733) sub' (by decide)
  · exact good_sound (a := 134) (b := 62584) sub' (by decide)
  · exact good_sound (a := 262) (b := 62584) sub' (by decide)
  · exact good_sound (a := 518) (b := 62584) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 12455) (b := 33880) sub' (by decide)
  · exact good_sound (a := 8327) (b := 54392) sub' (by decide)
  · exact good_sound (a := 16519) (b := 46200) sub' (by decide)
  · exact good_sound (a := 17466) (b := 33733) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2183) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2054) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2054) (b := 62584) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10407) (b := 37976) sub' (by decide)
  · exact good_sound (a := 17466) (b := 35781) sub' (by decide)
  · exact good_sound (a := 2182) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2310) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2566) (b := 62584) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 14503) (b := 33880) sub' (by decide)
  · exact good_sound (a := 10375) (b := 54392) sub' (by decide)
  · exact good_sound (a := 18567) (b := 46200) sub' (by decide)
  · exact good_sound (a := 17466) (b := 35781) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 55 (extend g_s3 15 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13483) (b := 34900) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_4
  · exact good_sound (a := 12463) (b := 32848) sub' (by decide)
  · exact sound deg 3 30 _ sub' cert_5
  · exact good_sound (a := 16446) (b := 32832) sub' (by decide)
  · exact good_sound (a := 13611) (b := 35540) sub' (by decide)
  · exact good_sound (a := 13483) (b := 35668) sub' (by decide)
  · exact good_sound (a := 13483) (b := 35412) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 12463) (b := 34896) sub' (by decide)
  · exact sound deg 5 55 _ sub' cert_8
  · exact good_sound (a := 16446) (b := 41024) sub' (by decide)
  · exact good_sound (a := 8383) (b := 49216) sub' (by decide)
  · exact absurd rfl hne

private def g_s7 : Graph := extend g_0 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 60 (extend g_s7 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 61 (extend g_s7 15 5) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 15 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 64 (extend g_s8 2 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 64632) sub' (by decide)
  · exact good_sound (a := 6) (b := 64632) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 31786) (b := 33749) sub' (by decide)
  · exact good_sound (a := 8359) (b := 37976) sub' (by decide)
  · exact good_sound (a := 27706) (b := 33733) sub' (by decide)
  · exact good_sound (a := 134) (b := 64632) sub' (by decide)
  · exact good_sound (a := 262) (b := 64632) sub' (by decide)
  · exact good_sound (a := 518) (b := 64632) sub' (by decide)
  · exact sound deg 6 64 _ sub' cert_11
  · exact absurd (by decide) hn
  · exact good_sound (a := 12455) (b := 33880) sub' (by decide)
  · exact good_sound (a := 8327) (b := 56440) sub' (by decide)
  · exact good_sound (a := 16519) (b := 46200) sub' (by decide)
  · exact good_sound (a := 27706) (b := 33733) sub' (by decide)

private def g_s9 : Graph := extend g_s7 15 12

private def g_s10 : Graph := extend g_s9 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 75 (extend g_s10 3 6) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 63600) sub' (by decide)
  · exact good_sound (a := 14) (b := 63600) sub' (by decide)
  · exact good_sound (a := 14) (b := 63600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8367) (b := 36944) sub' (by decide)
  · exact sound deg 6 75 _ sub' cert_12
  · exact good_sound (a := 142) (b := 63600) sub' (by decide)
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)
  · exact good_sound (a := 526) (b := 63600) sub' (by decide)
  · exact good_sound (a := 1038) (b := 63600) sub' (by decide)
  · exact good_sound (a := 2062) (b := 61552) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8335) (b := 55408) sub' (by decide)
  · exact good_sound (a := 18446) (b := 45168) sub' (by decide)
  · exact good_sound (a := 33802) (b := 31733) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 63608) sub' (by decide)
  · exact good_sound (a := 6) (b := 63608) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 31786) (b := 33749) sub' (by decide)
  · exact good_sound (a := 8359) (b := 36944) sub' (by decide)
  · exact good_sound (a := 27706) (b := 33733) sub' (by decide)
  · exact good_sound (a := 134) (b := 63608) sub' (by decide)
  · exact good_sound (a := 262) (b := 63608) sub' (by decide)
  · exact good_sound (a := 518) (b := 63608) sub' (by decide)
  · exact good_sound (a := 1030) (b := 63608) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 8327) (b := 55416) sub' (by decide)
  · exact good_sound (a := 16519) (b := 45168) sub' (by decide)
  · exact good_sound (a := 27706) (b := 33733) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13483) (b := 34900) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_9
  · exact good_sound (a := 12463) (b := 32848) sub' (by decide)
  · exact sound deg 3 61 _ sub' cert_10
  · exact good_sound (a := 8383) (b := 32832) sub' (by decide)
  · exact good_sound (a := 13611) (b := 35540) sub' (by decide)
  · exact good_sound (a := 13483) (b := 35668) sub' (by decide)
  · exact good_sound (a := 13483) (b := 35412) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 12463) (b := 34896) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 18494) (b := 41024) sub' (by decide)
  · exact good_sound (a := 8383) (b := 49216) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 21546) (b := 35797) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 21546) (b := 35797) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 21546) (b := 35797) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29866) (b := 35669) sub' (by decide)
  · exact good_sound (a := 29994) (b := 35541) sub' (by decide)
  · exact good_sound (a := 30250) (b := 35285) sub' (by decide)
  · exact good_sound (a := 21546) (b := 35797) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 21546) (b := 35797) sub' (by decide)
  · exact good_sound (a := 29738) (b := 35797) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 62506) (b := 3029) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29746

theorem PEqualNP.Outside.L_lib_29746 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [13, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29746.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
