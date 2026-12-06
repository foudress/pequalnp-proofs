import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30153

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 0, 78, 1, 79, 63, 80, 68, 81, 72, 82, 75, 83, 77]), (2, [84, 2, 0, 0, 0, 85, 3, 86, 19, 87, 33, 88, 45, 89, 55]), (14, [0, 0, 90, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 0]), (4, [4, 93, 94, 95, 0, 0, 0, 11, 96, 16, 97, 17, 98, 18, 99]), (5, [5, 100, 6, 101, 102, 0, 0, 0, 103, 8, 104, 9, 105, 10, 106]), (13, [0, 107, 108, 109, 110, 111, 110, 110, 110, 110, 110, 110, 110, 0, 0]), (1, [112, 0, 0, 0, 113, 7, 114, 115, 116, 117, 118, 119, 120, 121, 122]), (3, [123, 123, 124, 0, 0, 0, 125, 126, 127, 128, 129, 130, 131, 132, 133]), (7, [134, 135, 136, 137, 138, 139, 138, 0, 0, 0, 140, 141, 142, 143, 144]), (9, [145, 146, 147, 148, 149, 150, 149, 149, 149, 0, 0, 0, 151, 152, 153]), (11, [154, 155, 156, 157, 158, 159, 158, 158, 158, 158, 158, 0, 0, 0, 160]), (7, [12, 135, 161, 137, 162, 139, 13, 0, 0, 0, 140, 14, 142, 15, 144]), (13, [0, 107, 163, 109, 164, 111, 164, 165, 164, 164, 164, 164, 164, 0, 0]), (5, [166, 166, 166, 166, 167, 0, 0, 0, 168, 138, 169, 170, 171, 172, 173]), (9, [174, 146, 175, 148, 176, 150, 177, 176, 177, 0, 0, 0, 151, 178, 153]), (11, [179, 155, 180, 157, 181, 159, 182, 181, 182, 181, 182, 0, 0, 0, 160]), (7, [183, 135, 183, 137, 139, 139, 183, 0, 0, 0, 140, 184, 142, 185, 144]), (9, [186, 146, 186, 148, 150, 150, 186, 150, 187, 0, 0, 0, 151, 188, 153]), (11, [189, 155, 189, 157, 159, 159, 189, 159, 189, 159, 190, 0, 0, 0, 160]), (6, [20, 191, 192, 193, 194, 195, 0, 0, 0, 27, 196, 31, 197, 32, 198]), (7, [21, 199, 22, 200, 201, 201, 201, 0, 0, 0, 202, 25, 203, 26, 204]), (13, [0, 205, 163, 206, 164, 207, 164, 207, 164, 164, 164, 164, 164, 0, 0]), (5, [208, 208, 23, 209, 210, 0, 0, 0, 211, 136, 212, 213, 214, 215, 216]), (1, [217, 0, 0, 0, 113, 24, 218, 115, 219, 220, 221, 222, 223, 224, 225]), (3, [226, 226, 124, 0, 0, 0, 227, 126, 228, 229, 230, 231, 232, 233, 234]), (9, [235, 236, 237, 238, 177, 239, 177, 239, 177, 0, 0, 0, 240, 241, 242]), (11, [243, 244, 245, 246, 182, 247, 182, 247, 182, 182, 182, 0, 0, 0, 248]), (9, [28, 236, 249, 238, 250, 239, 250, 239, 29, 0, 0, 0, 240, 30, 242]), (13, [0, 205, 251, 206, 252, 207, 252, 207, 252, 253, 252, 252, 252, 0, 0]), (7, [254, 254, 254, 254, 255, 254, 255, 0, 0, 0, 256, 177, 257, 258, 259]), (11, [260, 244, 261, 246, 262, 247, 262, 247, 263, 262, 263, 0, 0, 0, 248]), (9, [264, 236, 264, 238, 239, 239, 239, 239, 264, 0, 0, 0, 240, 265, 242])]
private def br_1 : List (Nat × List Nat) := [(11, [266, 244, 266, 246, 247, 247, 247, 247, 266, 247, 267, 0, 0, 0, 248]), (8, [34, 268, 269, 270, 271, 272, 271, 272, 0, 0, 0, 41, 273, 44, 274]), (9, [35, 275, 36, 276, 277, 277, 277, 277, 277, 0, 0, 0, 278, 40, 279]), (13, [0, 280, 251, 281, 252, 282, 252, 282, 252, 282, 252, 252, 252, 0, 0]), (7, [283, 283, 37, 284, 285, 285, 285, 0, 0, 0, 286, 237, 287, 288, 289]), (5, [290, 290, 38, 291, 292, 0, 0, 0, 293, 136, 294, 147, 295, 296, 297]), (1, [298, 0, 0, 0, 113, 39, 299, 300, 301, 220, 302, 303, 304, 305, 306]), (3, [307, 307, 124, 0, 0, 0, 308, 309, 310, 229, 311, 312, 313, 314, 315]), (11, [316, 317, 318, 319, 263, 320, 263, 320, 263, 320, 263, 0, 0, 0, 321]), (11, [42, 317, 322, 319, 323, 320, 323, 320, 323, 320, 43, 0, 0, 0, 321]), (13, [0, 280, 324, 281, 325, 282, 325, 282, 325, 282, 325, 326, 325, 0, 0]), (9, [327, 327, 327, 327, 328, 327, 328, 327, 328, 0, 0, 0, 329, 263, 330]), (11, [331, 317, 331, 319, 320, 320, 320, 320, 320, 320, 331, 0, 0, 0, 321]), (10, [46, 332, 333, 334, 335, 336, 335, 336, 335, 336, 0, 0, 0, 53, 337]), (11, [47, 338, 48, 339, 340, 340, 340, 340, 340, 340, 340, 0, 0, 0, 341]), (13, [0, 342, 324, 343, 325, 344, 325, 344, 325, 344, 325, 344, 325, 0, 0]), (9, [345, 345, 49, 346, 347, 347, 347, 347, 347, 0, 0, 0, 348, 318, 349]), (7, [350, 350, 50, 351, 352, 352, 352, 0, 0, 0, 353, 237, 354, 245, 355]), (5, [356, 356, 51, 357, 358, 0, 0, 0, 359, 360, 361, 147, 362, 156, 363]), (1, [364, 0, 0, 0, 113, 52, 365, 366, 367, 368, 369, 303, 370, 371, 372]), (3, [373, 373, 124, 0, 0, 0, 374, 375, 376, 377, 378, 312, 379, 380, 381]), (13, [0, 342, 382, 343, 383, 344, 383, 344, 383, 344, 383, 344, 54, 0, 0]), (11, [325, 325, 325, 325, 340, 325, 340, 325, 340, 325, 340, 0, 0, 0, 384]), (12, [56, 385, 386, 387, 388, 388, 388, 388, 388, 388, 388, 388, 0, 0, 0]), (13, [0, 389, 57, 390, 391, 391, 391, 391, 391, 391, 391, 391, 391, 0, 0]), (11, [324, 324, 58, 392, 393, 393, 393, 393, 393, 393, 393, 0, 0, 0, 394]), (9, [251, 251, 59, 395, 396, 396, 396, 396, 396, 0, 0, 0, 397, 318, 398]), (7, [163, 163, 60, 399, 400, 400, 400, 0, 0, 0, 401, 402, 403, 245, 404]), (5, [108, 108, 61, 405, 406, 0, 0, 0, 407, 408, 409, 410, 411, 156, 412]), (1, [413, 0, 0, 0, 113, 62, 414, 415, 416, 417, 418, 419, 420, 371, 421]), (3, [422, 422, 124, 0, 0, 0, 423, 424, 425, 426, 427, 428, 429, 380, 430]), (5, [64, 431, 432, 433, 434, 0, 0, 0, 435, 65, 436, 66, 437, 67, 438])]
private def br_2 : List (Nat × List Nat) := [(13, [0, 439, 108, 440, 110, 441, 110, 110, 110, 110, 110, 110, 110, 0, 0]), (7, [442, 443, 136, 444, 138, 445, 138, 0, 0, 0, 446, 447, 448, 449, 450]), (9, [451, 452, 147, 453, 149, 454, 149, 149, 149, 0, 0, 0, 455, 456, 457]), (11, [458, 459, 156, 460, 158, 461, 158, 158, 158, 158, 158, 0, 0, 0, 462]), (7, [69, 463, 464, 465, 466, 466, 466, 0, 0, 0, 467, 70, 468, 71, 469]), (13, [0, 470, 163, 471, 164, 472, 164, 472, 164, 164, 164, 164, 164, 0, 0]), (9, [473, 474, 237, 475, 177, 476, 177, 476, 177, 0, 0, 0, 477, 478, 479]), (11, [480, 481, 245, 482, 182, 483, 182, 483, 182, 182, 182, 0, 0, 0, 484]), (9, [73, 485, 486, 487, 488, 488, 488, 488, 488, 0, 0, 0, 489, 74, 490]), (13, [0, 491, 251, 492, 252, 493, 252, 493, 252, 493, 252, 252, 252, 0, 0]), (11, [494, 495, 318, 496, 263, 497, 263, 497, 263, 497, 263, 0, 0, 0, 498]), (11, [76, 499, 500, 501, 502, 502, 502, 502, 502, 502, 502, 0, 0, 0, 503]), (13, [0, 504, 324, 505, 325, 506, 325, 506, 325, 506, 325, 506, 325, 0, 0]), (13, [0, 507, 508, 509, 510, 510, 510, 510, 510, 510, 510, 510, 510, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(10921, 21846), (10913, 21854), (10881, 21886), (10753, 22014), (10241, 22526), (8193, 24574), (5, 32762), (10917, 21850), (10885, 21882), (10757, 22010), (10245, 22522), (8197, 24570), (10923, 21844), (7, 32760), (7, 32752), (12229, 26), (12267, 20), (12231, 24), (10949, 21786), (11205, 21530), (12229, 20506), (12229, 16410), (12229, 58), (12231, 56), (12231, 48), (10949, 21818), (11205, 21562), (12229, 20538), (12229, 16442), (21829, 10938), (43, 16340), (21831, 10936)]
private def lf_1 : List (Nat × Nat) := [(47, 16336), (21831, 10928), (3, 60), (45, 32722), (12227, 60), (12163, 60), (12035, 60), (11779, 60), (11267, 60), (10243, 60), (12291, 60), (8195, 60), (16387, 60), (11, 52), (13, 32754), (12235, 52), (12171, 52), (12043, 52), (11787, 52), (11275, 52), (10251, 52), (12299, 52), (8203, 52), (16395, 52), (197, 32314), (12101, 186), (11819, 212), (12103, 184), (11823, 208), (12103, 176), (11077, 21690), (10437, 22074)]
private def lf_2 : List (Nat × Nat) := [(12101, 20666), (8389, 24122), (12101, 16570), (709, 30778), (11589, 698), (10283, 980), (11591, 696), (10287, 976), (11591, 688), (11589, 21178), (9157, 22586), (11589, 17082), (3013, 24634), (13637, 2746), (8235, 4052), (13639, 2744), (8239, 4048), (13639, 2736), (13637, 19130), (12139, 148), (12143, 144), (171, 16212), (175, 16208), (21871, 10896), (47, 208), (199, 48), (12079, 208), (11311, 208), (10287, 208), (12335, 208), (8239, 208), (16431, 208)]
private def lf_3 : List (Nat × Nat) := [(837, 30906), (11627, 660), (11631, 656), (10415, 848), (9029, 22714), (2885, 24762), (13675, 2708), (13679, 2704), (8367, 3920), (197, 32282), (10437, 22042), (8389, 24090), (709, 30746), (965, 30746), (9157, 22554), (3013, 24602), (4037, 24602), (12037, 122), (12203, 84), (12039, 120), (12207, 80), (12039, 112), (11013, 21626), (12037, 20602), (12037, 16506), (12037, 250), (12039, 248), (12039, 240), (11013, 21754), (12037, 20730), (12037, 16634), (21765, 11002)]
private def lf_4 : List (Nat × Nat) := [(21767, 11000), (21767, 10992), (43, 212), (12039, 56), (12039, 48), (12075, 212), (11307, 212), (10283, 212), (12331, 212), (8235, 212), (16427, 212), (3, 252), (67, 188), (12035, 252), (11779, 252), (11267, 252), (10243, 252), (12291, 252), (8195, 252), (16387, 252), (11, 244), (75, 180), (12043, 244), (11787, 244), (11275, 244), (10251, 244), (12299, 244), (8203, 244), (16395, 244), (773, 30970), (11525, 762), (10411, 852)]
private def lf_5 : List (Nat × Nat) := [(11527, 760), (11527, 752), (11525, 21242), (8965, 22778), (11525, 17146), (2821, 24826), (13573, 2810), (8363, 3924), (13575, 2808), (13575, 2800), (13573, 19194), (11691, 596), (11695, 592), (683, 15700), (687, 15696), (21935, 10832), (175, 848), (775, 240), (11439, 848), (12463, 848), (8367, 848), (16559, 848), (3333, 25338), (13739, 2644), (13743, 2640), (8879, 3408), (773, 30842), (8965, 22650), (2821, 24698), (3845, 24698), (11269, 506), (11947, 340)]
private def lf_6 : List (Nat × Nat) := [(11271, 504), (11951, 336), (11271, 496), (11269, 20986), (11269, 16890), (11269, 1018), (11271, 1016), (11271, 1008), (11269, 21498), (11269, 17402), (21509, 11258), (21511, 11256), (21511, 11248), (171, 852), (11271, 248), (11271, 240), (11435, 852), (12459, 852), (8363, 852), (16555, 852), (43, 980), (11271, 56), (11271, 48), (299, 724), (11307, 980), (12331, 980), (8235, 980), (16427, 980), (3, 1020), (323, 700), (387, 60), (259, 764)]
private def lf_7 : List (Nat × Nat) := [(11267, 1020), (10243, 1020), (12291, 1020), (8195, 1020), (16387, 1020), (11, 1012), (331, 692), (395, 52), (267, 756), (11275, 1012), (10251, 1012), (12299, 1012), (8203, 1012), (16395, 1012), (3077, 25594), (13317, 3066), (8875, 3412), (13319, 3064), (13319, 3056), (13317, 19450), (13995, 2388), (13999, 2384), (2731, 13652), (2735, 13648), (22191, 10576), (687, 3408), (3079, 1008), (12975, 3408), (17071, 3408), (3077, 25082), (12293, 2042), (10923, 1364)]
private def lf_8 : List (Nat × Nat) := [(12295, 2040), (10927, 1360), (12295, 2032), (12293, 18426), (12293, 4090), (12295, 4088), (12295, 4080), (12293, 20474), (20485, 12282), (20487, 12280), (20487, 12272), (683, 3412), (12295, 1016), (12295, 1008), (12971, 3412), (17067, 3412), (171, 3924), (12295, 248), (12295, 240), (1195, 2900), (12459, 3924), (16555, 3924), (43, 4052), (12295, 56), (12295, 48), (1323, 2772), (1579, 212), (1067, 3028), (12331, 4052), (16427, 4052), (3, 4092), (1475, 60)]
private def lf_9 : List (Nat × Nat) := [(1411, 60), (1283, 2812), (1539, 252), (1027, 3068), (12291, 4092), (8195, 4092), (16387, 4092), (11, 4084), (1483, 52), (1419, 52), (1291, 2804), (1547, 244), (1035, 3060), (12299, 4084), (8203, 4084), (16395, 4084), (23211, 9556), (23215, 9552), (19119, 13648), (16389, 8186), (10923, 5460), (16391, 8184), (16391, 8176), (16389, 16378), (16391, 16376), (16391, 16368), (16391, 4088), (16391, 4080), (19115, 13652), (16391, 1016), (16391, 1008), (4779, 11604)]
private def lf_10 : List (Nat × Nat) := [(17067, 15700), (16391, 248), (16391, 240), (5291, 11092), (6315, 852), (4267, 12116), (16555, 16212), (16391, 56), (16391, 48), (5931, 212), (5675, 212), (5163, 11220), (6187, 980), (4139, 12244), (16427, 16340), (3, 16380), (6083, 60), (6019, 60), (5891, 252), (5635, 252), (5123, 11260), (6147, 1020), (4099, 12284), (16387, 16380), (11, 16372), (6091, 52), (6027, 52), (5899, 244), (5643, 244), (5131, 11252), (6155, 1012), (4107, 12276)]
private def lf_11 : List (Nat × Nat) := [(16395, 16372), (12225, 62), (12225, 60), (12225, 56), (12225, 48), (10945, 21822), (11201, 21566), (12225, 20542), (12225, 16446), (21825, 10942), (21825, 10936), (21825, 10928), (193, 32318), (12097, 190), (12097, 184), (12097, 176), (11073, 21694), (10433, 22078), (12097, 20670), (8385, 24126), (12097, 16574), (705, 30782), (11585, 702), (11585, 696), (11585, 688), (11585, 21182), (9153, 22590), (11585, 17086), (3009, 24638), (13633, 2750), (13633, 2744), (13633, 2736)]
private def lf_12 : List (Nat × Nat) := [(13633, 19134), (12033, 254), (12033, 252), (12033, 248), (12033, 240), (11009, 21758), (12033, 20734), (12033, 16638), (21761, 11006), (21761, 11000), (21761, 10992), (769, 30974), (11521, 766), (11521, 760), (11521, 752), (11521, 21246), (8961, 22782), (11521, 17150), (2817, 24830), (13569, 2814), (13569, 2808), (13569, 2800), (13569, 19198), (11265, 1022), (11265, 1020), (11265, 1016), (11265, 1008), (11265, 21502), (11265, 17406), (21505, 11262), (21505, 11256), (21505, 11248)]
private def lf_13 : List (Nat × Nat) := [(3073, 25598), (13313, 3070), (13313, 3064), (13313, 3056), (13313, 19454), (12289, 4094), (12289, 4092), (12289, 4088), (12289, 4080), (12289, 20478), (20481, 12286), (20481, 12280), (20481, 12272), (16385, 16382), (16385, 16380), (16385, 16376), (16385, 16368)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 78 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 78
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

private def g_s1 : Graph := extend g_0 0 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_s1 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 19 (extend g_s1 2 8) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 34 (extend g_s2 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 41 (extend g_s2 8 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 44 (extend g_s2 8 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 34 _ sub' cert_3
  · exact good_sound (a := 11269) (b := 506) sub' (by decide)
  · exact good_sound (a := 11947) (b := 340) sub' (by decide)
  · exact good_sound (a := 11271) (b := 504) sub' (by decide)
  · exact good_sound (a := 11951) (b := 336) sub' (by decide)
  · exact good_sound (a := 11271) (b := 496) sub' (by decide)
  · exact good_sound (a := 11951) (b := 336) sub' (by decide)
  · exact good_sound (a := 11271) (b := 496) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 41 _ sub' cert_4
  · exact good_sound (a := 11269) (b := 20986) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_5
  · exact good_sound (a := 11269) (b := 16890) sub' (by decide)

private def g_s3 : Graph := extend g_s1 2 12

private def g_s4 : Graph := extend g_s3 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 47 (extend g_s4 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 48 (extend g_s4 11 2) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 47 _ sub' cert_6
  · exact good_sound (a := 12293) (b := 4090) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_7
  · exact good_sound (a := 12295) (b := 4088) sub' (by decide)
  · exact good_sound (a := 12295) (b := 4080) sub' (by decide)
  · exact good_sound (a := 12295) (b := 4080) sub' (by decide)
  · exact good_sound (a := 12295) (b := 4080) sub' (by decide)
  · exact good_sound (a := 12295) (b := 4080) sub' (by decide)
  · exact good_sound (a := 12295) (b := 4080) sub' (by decide)
  · exact good_sound (a := 12295) (b := 4080) sub' (by decide)
  · exact good_sound (a := 12295) (b := 4080) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12293) (b := 20474) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 53 (extend g_s3 10 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 12293) (b := 2042) sub' (by decide)
  · exact good_sound (a := 10923) (b := 1364) sub' (by decide)
  · exact good_sound (a := 12295) (b := 2040) sub' (by decide)
  · exact good_sound (a := 10927) (b := 1360) sub' (by decide)
  · exact good_sound (a := 12295) (b := 2032) sub' (by decide)
  · exact good_sound (a := 10927) (b := 1360) sub' (by decide)
  · exact good_sound (a := 12295) (b := 2032) sub' (by decide)
  · exact good_sound (a := 10927) (b := 1360) sub' (by decide)
  · exact good_sound (a := 12295) (b := 2032) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 53 _ sub' cert_8
  · exact good_sound (a := 12293) (b := 18426) sub' (by decide)

private def g_s5 : Graph := extend g_s1 2 14

private def g_s6 : Graph := extend g_s5 12 0

private def g_s7 : Graph := extend g_s6 13 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 58 (extend g_s7 11 2) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2731) (b := 13652) sub' (by decide)
  · exact good_sound (a := 2731) (b := 13652) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_9
  · exact good_sound (a := 16391) (b := 4088) sub' (by decide)
  · exact good_sound (a := 16391) (b := 4080) sub' (by decide)
  · exact good_sound (a := 16391) (b := 4080) sub' (by decide)
  · exact good_sound (a := 16391) (b := 4080) sub' (by decide)
  · exact good_sound (a := 16391) (b := 4080) sub' (by decide)
  · exact good_sound (a := 16391) (b := 4080) sub' (by decide)
  · exact good_sound (a := 16391) (b := 4080) sub' (by decide)
  · exact good_sound (a := 16391) (b := 4080) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19115) (b := 13652) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16389) (b := 16378) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 16391) (b := 16376) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16368) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact good_sound (a := 16389) (b := 8186) sub' (by decide)
  · exact good_sound (a := 10923) (b := 5460) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8184) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact good_sound (a := 16391) (b := 8176) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 32762) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10917) (b := 21850) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 10885) (b := 21882) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_2
  · exact good_sound (a := 10757) (b := 22010) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 10245) (b := 22522) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 8197) (b := 24570) sub' (by decide)
  · exact node_5 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 63 (extend g_0 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 68 (extend g_0 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 72 (extend g_0 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 75 (extend g_0 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 77 (extend g_0 0 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10921) (b := 21846) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 10913) (b := 21854) sub' (by decide)
  · exact sound deg 3 63 _ sub' cert_10
  · exact good_sound (a := 10881) (b := 21886) sub' (by decide)
  · exact sound deg 3 68 _ sub' cert_11
  · exact good_sound (a := 10753) (b := 22014) sub' (by decide)
  · exact sound deg 3 72 _ sub' cert_12
  · exact good_sound (a := 10241) (b := 22526) sub' (by decide)
  · exact sound deg 3 75 _ sub' cert_13
  · exact good_sound (a := 8193) (b := 24574) sub' (by decide)
  · exact sound deg 2 77 _ sub' cert_14

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30153

theorem PEqualNP.Outside.L_lib_30153 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30153.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
