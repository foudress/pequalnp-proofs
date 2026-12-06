import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30078

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 12 ∧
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
  a.testBit 10 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [108, 0, 0, 108, 1, 108, 24, 108, 108, 0, 108, 64, 75, 108, 80]), (12, [109, 2, 110, 3, 111, 0, 0, 112, 113, 114, 4, 115, 0, 116, 23]), (14, [0, 0, 117, 118, 119, 118, 120, 121, 122, 123, 118, 124, 120, 125, 0]), (2, [126, 127, 0, 0, 0, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137]), (14, [0, 0, 117, 5, 119, 6, 120, 121, 122, 123, 8, 124, 120, 21, 0]), (2, [138, 127, 0, 0, 0, 139, 140, 141, 142, 143, 133, 134, 135, 144, 145]), (2, [146, 147, 0, 0, 0, 7, 140, 148, 149, 150, 151, 134, 135, 152, 145]), (11, [153, 154, 155, 155, 155, 0, 156, 157, 158, 159, 155, 0, 0, 160, 161]), (13, [0, 162, 163, 163, 9, 163, 0, 13, 14, 164, 163, 15, 18, 0, 165]), (2, [166, 147, 0, 0, 0, 10, 167, 168, 169, 170, 151, 171, 172, 12, 173]), (11, [174, 175, 11, 176, 176, 0, 177, 178, 179, 180, 176, 0, 0, 181, 182]), (1, [183, 0, 0, 184, 185, 183, 183, 183, 183, 183, 0, 186, 183, 183, 183]), (5, [187, 188, 189, 189, 190, 0, 0, 191, 192, 193, 189, 194, 195, 0, 196]), (0, [0, 0, 197, 198, 199, 198, 200, 0, 201, 202, 198, 203, 200, 198, 200]), (7, [204, 0, 205, 206, 207, 206, 204, 0, 0, 208, 206, 209, 204, 206, 204]), (4, [210, 211, 212, 213, 0, 0, 214, 215, 216, 217, 212, 0, 218, 16, 219]), (1, [220, 0, 0, 221, 185, 222, 220, 220, 220, 220, 0, 223, 220, 17, 220]), (5, [224, 225, 226, 226, 227, 0, 0, 228, 229, 230, 226, 231, 232, 0, 233]), (11, [234, 235, 236, 236, 236, 0, 237, 238, 239, 240, 236, 0, 0, 19, 241]), (2, [242, 147, 0, 0, 0, 243, 167, 244, 245, 246, 151, 134, 135, 20, 173]), (5, [187, 225, 247, 247, 190, 0, 0, 191, 192, 193, 247, 194, 248, 0, 249]), (5, [250, 251, 247, 247, 252, 0, 0, 253, 254, 255, 247, 256, 22, 0, 257]), (11, [153, 154, 155, 155, 155, 0, 258, 157, 158, 159, 155, 0, 0, 248, 259]), (6, [0, 260, 261, 261, 262, 261, 0, 263, 264, 265, 261, 266, 267, 268, 0]), (12, [269, 270, 110, 25, 111, 0, 0, 271, 272, 273, 40, 115, 0, 274, 275]), (2, [126, 127, 0, 0, 0, 128, 129, 130, 131, 132, 133, 26, 33, 136, 137]), (10, [276, 277, 0, 0, 27, 278, 279, 280, 281, 282, 0, 28, 29, 283, 284]), (3, [285, 286, 287, 0, 0, 0, 288, 289, 290, 291, 292, 293, 294, 295, 296]), (3, [297, 286, 287, 0, 0, 0, 288, 298, 299, 291, 292, 293, 294, 300, 296]), (13, [0, 301, 302, 302, 302, 302, 0, 30, 31, 303, 302, 304, 32, 0, 305]), (0, [0, 0, 306, 307, 199, 307, 200, 0, 308, 309, 307, 203, 200, 307, 200]), (7, [204, 0, 310, 311, 207, 311, 204, 0, 0, 312, 311, 209, 204, 311, 204])]
private def br_1 : List (Nat × List Nat) := [(3, [313, 286, 287, 0, 0, 0, 314, 315, 316, 317, 292, 293, 294, 318, 296]), (10, [276, 277, 0, 0, 34, 278, 279, 280, 281, 282, 0, 35, 36, 283, 284]), (3, [319, 286, 287, 0, 0, 0, 288, 320, 321, 291, 292, 293, 294, 322, 296]), (3, [297, 286, 287, 0, 0, 0, 288, 298, 299, 291, 292, 293, 294, 300, 296]), (13, [0, 301, 302, 302, 302, 302, 0, 37, 38, 323, 302, 304, 39, 0, 305]), (0, [0, 0, 324, 325, 199, 325, 200, 0, 308, 309, 325, 203, 200, 325, 200]), (7, [204, 0, 326, 327, 207, 327, 204, 0, 0, 312, 327, 209, 204, 327, 204]), (3, [313, 286, 287, 0, 0, 0, 314, 315, 316, 317, 292, 293, 294, 318, 296]), (13, [0, 301, 302, 302, 302, 302, 0, 41, 42, 164, 302, 304, 43, 0, 305]), (0, [0, 0, 197, 198, 199, 198, 200, 0, 308, 309, 198, 203, 200, 198, 200]), (7, [204, 0, 205, 206, 207, 206, 204, 0, 0, 312, 206, 209, 204, 206, 204]), (4, [328, 329, 330, 331, 0, 0, 332, 333, 334, 335, 330, 0, 44, 54, 336]), (11, [234, 337, 338, 338, 338, 0, 339, 238, 239, 240, 338, 0, 0, 45, 340]), (14, [0, 0, 117, 341, 119, 160, 120, 342, 343, 344, 46, 124, 120, 53, 0]), (3, [313, 286, 287, 0, 0, 0, 345, 315, 316, 317, 292, 47, 48, 52, 346]), (5, [347, 348, 349, 349, 350, 0, 0, 351, 352, 353, 349, 354, 248, 0, 355]), (5, [49, 348, 349, 349, 350, 0, 0, 50, 51, 353, 349, 354, 248, 0, 355]), (1, [356, 0, 0, 357, 358, 359, 360, 356, 356, 361, 0, 224, 360, 362, 360]), (0, [0, 0, 363, 364, 365, 198, 366, 0, 367, 368, 198, 369, 366, 370, 366]), (1, [371, 0, 0, 372, 373, 359, 371, 371, 374, 375, 0, 229, 371, 376, 371]), (5, [377, 348, 349, 349, 350, 0, 0, 378, 379, 353, 349, 354, 248, 0, 355]), (5, [250, 380, 381, 381, 382, 0, 0, 253, 254, 255, 381, 383, 248, 0, 384]), (11, [234, 337, 338, 338, 338, 0, 339, 238, 239, 240, 338, 0, 0, 55, 340]), (14, [0, 0, 117, 341, 119, 160, 120, 342, 343, 344, 56, 124, 120, 63, 0]), (3, [313, 286, 287, 0, 0, 0, 345, 315, 316, 317, 292, 57, 58, 62, 346]), (5, [347, 348, 349, 349, 350, 0, 0, 351, 352, 353, 349, 354, 248, 0, 355]), (5, [59, 348, 349, 349, 350, 0, 0, 60, 61, 353, 349, 354, 248, 0, 355]), (1, [356, 0, 0, 357, 358, 359, 360, 356, 356, 361, 0, 224, 360, 362, 360]), (0, [0, 0, 363, 364, 365, 198, 366, 0, 367, 368, 198, 369, 366, 370, 366]), (1, [371, 0, 0, 372, 373, 359, 371, 371, 374, 375, 0, 229, 371, 376, 371]), (5, [377, 348, 349, 349, 350, 0, 0, 378, 379, 353, 349, 354, 248, 0, 355]), (5, [250, 380, 381, 381, 382, 0, 0, 253, 254, 255, 381, 383, 248, 0, 384])]
private def br_2 : List (Nat × List Nat) := [(12, [385, 65, 110, 66, 111, 0, 0, 386, 387, 388, 67, 115, 0, 389, 74]), (14, [0, 0, 117, 118, 119, 118, 120, 390, 391, 392, 118, 124, 120, 125, 0]), (3, [393, 394, 395, 0, 0, 0, 396, 397, 398, 399, 292, 293, 294, 400, 401]), (13, [0, 402, 403, 403, 403, 403, 0, 68, 69, 164, 403, 70, 72, 0, 404]), (0, [0, 0, 197, 198, 199, 198, 200, 0, 405, 406, 198, 203, 200, 198, 200]), (7, [204, 0, 205, 206, 207, 206, 204, 0, 0, 407, 206, 209, 204, 206, 204]), (4, [210, 408, 409, 410, 0, 0, 411, 215, 216, 217, 409, 0, 412, 71, 413]), (5, [414, 415, 416, 416, 417, 0, 0, 418, 419, 420, 416, 421, 232, 0, 422]), (4, [328, 408, 409, 410, 0, 0, 332, 333, 334, 335, 409, 0, 423, 73, 413]), (5, [414, 415, 416, 416, 417, 0, 0, 418, 419, 420, 416, 421, 232, 0, 422]), (6, [0, 424, 425, 425, 425, 425, 0, 426, 427, 428, 425, 266, 267, 429, 0]), (13, [0, 301, 302, 302, 302, 302, 0, 76, 77, 164, 302, 304, 78, 0, 305]), (0, [0, 0, 197, 198, 199, 198, 200, 0, 308, 309, 198, 203, 200, 198, 200]), (7, [204, 0, 205, 206, 207, 206, 204, 0, 0, 312, 206, 209, 204, 206, 204]), (11, [234, 337, 338, 338, 338, 0, 339, 238, 239, 240, 338, 0, 0, 79, 340]), (5, [430, 348, 349, 349, 350, 0, 0, 431, 432, 433, 349, 354, 248, 0, 384]), (12, [269, 434, 110, 81, 111, 0, 0, 271, 272, 273, 96, 115, 0, 274, 107]), (2, [126, 127, 0, 0, 0, 128, 129, 130, 131, 132, 133, 82, 89, 136, 435]), (10, [276, 277, 0, 0, 83, 278, 279, 280, 281, 282, 0, 84, 85, 283, 284]), (3, [285, 286, 287, 0, 0, 0, 288, 289, 290, 291, 292, 293, 294, 295, 436]), (3, [297, 286, 287, 0, 0, 0, 288, 298, 299, 291, 292, 293, 294, 300, 436]), (13, [0, 301, 302, 302, 302, 302, 0, 86, 87, 303, 302, 304, 88, 0, 437]), (0, [0, 0, 306, 307, 199, 307, 200, 0, 308, 309, 307, 203, 200, 307, 200]), (7, [204, 0, 310, 311, 207, 311, 204, 0, 0, 312, 311, 209, 204, 311, 204]), (3, [313, 286, 287, 0, 0, 0, 314, 315, 316, 317, 292, 293, 294, 318, 438]), (10, [276, 277, 0, 0, 90, 278, 279, 280, 281, 282, 0, 91, 92, 283, 284]), (3, [319, 286, 287, 0, 0, 0, 288, 320, 321, 291, 292, 293, 294, 322, 436]), (3, [297, 286, 287, 0, 0, 0, 288, 298, 299, 291, 292, 293, 294, 300, 436]), (13, [0, 301, 302, 302, 302, 302, 0, 93, 94, 323, 302, 304, 95, 0, 439]), (0, [0, 0, 324, 325, 199, 325, 200, 0, 308, 309, 325, 203, 200, 325, 200]), (7, [204, 0, 326, 327, 207, 327, 204, 0, 0, 312, 327, 209, 204, 327, 204]), (3, [313, 286, 287, 0, 0, 0, 314, 315, 316, 317, 292, 293, 294, 318, 438])]
private def br_3 : List (Nat × List Nat) := [(13, [0, 301, 302, 302, 302, 302, 0, 97, 98, 164, 302, 304, 99, 0, 440]), (0, [0, 0, 197, 198, 199, 198, 200, 0, 308, 309, 198, 203, 200, 198, 200]), (7, [204, 0, 205, 206, 207, 206, 204, 0, 0, 312, 206, 209, 204, 206, 204]), (11, [234, 337, 338, 338, 338, 0, 339, 238, 239, 240, 338, 0, 0, 100, 441]), (4, [328, 329, 330, 331, 0, 0, 332, 333, 334, 335, 330, 0, 101, 104, 442]), (6, [0, 443, 444, 445, 262, 446, 0, 447, 448, 449, 102, 266, 267, 103, 0]), (5, [450, 348, 349, 349, 350, 0, 0, 450, 450, 450, 349, 354, 451, 0, 450]), (5, [452, 380, 381, 381, 382, 0, 0, 453, 454, 455, 381, 383, 451, 0, 456]), (6, [0, 443, 444, 445, 262, 446, 0, 447, 448, 449, 105, 266, 267, 106, 0]), (5, [450, 348, 349, 349, 350, 0, 0, 450, 450, 450, 349, 354, 451, 0, 450]), (5, [452, 380, 381, 381, 382, 0, 0, 453, 454, 455, 381, 383, 451, 0, 456]), (6, [0, 457, 458, 458, 458, 458, 0, 447, 448, 459, 458, 460, 267, 461, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(10153, 22614), (17518, 7057), (1131, 6164), (1135, 6160), (1135, 7056), (1135, 6928), (1135, 6672), (1151, 6144), (17518, 15249), (9259, 22612), (17512, 6166), (9263, 22608), (9279, 20544), (9263, 23504), (9263, 23376), (9263, 23120), (9279, 22592), (25704, 6166), (1031, 6168), (1030, 31737), (1127, 6168), (1095, 6168), (1158, 6168), (1284, 6168), (1540, 6168), (1028, 31737), (10169, 22598), (10169, 20550), (9223, 6168), (17414, 15353), (1031, 30840), (9255, 22616)]
private def lf_1 : List (Nat × Nat) := [(17478, 15281), (1158, 30840), (1284, 30840), (1540, 30840), (9223, 22648), (17414, 15345), (1031, 28768), (1030, 31729), (1158, 28768), (1284, 28768), (1540, 28768), (1028, 31729), (9223, 20576), (3103, 28768), (3102, 28768), (3100, 28768), (19546, 13221), (3230, 28768), (3356, 28768), (3612, 28768), (11295, 20576), (19482, 13285), (9262, 23505), (9260, 23505), (9770, 22997), (25644, 7121), (1031, 14384), (17476, 15281), (1158, 14384), (1284, 14384), (1540, 14384), (9272, 23495)]
private def lf_2 : List (Nat × Nat) := [(9272, 21447), (17412, 15345), (3993, 28774), (3098, 29669), (3096, 29671), (19544, 13223), (3992, 28775), (3864, 28903), (3608, 29159), (11288, 21479), (19480, 13287), (3100, 29667), (3092, 29675), (9645, 22610), (9276, 23491), (25668, 7089), (1070, 23505), (1068, 23505), (9223, 6192), (9223, 7088), (9223, 6960), (9223, 6704), (9223, 6176), (9223, 4128), (17452, 7121), (9386, 22613), (9257, 22614), (9390, 22609), (9406, 20545), (9390, 23377), (9390, 23121), (9406, 22593)]
private def lf_3 : List (Nat × Nat) := [(9532, 20673), (10026, 22741), (9385, 22614), (9516, 22737), (9516, 23249), (9532, 22721), (1055, 14368), (1054, 14368), (1044, 14368), (1052, 14368), (17500, 14368), (1182, 14368), (1308, 14368), (1564, 14368), (11308, 21457), (17436, 14368), (11324, 21443), (9621, 20586), (9629, 20578), (9661, 22594), (1469, 30786), (1070, 31697), (1068, 31699), (1084, 31683), (1468, 30787), (1340, 30915), (1596, 30915), (3132, 29635), (9247, 4128), (17468, 15299), (3103, 12320), (3102, 12320)]
private def lf_4 : List (Nat × Nat) := [(3100, 12320), (19548, 12320), (3230, 12320), (3356, 12320), (3612, 12320), (19484, 12320), (1031, 12320), (12185, 20582), (1158, 12320), (1284, 12320), (1540, 12320), (1068, 31697), (11295, 4128), (17452, 15313), (1087, 28736), (1086, 28736), (1084, 28736), (1214, 28736), (1340, 28736), (1596, 28736), (3132, 28736), (17454, 7121), (3167, 4128), (19486, 4128), (1134, 23441), (1132, 23441), (9263, 6224), (9263, 7120), (9263, 6992), (9263, 6736), (9279, 6208), (9279, 4160)]
private def lf_5 : List (Nat × Nat) := [(9324, 23441), (17514, 7061), (2025, 6166), (1131, 7060), (1131, 6932), (1131, 6676), (17514, 15253), (2025, 22550), (1027, 6168), (1026, 31741), (1123, 6168), (1091, 6168), (1154, 6168), (1794, 6168), (1538, 31229), (9219, 6168), (17410, 15357), (17522, 7053), (1038, 29665), (1036, 29665), (17482, 15285), (1139, 7052), (1139, 6924), (1546, 31221), (1032, 31735), (1143, 6152), (1143, 4104), (17522, 15245), (17422, 13281), (19554, 5005), (3171, 5004), (3171, 4876)]
private def lf_6 : List (Nat × Nat) := [(19554, 13197), (9278, 21441), (9276, 21441), (9786, 22981), (11324, 21441), (25662, 5057), (9402, 22597), (9273, 22598), (9406, 21313), (9406, 21057), (10042, 22725), (9401, 22598), (9532, 21185), (1039, 12320), (1103, 12320), (1166, 12320), (1292, 12320), (1548, 12320), (1143, 12296), (17522, 5005), (1139, 5004), (1139, 4876), (17522, 13197), (9786, 20933), (9402, 20549), (9273, 20550), (10042, 20677), (9401, 20550), (1055, 12320), (1054, 29665), (1044, 29665), (1052, 29665)]
private def lf_7 : List (Nat × Nat) := [(1119, 12320), (1182, 12320), (1308, 12320), (1564, 12320), (17438, 13281), (3102, 29665), (3100, 29665), (3167, 12320), (19486, 13281), (11287, 20584), (9279, 21440), (9279, 21312), (9279, 21056), (17484, 12320), (17420, 13281), (27720, 5047), (1086, 21441), (1068, 21441), (1084, 21441), (11275, 5044), (11275, 4916), (1578, 31189), (3132, 21441), (17468, 5057), (27740, 5027), (1461, 20554), (1453, 30802), (11677, 20578), (1469, 20546), (1469, 21058), (1469, 28738), (1194, 30805)]
private def lf_8 : List (Nat × Nat) := [(1206, 20553), (1198, 30801), (1214, 20545), (1214, 21313), (1214, 21057), (1214, 30785), (1214, 28737), (1340, 20675), (1332, 20683), (1324, 30931), (27740, 4898), (1340, 21187), (1340, 28867), (25672, 7095), (9227, 7092), (9227, 6964), (1086, 29633), (1068, 29633), (1084, 29633), (3132, 29633), (17470, 5057), (17534, 7041), (1151, 7040), (1151, 6912), (1151, 6656), (17534, 15233), (9279, 23488), (9279, 23360), (9279, 23104), (17526, 7049), (1038, 31713), (1036, 31713)]
private def lf_9 : List (Nat × Nat) := [(17486, 15265), (1143, 7048), (1143, 6920), (1143, 6664), (17526, 15241), (17422, 15329), (9278, 23489), (9276, 23489), (25662, 7105), (9406, 23361), (9406, 23105), (9532, 23233), (1054, 31713), (1044, 31713), (1052, 31713), (1119, 14368), (11304, 21463), (17438, 15329), (25694, 7073), (1086, 23489), (1068, 23489), (1084, 23489), (9247, 7072), (9247, 6944), (9247, 6688), (9247, 6176), (17470, 7105), (12201, 20566), (1150, 23425), (1148, 23425), (9279, 7104), (9279, 6976)]
private def lf_10 : List (Nat × Nat) := [(9279, 6720), (9340, 23425), (27742, 5025), (11295, 5024), (11295, 4896), (11295, 4640), (18409, 6166), (17414, 6168), (17418, 15349), (25658, 7109), (17422, 12320), (25658, 5061), (25642, 7125), (19486, 12320), (17438, 12320), (26537, 6230), (9259, 6228), (11287, 4200), (11295, 4192), (9259, 7124), (9259, 6996), (9259, 6740), (11356, 21409), (11356, 4128), (1087, 12352), (1214, 12352), (1340, 12352), (1596, 12352), (17470, 12352), (1150, 21377), (1148, 21377), (1642, 22933)]
private def lf_11 : List (Nat × Nat) := [(3196, 21377), (9340, 21377)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 108 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 108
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

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_s1 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 4 (extend g_s1 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_s1 12 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17518) (b := 7057) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 1131) (b := 6164) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_1
  · exact good_sound (a := 1135) (b := 6160) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1135) (b := 7056) sub' (by decide)
  · exact good_sound (a := 1135) (b := 6928) sub' (by decide)
  · exact good_sound (a := 1135) (b := 6672) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_2
  · exact good_sound (a := 1151) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17518) (b := 15249) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_3

private def g_s2 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 25 (extend g_s2 12 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 41 (extend g_s3 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 42 (extend g_s3 13 8) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 44 (extend g_s4 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 54 (extend g_s4 4 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1055) (b := 12320) sub' (by decide)
  · exact good_sound (a := 1054) (b := 29665) sub' (by decide)
  · exact good_sound (a := 1044) (b := 29665) sub' (by decide)
  · exact good_sound (a := 1052) (b := 29665) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1119) (b := 12320) sub' (by decide)
  · exact good_sound (a := 1182) (b := 12320) sub' (by decide)
  · exact good_sound (a := 1308) (b := 12320) sub' (by decide)
  · exact good_sound (a := 1564) (b := 12320) sub' (by decide)
  · exact good_sound (a := 1044) (b := 29665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 44 _ sub' cert_7
  · exact sound deg 6 54 _ sub' cert_8
  · exact good_sound (a := 17438) (b := 13281) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9278) (b := 21441) sub' (by decide)
  · exact good_sound (a := 9276) (b := 21441) sub' (by decide)
  · exact good_sound (a := 9276) (b := 21441) sub' (by decide)
  · exact good_sound (a := 9276) (b := 21441) sub' (by decide)
  · exact good_sound (a := 9276) (b := 21441) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 41 _ sub' cert_5
  · exact sound deg 2 42 _ sub' cert_6
  · exact good_sound (a := 9770) (b := 22997) sub' (by decide)
  · exact good_sound (a := 9276) (b := 21441) sub' (by decide)
  · exact good_sound (a := 11324) (b := 21441) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 25662) (b := 5057) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17514) (b := 7061) sub' (by decide)
  · exact good_sound (a := 2025) (b := 6166) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6164) sub' (by decide)
  · exact sound deg 5 25 _ sub' cert_4
  · exact good_sound (a := 1135) (b := 6160) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1131) (b := 7060) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6932) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6676) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1151) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17514) (b := 15253) sub' (by decide)
  · exact good_sound (a := 2025) (b := 22550) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 64 (extend g_0 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 75 (extend g_0 9 12) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 9 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 81 (extend g_s5 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 96 (extend g_s5 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 107 (extend g_s5 12 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17514) (b := 7061) sub' (by decide)
  · exact good_sound (a := 18409) (b := 6166) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6164) sub' (by decide)
  · exact sound deg 5 81 _ sub' cert_11
  · exact good_sound (a := 1135) (b := 6160) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1131) (b := 7060) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6932) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6676) sub' (by decide)
  · exact sound deg 6 96 _ sub' cert_12
  · exact good_sound (a := 1151) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17514) (b := 15253) sub' (by decide)
  · exact sound deg 2 107 _ sub' cert_13

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10153) (b := 22614) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10153) (b := 22614) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 10153) (b := 22614) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 10153) (b := 22614) sub' (by decide)
  · exact good_sound (a := 10153) (b := 22614) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10153) (b := 22614) sub' (by decide)
  · exact sound deg 5 64 _ sub' cert_9
  · exact sound deg 4 75 _ sub' cert_10
  · exact good_sound (a := 10153) (b := 22614) sub' (by decide)
  · exact node_5 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30078

theorem PEqualNP.Outside.L_lib_30078 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30078.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
