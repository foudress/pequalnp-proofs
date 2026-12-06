import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30176

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 13], [3, 10], [4, 12], [6, 14], [0, 15], [0, 5], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 6], [2, 3], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 13 ∧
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
  a.testBit 5 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [91, 0, 0, 91, 1, 11, 91, 91, 91, 0, 14, 59, 91, 91, 84, 88]), (6, [0, 92, 93, 94, 2, 0, 0, 6, 7, 95, 93, 93, 94, 94, 8, 96]), (11, [97, 97, 97, 0, 0, 97, 3, 98, 99, 100, 97, 0, 5, 101, 102, 103]), (1, [104, 0, 0, 105, 106, 104, 4, 107, 108, 109, 110, 111, 112, 0, 113, 114]), (14, [115, 116, 117, 117, 117, 0, 0, 118, 119, 120, 117, 117, 117, 117, 0, 121]), (12, [122, 122, 122, 123, 0, 122, 0, 124, 125, 126, 122, 122, 0, 123, 127, 128]), (0, [0, 0, 129, 130, 131, 132, 130, 0, 133, 134, 135, 136, 130, 130, 137, 138]), (7, [139, 0, 140, 141, 142, 139, 141, 0, 0, 143, 144, 145, 141, 141, 146, 147]), (11, [97, 97, 97, 0, 0, 97, 9, 98, 99, 100, 97, 0, 10, 101, 148, 103]), (4, [149, 149, 149, 150, 0, 149, 0, 151, 152, 153, 149, 149, 150, 150, 0, 154]), (12, [122, 122, 122, 123, 0, 122, 0, 124, 125, 126, 122, 122, 0, 123, 155, 128]), (6, [0, 156, 157, 94, 157, 0, 0, 12, 13, 95, 157, 157, 94, 94, 157, 158]), (0, [0, 0, 129, 130, 131, 132, 130, 0, 159, 160, 135, 136, 130, 130, 137, 138]), (7, [139, 0, 140, 141, 142, 139, 141, 0, 0, 161, 144, 145, 141, 141, 146, 147]), (15, [0, 0, 162, 15, 163, 164, 16, 165, 166, 167, 168, 169, 18, 23, 170, 0]), (2, [171, 172, 0, 0, 173, 174, 175, 176, 177, 178, 0, 179, 180, 181, 182, 183]), (14, [184, 185, 186, 186, 186, 0, 0, 187, 188, 189, 186, 186, 186, 186, 0, 17]), (2, [190, 172, 0, 0, 191, 190, 192, 190, 190, 193, 0, 194, 195, 181, 196, 183]), (2, [197, 172, 0, 0, 173, 174, 198, 199, 200, 201, 0, 179, 19, 181, 182, 183]), (14, [202, 203, 204, 205, 205, 0, 0, 206, 207, 208, 209, 210, 20, 205, 0, 195]), (1, [211, 0, 0, 212, 106, 211, 117, 213, 214, 215, 216, 217, 21, 0, 218, 219]), (3, [220, 221, 222, 0, 0, 220, 223, 224, 225, 226, 227, 228, 0, 229, 22, 230]), (4, [231, 232, 233, 234, 0, 235, 0, 236, 237, 238, 239, 240, 241, 234, 0, 242]), (5, [0, 24, 243, 38, 244, 0, 39, 245, 246, 247, 248, 249, 40, 45, 250, 0]), (1, [25, 0, 0, 26, 251, 252, 27, 29, 31, 253, 254, 255, 34, 0, 256, 257]), (6, [0, 92, 104, 104, 104, 0, 0, 258, 259, 260, 104, 104, 104, 104, 104, 261]), (2, [262, 172, 0, 0, 263, 264, 265, 266, 267, 268, 0, 269, 270, 271, 272, 273]), (14, [274, 28, 117, 117, 117, 0, 0, 118, 119, 120, 117, 117, 117, 117, 0, 275]), (2, [276, 172, 0, 0, 277, 276, 278, 279, 280, 281, 0, 282, 203, 283, 284, 285]), (0, [0, 0, 286, 286, 286, 30, 286, 0, 287, 288, 286, 286, 286, 286, 286, 289]), (6, [0, 132, 290, 290, 290, 0, 0, 132, 132, 132, 290, 290, 290, 290, 290, 291]), (6, [0, 92, 108, 94, 108, 0, 0, 32, 33, 95, 108, 108, 94, 94, 108, 292])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 129, 293, 131, 132, 293, 0, 133, 134, 135, 136, 293, 293, 137, 138]), (7, [139, 0, 140, 294, 142, 139, 294, 0, 0, 295, 144, 145, 294, 294, 146, 147]), (2, [296, 172, 0, 0, 263, 264, 297, 298, 299, 300, 0, 269, 35, 301, 272, 302]), (14, [303, 203, 304, 205, 205, 0, 0, 206, 207, 208, 209, 210, 36, 205, 0, 305]), (3, [220, 221, 222, 0, 0, 220, 223, 224, 225, 226, 227, 228, 0, 229, 37, 306]), (4, [307, 232, 233, 234, 0, 308, 0, 236, 237, 238, 239, 240, 241, 234, 0, 309]), (2, [310, 172, 0, 0, 173, 174, 311, 312, 313, 314, 0, 179, 315, 181, 182, 183]), (14, [316, 317, 318, 318, 318, 0, 0, 319, 320, 321, 318, 318, 318, 318, 0, 322]), (2, [323, 172, 0, 0, 173, 174, 324, 325, 326, 327, 0, 179, 41, 181, 182, 183]), (14, [328, 203, 329, 205, 205, 0, 0, 206, 207, 208, 209, 210, 42, 205, 0, 305]), (1, [211, 0, 0, 212, 106, 211, 117, 213, 214, 215, 216, 217, 43, 0, 218, 219]), (3, [220, 221, 222, 0, 0, 220, 223, 224, 225, 226, 227, 228, 0, 229, 44, 306]), (4, [330, 232, 233, 234, 0, 331, 0, 236, 237, 238, 239, 240, 241, 234, 0, 309]), (1, [46, 0, 0, 47, 106, 257, 48, 50, 52, 332, 110, 111, 55, 0, 218, 257]), (6, [0, 92, 104, 104, 104, 0, 0, 258, 259, 260, 104, 104, 104, 104, 104, 261]), (2, [333, 172, 0, 0, 173, 174, 334, 266, 267, 268, 0, 179, 212, 271, 182, 273]), (14, [115, 49, 117, 117, 117, 0, 0, 118, 119, 120, 117, 117, 117, 117, 0, 275]), (2, [276, 172, 0, 0, 277, 276, 278, 279, 280, 281, 0, 282, 203, 283, 284, 285]), (6, [0, 92, 107, 107, 107, 0, 0, 51, 335, 336, 107, 107, 107, 107, 107, 337]), (0, [0, 0, 129, 338, 131, 132, 338, 0, 133, 134, 135, 136, 338, 338, 137, 138]), (6, [0, 92, 108, 94, 108, 0, 0, 53, 54, 95, 108, 108, 94, 94, 108, 292]), (0, [0, 0, 129, 130, 131, 132, 130, 0, 133, 134, 135, 136, 130, 130, 137, 138]), (7, [139, 0, 140, 141, 142, 139, 141, 0, 0, 295, 144, 145, 141, 141, 146, 147]), (2, [339, 172, 0, 0, 173, 174, 340, 298, 299, 300, 0, 179, 56, 301, 182, 302]), (14, [202, 203, 304, 205, 205, 0, 0, 206, 207, 208, 209, 210, 57, 205, 0, 305]), (3, [220, 221, 222, 0, 0, 220, 223, 224, 225, 226, 227, 228, 0, 229, 58, 306]), (4, [231, 232, 233, 234, 0, 235, 0, 236, 237, 238, 239, 240, 241, 234, 0, 309]), (15, [0, 0, 162, 60, 163, 164, 61, 165, 166, 167, 168, 169, 63, 68, 170, 0]), (10, [341, 342, 343, 0, 344, 345, 346, 347, 348, 349, 0, 0, 350, 343, 351, 352]), (14, [184, 185, 186, 186, 186, 0, 0, 187, 188, 189, 186, 186, 186, 186, 0, 62]), (10, [353, 342, 353, 0, 354, 353, 355, 353, 353, 356, 0, 0, 357, 343, 358, 352]), (10, [359, 342, 343, 0, 344, 345, 360, 361, 362, 363, 0, 0, 64, 343, 351, 352])]
private def br_2 : List (Nat × List Nat) := [(14, [364, 365, 204, 366, 366, 0, 0, 367, 368, 369, 204, 370, 65, 366, 0, 357]), (1, [211, 0, 0, 371, 106, 211, 117, 213, 214, 215, 110, 372, 66, 0, 218, 219]), (3, [373, 221, 222, 0, 0, 373, 374, 375, 376, 377, 222, 378, 0, 229, 67, 230]), (4, [379, 380, 233, 381, 0, 382, 0, 383, 384, 385, 233, 386, 387, 381, 0, 388]), (6, [0, 92, 389, 94, 69, 0, 0, 72, 73, 95, 389, 74, 94, 94, 80, 292]), (10, [390, 390, 390, 0, 344, 390, 70, 391, 392, 393, 0, 0, 71, 343, 394, 395]), (12, [396, 397, 398, 399, 0, 396, 0, 400, 401, 402, 398, 403, 0, 399, 404, 405]), (3, [406, 221, 407, 0, 0, 406, 408, 375, 376, 377, 407, 378, 0, 229, 409, 306]), (0, [0, 0, 129, 130, 131, 132, 130, 0, 133, 134, 135, 136, 130, 130, 137, 138]), (7, [139, 0, 140, 141, 142, 139, 141, 0, 0, 410, 144, 145, 141, 141, 146, 147]), (10, [411, 411, 411, 0, 412, 411, 75, 413, 414, 415, 0, 0, 77, 343, 416, 417]), (1, [104, 0, 0, 418, 419, 104, 76, 107, 108, 109, 110, 420, 421, 0, 113, 114]), (14, [115, 422, 117, 117, 117, 0, 0, 118, 119, 120, 117, 117, 117, 117, 0, 275]), (12, [423, 423, 423, 123, 0, 423, 0, 424, 425, 426, 423, 78, 0, 123, 427, 428]), (1, [104, 0, 0, 371, 429, 104, 430, 107, 108, 109, 110, 372, 79, 0, 113, 114]), (11, [431, 432, 433, 0, 0, 432, 434, 435, 436, 437, 433, 0, 432, 433, 438, 439]), (10, [390, 390, 390, 0, 344, 390, 81, 391, 392, 393, 0, 0, 82, 343, 351, 395]), (4, [149, 149, 149, 440, 0, 149, 0, 441, 442, 443, 149, 444, 440, 440, 0, 445]), (3, [406, 221, 407, 0, 0, 406, 408, 375, 376, 377, 407, 378, 0, 229, 83, 306]), (4, [149, 149, 149, 381, 0, 149, 0, 446, 447, 448, 149, 149, 449, 381, 0, 154]), (6, [0, 92, 450, 94, 450, 0, 0, 85, 86, 95, 450, 450, 94, 94, 87, 96]), (0, [0, 0, 129, 130, 131, 132, 130, 0, 133, 451, 135, 136, 130, 130, 137, 138]), (7, [139, 0, 140, 141, 142, 139, 141, 0, 0, 452, 144, 145, 141, 141, 146, 147]), (4, [149, 149, 149, 453, 0, 149, 0, 446, 447, 448, 149, 149, 453, 453, 0, 154]), (6, [0, 92, 454, 94, 454, 0, 0, 89, 90, 455, 454, 454, 94, 94, 454, 96]), (0, [0, 0, 456, 130, 457, 291, 130, 0, 133, 458, 459, 460, 130, 130, 461, 138]), (7, [462, 0, 463, 141, 464, 462, 141, 0, 0, 465, 466, 467, 141, 141, 468, 147])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(52278, 13257), (19893, 12362), (17329, 15436), (19511, 12360), (19893, 12874), (19893, 45130), (3111, 28760), (3239, 28760), (3367, 28760), (3623, 28760), (1009, 11268), (19495, 12376), (35879, 28760), (35, 31836), (49210, 12229), (49202, 16333), (163, 31836), (803, 31836), (547, 31836), (52274, 13261), (51250, 14285), (53298, 12229), (16419, 15452), (32803, 31836), (32866, 32669), (3557, 28698), (99, 31772), (99, 32668), (99, 32540), (99, 32284), (3557, 61466), (7207, 24664)]
private def lf_1 : List (Nat × Nat) := [(3191, 12296), (7335, 24664), (7463, 24664), (7719, 24664), (23591, 8280), (39975, 24664), (19509, 13258), (52278, 12361), (16433, 16334), (33, 32734), (19765, 12490), (20021, 12490), (19505, 13262), (18481, 14286), (16417, 16350), (32801, 32734), (161, 32606), (19637, 13130), (52278, 12489), (16561, 16206), (17073, 15692), (19633, 13134), (18609, 14158), (16545, 16222), (32929, 32606), (52262, 13273), (3127, 28744), (3175, 12312), (3175, 13208), (3175, 13080), (3175, 12824), (35895, 28744)]
private def lf_2 : List (Nat × Nat) := [(56358, 9177), (929, 31838), (929, 31836), (929, 64606), (801, 31966), (545, 32222), (673, 32092), (52276, 13259), (49200, 16335), (32800, 32735), (52660, 12363), (52532, 12491), (52788, 12491), (52272, 13263), (51248, 14287), (49184, 16351), (32888, 9095), (2041, 8198), (49206, 16329), (32806, 32729), (49208, 9159), (32888, 9094), (32888, 8966), (32888, 8710), (51254, 14281), (49208, 13255), (2041, 8196), (49190, 16345), (2041, 40966), (32864, 32671), (32864, 31774), (32864, 31772)]
private def lf_3 : List (Nat × Nat) := [(32864, 32670), (32864, 32542), (32864, 32286), (421, 61466), (6121, 57366), (485, 61466), (933, 61466), (6121, 59414), (4581, 57370), (2041, 57350), (36960, 9095), (53296, 9159), (36960, 9094), (36960, 8966), (36960, 8710), (36966, 28569), (4581, 24602), (36960, 27676), (4199, 24600), (4199, 28568), (4199, 28440), (4199, 28184), (4199, 27672), (4199, 26648), (35, 31772), (49210, 13253), (163, 31772), (803, 31772), (547, 31772), (50234, 13253), (51258, 13253), (49186, 16349)]
private def lf_4 : List (Nat × Nat) := [(32803, 31772), (1961, 28692), (3573, 8202), (4195, 11276), (2025, 28692), (4199, 12168), (4199, 12040), (4199, 11784), (4199, 11272), (4199, 10248), (3191, 8200), (3573, 40970), (36966, 12185), (4581, 8218), (4195, 11292), (4199, 8216), (36918, 28617), (4199, 12184), (4199, 12056), (4199, 11800), (4199, 11288), (4199, 10264), (18345, 12308), (4581, 40986), (19508, 13259), (16432, 16335), (19892, 12363), (19764, 12491), (20020, 12491), (19504, 13263), (18480, 14287), (16416, 16351)]
private def lf_5 : List (Nat × Nat) := [(16434, 16333), (34, 32733), (546, 32221), (19506, 13261), (18482, 14285), (16418, 16349), (32802, 32733), (35, 32732), (35, 32604), (35, 32348), (35, 64604), (122, 9093), (16438, 16329), (38, 32729), (16442, 9157), (123, 9092), (123, 8964), (123, 8708), (18486, 14281), (16442, 13253), (123, 8196), (16422, 16345), (123, 40964), (98, 32669), (99, 64540), (421, 28698), (6121, 24598), (485, 28698), (99, 9092), (99, 8964), (99, 8708), (6121, 26646)]
private def lf_6 : List (Nat × Nat) := [(99, 8196), (2041, 24582), (99, 40964), (162, 31837), (162, 32605), (162, 32349), (162, 64605), (33, 31836), (33, 65502), (19511, 45128), (19510, 12361), (19510, 12489), (20145, 12620), (4194, 9093), (20530, 9157), (4195, 9092), (4195, 8964), (4195, 8708), (4195, 8196), (4195, 40964), (4198, 28569), (4195, 27676), (4199, 57368), (3191, 40968), (4198, 12185), (4150, 28617), (4199, 40984), (120, 9095), (16440, 9159), (120, 9094), (120, 8966), (120, 8710)]
private def lf_7 : List (Nat × Nat) := [(16440, 13255), (96, 32671), (96, 31774), (96, 31772), (96, 32670), (96, 32542), (96, 32286), (96, 65439), (4192, 9095), (20528, 9159), (4192, 9094), (4192, 8966), (4192, 8710), (4192, 28575), (4192, 27676), (4192, 12191), (4144, 28623), (33314, 32221), (32890, 9093), (49210, 9157), (163, 32604), (163, 32348), (163, 64604), (32930, 31837), (36962, 9093), (53298, 9157), (32888, 10119), (3065, 9222), (3065, 9220), (50230, 15305), (33830, 31705), (49208, 10183)]
private def lf_8 : List (Nat × Nat) := [(32888, 10118), (32888, 9990), (32888, 9734), (49208, 14279), (50214, 15321), (3065, 41990), (1445, 61466), (7145, 58390), (1509, 61466), (1957, 61466), (5605, 57370), (3065, 58374), (36960, 10119), (53296, 10183), (36960, 10118), (36960, 9990), (36960, 9734), (37990, 27545), (5605, 24602), (5223, 24600), (5223, 27544), (5223, 27416), (5223, 27160), (5223, 26648), (49210, 14277), (51258, 14277), (2985, 29716), (3049, 29716), (5223, 11144), (5223, 11016), (5223, 10760), (5223, 10248)]
private def lf_9 : List (Nat × Nat) := [(37990, 11161), (5605, 8218), (5223, 8216), (37942, 27593), (5223, 11160), (5223, 11032), (5223, 10776), (5223, 10264), (19369, 13332), (5605, 40986), (19377, 13388), (1063, 28760), (1191, 28760), (1319, 28760), (1575, 28760), (17447, 12376), (33831, 28760), (7081, 25684), (1509, 12298), (3057, 13324), (1127, 12296), (1127, 15240), (1127, 15112), (1127, 14856), (1127, 14344), (23465, 9300), (1127, 45064), (2985, 29780), (3057, 9228), (54326, 11209), (19369, 13396), (19121, 13644)]
private def lf_10 : List (Nat × Nat) := [(1063, 30808), (17463, 14408), (1191, 30808), (1319, 30808), (1575, 30808), (17447, 14424), (33831, 30808), (49210, 10181), (16435, 15436), (51258, 10181), (53298, 10181), (1509, 28698), (5159, 26712), (5287, 26712), (5415, 26712), (5671, 26712), (21543, 10328), (3191, 45064), (115, 15372), (99, 15372), (36962, 12165), (38946, 26589), (4195, 11268), (20531, 11332), (4195, 12164), (4195, 12036), (4195, 11780), (55330, 10205), (4195, 44036), (1127, 12312), (1127, 15256), (1127, 15128)]
private def lf_11 : List (Nat × Nat) := [(1127, 14872), (1127, 14360), (1127, 45080), (3255, 28744), (3383, 28744), (3639, 28744), (7223, 24648), (17313, 15452), (16929, 15838), (17057, 15708), (17313, 15388), (33697, 31836), (19893, 45642), (19509, 46026), (16433, 49102), (33313, 32222), (19505, 46030), (18481, 47054), (16417, 49118), (161, 65374), (19637, 45898), (16561, 48974), (33441, 32092), (19633, 45902), (18609, 46926), (16545, 48990)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 91 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 91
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
private theorem cert_0 : check 5 1 (extend g_0 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 11 (extend g_0 9 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 15 (extend g_s1 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 16 (extend g_s1 15 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 18 (extend g_s1 15 12) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 15 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 24 (extend g_s2 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 38 (extend g_s2 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 39 (extend g_s2 5 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 40 (extend g_s2 5 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 45 (extend g_s2 5 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 24 _ sub' cert_5
  · exact good_sound (a := 19508) (b := 13259) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_6
  · exact good_sound (a := 16432) (b := 16335) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 39 _ sub' cert_7
  · exact good_sound (a := 19892) (b := 12363) sub' (by decide)
  · exact good_sound (a := 19764) (b := 12491) sub' (by decide)
  · exact good_sound (a := 20020) (b := 12491) sub' (by decide)
  · exact good_sound (a := 19504) (b := 13263) sub' (by decide)
  · exact good_sound (a := 18480) (b := 14287) sub' (by decide)
  · exact sound deg 6 40 _ sub' cert_8
  · exact sound deg 6 45 _ sub' cert_9
  · exact good_sound (a := 16416) (b := 16351) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 52276) (b := 13259) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_2
  · exact good_sound (a := 49200) (b := 16335) sub' (by decide)
  · exact good_sound (a := 32800) (b := 32735) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_3
  · exact good_sound (a := 52660) (b := 12363) sub' (by decide)
  · exact good_sound (a := 52532) (b := 12491) sub' (by decide)
  · exact good_sound (a := 52788) (b := 12491) sub' (by decide)
  · exact good_sound (a := 52272) (b := 13263) sub' (by decide)
  · exact good_sound (a := 51248) (b := 14287) sub' (by decide)
  · exact sound deg 6 18 _ sub' cert_4
  · exact node_2 deg sub'
  · exact good_sound (a := 49184) (b := 16351) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 60 (extend g_s3 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 61 (extend g_s3 15 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 63 (extend g_s3 15 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 68 (extend g_s3 15 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 52276) (b := 13259) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_10
  · exact good_sound (a := 49200) (b := 16335) sub' (by decide)
  · exact good_sound (a := 32800) (b := 32735) sub' (by decide)
  · exact sound deg 3 61 _ sub' cert_11
  · exact good_sound (a := 52660) (b := 12363) sub' (by decide)
  · exact good_sound (a := 52532) (b := 12491) sub' (by decide)
  · exact good_sound (a := 52788) (b := 12491) sub' (by decide)
  · exact good_sound (a := 52272) (b := 13263) sub' (by decide)
  · exact good_sound (a := 51248) (b := 14287) sub' (by decide)
  · exact sound deg 6 63 _ sub' cert_12
  · exact sound deg 6 68 _ sub' cert_13
  · exact good_sound (a := 49184) (b := 16351) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 84 (extend g_0 9 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 88 (extend g_0 9 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 52278) (b := 13257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 52278) (b := 13257) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact sound deg 3 11 _ sub' cert_1
  · exact good_sound (a := 52278) (b := 13257) sub' (by decide)
  · exact good_sound (a := 52278) (b := 13257) sub' (by decide)
  · exact good_sound (a := 52278) (b := 13257) sub' (by decide)
  · exact absurd rfl hne
  · exact node_1 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 52278) (b := 13257) sub' (by decide)
  · exact good_sound (a := 52278) (b := 13257) sub' (by decide)
  · exact sound deg 3 84 _ sub' cert_14
  · exact sound deg 3 88 _ sub' cert_15

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30176

theorem PEqualNP.Outside.L_lib_30176 : let N : List (List ℕ) := [[1, 7], [2, 13], [3, 10], [4, 12], [6, 14], [0, 15], [0, 5], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 6], [2, 3], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30176.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
