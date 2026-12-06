import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30178

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 13], [3, 10], [6, 14], [0, 5], [0, 1], [4, 15], [1, 8], [2, 9], [1, 2], [3, 11], [6, 12], [3, 6], [2, 3], [4, 6], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 13 ∧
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
  a.testBit 6 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 0, 107, 1, 64, 0, 108, 109, 110, 111, 112, 113, 114, 65, 106, 108]), (12, [115, 116, 117, 0, 118, 2, 0, 119, 120, 121, 117, 117, 0, 117, 122, 27]), (13, [123, 124, 0, 0, 125, 126, 3, 127, 128, 129, 130, 131, 132, 0, 133, 134]), (15, [135, 136, 137, 138, 0, 0, 139, 140, 141, 142, 143, 144, 145, 4, 146, 0]), (6, [147, 148, 149, 150, 0, 5, 0, 151, 152, 153, 154, 155, 156, 16, 157, 0]), (11, [158, 159, 160, 6, 161, 11, 0, 162, 163, 164, 160, 0, 0, 160, 165, 166]), (9, [167, 0, 0, 168, 167, 7, 167, 167, 167, 0, 9, 10, 169, 170, 171, 172]), (14, [8, 173, 174, 175, 0, 176, 0, 177, 178, 179, 174, 174, 180, 175, 0, 181]), (4, [0, 182, 183, 184, 0, 0, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194]), (2, [195, 196, 0, 0, 197, 198, 199, 200, 201, 202, 0, 203, 204, 205, 206, 207]), (10, [208, 209, 210, 0, 211, 212, 213, 214, 215, 216, 0, 0, 217, 210, 218, 219]), (9, [167, 0, 0, 168, 167, 12, 167, 167, 167, 0, 14, 15, 220, 170, 171, 172]), (14, [13, 173, 174, 175, 0, 176, 0, 177, 178, 179, 174, 174, 180, 175, 0, 181]), (4, [0, 182, 183, 184, 0, 0, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194]), (2, [195, 196, 0, 0, 197, 198, 199, 200, 201, 202, 0, 203, 204, 205, 206, 207]), (10, [208, 209, 210, 0, 211, 212, 213, 214, 215, 216, 0, 0, 217, 210, 218, 219]), (11, [158, 159, 160, 17, 221, 22, 0, 162, 163, 164, 160, 0, 0, 160, 222, 166]), (9, [167, 0, 0, 168, 167, 18, 167, 167, 167, 0, 20, 21, 223, 224, 171, 172]), (14, [19, 173, 174, 175, 0, 176, 0, 177, 178, 179, 174, 174, 180, 175, 0, 181]), (4, [0, 182, 183, 184, 0, 0, 185, 186, 187, 188, 189, 190, 191, 225, 193, 194]), (2, [195, 196, 0, 0, 226, 198, 227, 200, 201, 202, 0, 203, 204, 205, 228, 207]), (10, [208, 209, 210, 0, 229, 212, 230, 214, 215, 216, 0, 0, 217, 210, 231, 219]), (9, [167, 0, 0, 168, 167, 23, 167, 167, 167, 0, 25, 26, 220, 224, 171, 172]), (14, [24, 173, 174, 175, 0, 176, 0, 177, 178, 179, 174, 174, 180, 175, 0, 181]), (4, [0, 182, 183, 184, 0, 0, 185, 186, 187, 188, 189, 190, 191, 225, 193, 194]), (2, [195, 196, 0, 0, 226, 198, 227, 200, 201, 202, 0, 203, 204, 205, 228, 207]), (10, [208, 209, 210, 0, 229, 212, 230, 214, 215, 216, 0, 0, 217, 210, 231, 219]), (13, [123, 124, 0, 0, 125, 126, 28, 127, 128, 129, 232, 233, 234, 0, 133, 134]), (15, [235, 236, 237, 29, 0, 0, 139, 238, 239, 240, 237, 237, 237, 237, 63, 0]), (6, [147, 148, 149, 241, 0, 242, 0, 151, 152, 153, 154, 155, 156, 30, 243, 0]), (11, [158, 159, 160, 31, 244, 245, 0, 162, 163, 164, 160, 0, 0, 160, 246, 47]), (10, [208, 247, 248, 0, 249, 250, 32, 214, 215, 216, 0, 0, 37, 248, 251, 42])]
private def br_1 : List (Nat × List Nat) := [(9, [252, 0, 0, 253, 252, 33, 252, 252, 252, 0, 35, 230, 254, 255, 256, 36]), (14, [34, 257, 258, 259, 0, 260, 0, 261, 262, 263, 258, 264, 265, 259, 0, 266]), (4, [0, 267, 268, 269, 0, 0, 270, 271, 272, 273, 274, 190, 191, 275, 276, 194]), (2, [195, 277, 0, 0, 278, 279, 227, 200, 201, 202, 0, 280, 281, 282, 283, 284]), (14, [285, 257, 286, 259, 0, 260, 0, 287, 288, 289, 286, 264, 265, 259, 0, 266]), (9, [252, 0, 0, 253, 252, 38, 252, 252, 252, 0, 40, 290, 223, 224, 256, 41]), (14, [39, 173, 258, 175, 0, 176, 0, 177, 178, 179, 258, 291, 292, 175, 0, 181]), (4, [0, 182, 183, 269, 0, 0, 270, 186, 187, 188, 189, 293, 191, 225, 276, 194]), (2, [195, 196, 0, 0, 278, 198, 227, 200, 201, 202, 0, 294, 295, 205, 283, 207]), (14, [296, 173, 286, 175, 0, 176, 0, 297, 298, 299, 286, 291, 292, 175, 0, 181]), (9, [252, 0, 0, 253, 252, 43, 252, 252, 252, 0, 45, 219, 300, 255, 256, 46]), (14, [44, 173, 258, 175, 0, 176, 0, 177, 178, 179, 258, 301, 292, 175, 0, 181]), (4, [0, 182, 183, 269, 0, 0, 270, 186, 187, 188, 189, 302, 303, 275, 276, 194]), (2, [195, 196, 0, 0, 278, 198, 227, 200, 201, 202, 0, 294, 295, 205, 283, 207]), (14, [296, 173, 286, 175, 0, 176, 0, 297, 298, 299, 286, 301, 292, 175, 0, 181]), (10, [208, 247, 248, 0, 249, 250, 48, 214, 215, 216, 0, 0, 53, 248, 251, 58]), (9, [252, 0, 0, 253, 252, 49, 252, 252, 252, 0, 51, 230, 304, 255, 256, 52]), (14, [50, 257, 258, 259, 0, 260, 0, 261, 262, 263, 258, 264, 265, 259, 0, 266]), (4, [0, 267, 268, 269, 0, 0, 270, 271, 272, 273, 274, 190, 303, 275, 276, 194]), (2, [195, 277, 0, 0, 278, 279, 227, 200, 201, 202, 0, 280, 281, 282, 283, 284]), (14, [285, 257, 286, 259, 0, 260, 0, 287, 288, 289, 286, 264, 265, 259, 0, 266]), (9, [252, 0, 0, 253, 252, 54, 252, 252, 252, 0, 56, 290, 304, 224, 256, 57]), (14, [55, 173, 258, 175, 0, 176, 0, 177, 178, 179, 258, 305, 292, 175, 0, 181]), (4, [0, 182, 183, 269, 0, 0, 270, 186, 187, 188, 189, 293, 303, 225, 276, 194]), (2, [195, 196, 0, 0, 278, 198, 227, 200, 201, 202, 0, 294, 295, 205, 283, 207]), (14, [296, 173, 286, 175, 0, 176, 0, 297, 298, 299, 286, 305, 292, 175, 0, 181]), (9, [252, 0, 0, 253, 252, 59, 252, 252, 252, 0, 61, 219, 304, 255, 256, 62]), (14, [60, 173, 258, 175, 0, 176, 0, 177, 178, 179, 258, 301, 292, 175, 0, 181]), (4, [0, 182, 183, 269, 0, 0, 270, 186, 187, 188, 189, 302, 303, 275, 276, 194]), (2, [195, 196, 0, 0, 278, 198, 227, 200, 201, 202, 0, 294, 295, 205, 283, 207]), (14, [296, 173, 286, 175, 0, 176, 0, 297, 298, 299, 286, 301, 292, 175, 0, 181]), (3, [306, 307, 308, 0, 309, 310, 0, 311, 312, 313, 308, 308, 314, 315, 0, 316])]
private def br_2 : List (Nat × List Nat) := [(14, [317, 318, 319, 319, 0, 320, 0, 321, 322, 323, 319, 319, 319, 319, 0, 324]), (15, [135, 136, 137, 66, 0, 0, 139, 140, 141, 142, 143, 144, 145, 68, 105, 0]), (12, [325, 326, 327, 0, 328, 138, 0, 329, 330, 331, 327, 327, 0, 327, 332, 67]), (1, [333, 0, 0, 334, 333, 335, 333, 336, 337, 338, 339, 340, 341, 0, 342, 335]), (9, [224, 0, 0, 224, 224, 69, 71, 224, 224, 0, 75, 96, 223, 224, 224, 104]), (14, [70, 173, 174, 175, 0, 176, 0, 177, 178, 179, 174, 174, 343, 175, 0, 181]), (4, [0, 182, 183, 225, 0, 0, 185, 186, 187, 188, 189, 190, 344, 225, 225, 194]), (14, [72, 345, 346, 175, 0, 176, 0, 73, 74, 347, 346, 346, 343, 175, 0, 181]), (4, [0, 348, 349, 225, 0, 0, 350, 351, 352, 353, 354, 355, 356, 225, 225, 357]), (0, [0, 0, 358, 359, 360, 361, 360, 0, 362, 363, 364, 365, 366, 359, 359, 367]), (7, [368, 0, 369, 370, 368, 371, 368, 0, 0, 372, 373, 374, 375, 370, 370, 376]), (6, [147, 148, 149, 76, 0, 77, 0, 151, 152, 153, 154, 155, 156, 87, 95, 0]), (2, [377, 378, 0, 0, 379, 380, 227, 381, 382, 383, 0, 384, 385, 386, 387, 388]), (4, [0, 389, 390, 192, 0, 0, 78, 79, 80, 391, 81, 84, 392, 192, 192, 393]), (14, [350, 394, 395, 395, 0, 185, 0, 396, 397, 398, 395, 395, 395, 395, 0, 270]), (0, [0, 0, 399, 400, 400, 401, 401, 0, 402, 403, 404, 405, 406, 400, 400, 407]), (7, [408, 0, 409, 410, 410, 408, 408, 0, 0, 411, 412, 413, 414, 410, 410, 415]), (2, [416, 196, 0, 0, 82, 198, 417, 418, 419, 420, 0, 421, 422, 205, 83, 207]), (14, [423, 424, 425, 426, 0, 427, 0, 428, 429, 430, 431, 432, 433, 426, 0, 434]), (3, [435, 436, 437, 0, 438, 439, 0, 440, 441, 442, 443, 444, 445, 446, 0, 447]), (14, [355, 448, 449, 449, 0, 190, 0, 450, 451, 452, 449, 85, 453, 449, 0, 302]), (2, [454, 455, 0, 0, 432, 456, 432, 457, 458, 459, 0, 460, 461, 462, 86, 463]), (3, [464, 465, 466, 0, 467, 468, 0, 469, 470, 471, 466, 444, 472, 466, 0, 473]), (14, [88, 173, 425, 175, 0, 176, 0, 89, 90, 347, 91, 93, 343, 175, 0, 181]), (4, [0, 474, 349, 225, 0, 0, 350, 186, 187, 188, 354, 355, 356, 225, 225, 357]), (0, [0, 0, 358, 359, 360, 361, 360, 0, 475, 476, 364, 365, 366, 359, 359, 367]), (7, [368, 0, 369, 370, 368, 371, 368, 0, 0, 477, 373, 374, 375, 370, 370, 376]), (2, [431, 431, 0, 0, 431, 478, 431, 479, 480, 481, 0, 482, 483, 205, 92, 484]), (3, [435, 436, 437, 0, 485, 439, 0, 440, 441, 442, 443, 444, 445, 446, 0, 447]), (2, [432, 432, 0, 0, 432, 486, 432, 487, 488, 489, 0, 384, 385, 205, 94, 490]), (3, [435, 436, 437, 0, 485, 439, 0, 440, 441, 442, 443, 444, 445, 446, 0, 447]), (3, [491, 492, 493, 0, 494, 495, 0, 496, 497, 498, 493, 493, 493, 493, 0, 499])]
private def br_3 : List (Nat × List Nat) := [(14, [97, 173, 500, 175, 0, 176, 0, 98, 99, 347, 500, 100, 343, 175, 0, 181]), (4, [0, 474, 349, 225, 0, 0, 350, 186, 187, 501, 354, 355, 356, 225, 225, 357]), (0, [0, 0, 358, 359, 360, 361, 360, 0, 475, 502, 364, 365, 366, 359, 359, 367]), (7, [368, 0, 369, 370, 368, 371, 368, 0, 0, 503, 373, 374, 375, 370, 370, 376]), (1, [504, 0, 0, 101, 504, 505, 504, 506, 507, 508, 339, 340, 341, 0, 103, 509]), (10, [510, 510, 511, 0, 510, 512, 510, 513, 514, 515, 0, 0, 102, 511, 516, 517]), (11, [518, 519, 520, 291, 521, 522, 0, 523, 524, 525, 520, 0, 0, 520, 526, 527]), (3, [528, 307, 529, 0, 530, 531, 0, 532, 533, 534, 529, 529, 529, 529, 0, 535]), (14, [296, 173, 286, 175, 0, 176, 0, 297, 298, 299, 286, 286, 343, 175, 0, 181]), (3, [306, 307, 308, 0, 309, 310, 0, 311, 312, 313, 308, 308, 536, 315, 0, 316]), (3, [537, 307, 538, 0, 539, 540, 0, 541, 542, 313, 538, 538, 536, 315, 0, 543])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(35940, 25499), (32864, 32671), (36324, 24603), (36196, 24731), (36452, 24731), (35936, 25503), (34912, 26527), (36960, 26527), (120, 16263), (120, 15366), (120, 15364), (32872, 16279), (120, 16262), (120, 16134), (120, 15878), (32872, 32663), (120, 9091), (477, 8194), (32872, 9107), (477, 8226), (120, 9090), (120, 8962), (477, 8706), (477, 15394), (477, 14370), (477, 12322), (32872, 25491), (477, 40994), (35911, 24632), (35910, 24632), (35908, 25531), (32840, 16295)]
private def lf_1 : List (Nat × Nat) := [(32832, 32703), (36038, 24632), (36164, 24763), (36422, 24632), (35904, 25535), (34880, 26559), (36928, 26559), (49216, 16295), (3143, 24632), (3142, 24632), (3140, 25531), (72, 16295), (3270, 24632), (3396, 24763), (3654, 24632), (3136, 25535), (2112, 26559), (4160, 26559), (16448, 16295), (120, 12167), (120, 11270), (120, 11268), (104, 12183), (120, 12166), (120, 12038), (120, 11782), (104, 28567), (120, 44036), (977, 15398), (985, 15398), (3174, 29593), (3174, 25497)]
private def lf_2 : List (Nat × Nat) := [(17361, 15398), (33745, 15398), (3541, 24586), (1009, 31756), (3159, 24584), (3159, 24616), (3159, 25512), (3159, 25384), (3159, 25128), (3159, 28712), (3159, 57384), (3158, 25513), (3156, 25515), (88, 16295), (80, 32687), (3540, 24587), (3412, 24715), (3668, 24715), (3152, 25519), (2128, 26543), (4176, 28591), (3175, 24600), (16464, 16295), (32848, 32687), (120, 9095), (2009, 8198), (104, 9111), (2009, 8230), (102, 32665), (120, 9094), (120, 8966), (120, 8710)]
private def lf_3 : List (Nat × Nat) := [(2009, 14374), (2009, 12326), (2009, 8196), (104, 25495), (2009, 40998), (120, 10119), (3025, 9222), (3025, 9220), (104, 10135), (3025, 9254), (1126, 31641), (120, 10118), (120, 9990), (120, 9734), (3025, 13350), (104, 26519), (3025, 42022), (5073, 11302), (32872, 12183), (32872, 28567), (35942, 29593), (35942, 25497), (35943, 24600), (32872, 9111), (32870, 32665), (32872, 25495), (32872, 10135), (33894, 31641), (32872, 26519), (477, 48162), (477, 47138), (477, 45090)]
private def lf_4 : List (Nat × Nat) := [(120, 49031), (120, 48134), (120, 48132), (120, 49030), (120, 48902), (120, 48646), (72, 49079), (104, 49047), (16448, 49079), (32840, 12215), (32840, 12199), (32840, 28599), (120, 9222), (120, 9220), (32840, 10167), (32840, 10151), (32840, 26551), (977, 48166), (985, 48166), (33894, 29593), (33894, 25497), (17361, 48166), (1493, 24586), (1009, 64524), (1111, 24584), (1111, 24616), (1111, 25512), (1111, 25384), (1111, 25128), (1111, 63528), (1111, 61480), (1111, 57384)]
private def lf_5 : List (Nat × Nat) := [(1110, 25513), (1108, 25515), (88, 49063), (80, 65455), (1492, 24587), (1364, 24715), (1620, 24715), (1104, 25519), (33895, 24600), (16464, 49063), (2001, 8198), (32840, 9143), (2001, 8230), (2001, 47142), (2001, 45094), (2001, 8196), (32840, 25527), (2001, 40998), (1142, 58249), (33745, 31756), (1111, 58280), (1111, 58152), (1111, 57896), (3025, 46118), (5207, 26632), (3159, 61480), (2128, 63407), (2009, 47142), (2009, 45094), (3190, 58249), (3159, 58280), (3159, 58152)]
private def lf_6 : List (Nat × Nat) := [(3159, 57896), (5073, 42022), (33879, 30728), (2128, 59311), (4176, 61359), (5073, 44070), (5207, 59432), (49216, 16271), (3541, 8202), (49216, 15372), (49216, 16319), (3159, 8232), (49216, 16270), (49216, 16142), (3541, 8714), (3159, 45096), (3159, 8200), (3159, 41000), (112, 32655), (112, 31758), (112, 31756), (3541, 24618), (112, 32654), (112, 32526), (112, 32270), (3541, 57386), (32840, 16263), (32840, 15366), (32840, 15364), (32840, 16311), (32840, 16262), (32840, 16134)]
private def lf_7 : List (Nat × Nat) := [(32840, 15878), (32840, 32695), (83, 48164), (91, 48164), (32866, 32669), (211, 48164), (851, 48164), (595, 48164), (35938, 25501), (34914, 26525), (36962, 26525), (16467, 48164), (3159, 28680), (4176, 26543), (977, 31758), (977, 31756), (3541, 25098), (33761, 31774), (3156, 25483), (80, 32655), (976, 31759), (848, 31887), (592, 32143), (3152, 25487), (2128, 26511), (4176, 26511), (32848, 32655), (3157, 25482), (35942, 24601), (81, 32654), (113, 32654), (849, 31886)]
private def lf_8 : List (Nat × Nat) := [(593, 32142), (3153, 25486), (2129, 26510), (4177, 26510), (32849, 32654), (209, 32526), (3285, 25354), (35942, 24729), (241, 32526), (721, 32012), (3281, 25358), (2257, 26382), (4305, 26382), (32977, 32526), (72, 9095), (72, 8198), (72, 9143), (72, 9127), (72, 9094), (72, 8966), (72, 8710), (34918, 26521), (36966, 26521), (72, 8196), (72, 25527), (72, 41911), (3557, 24602), (4065, 24604), (3557, 25114), (3175, 28696), (3175, 57368), (80, 31758)]
private def lf_9 : List (Nat × Nat) := [(80, 31756), (80, 32654), (80, 32526), (80, 32270), (3173, 25498), (3174, 24601), (97, 32670), (3429, 24730), (3685, 24730), (3169, 25502), (2145, 26526), (4193, 26526), (32865, 32670), (225, 32542), (3301, 25370), (3174, 24729), (3809, 24860), (3297, 25374), (2273, 26398), (4321, 26398), (32993, 32542), (1112, 9095), (103, 31768), (1112, 9094), (1112, 8966), (1112, 8710), (2151, 25624), (4199, 25624), (118, 32649), (469, 24586), (4049, 24588), (87, 24584)]
private def lf_10 : List (Nat × Nat) := [(87, 24616), (87, 32648), (87, 32520), (87, 32264), (87, 31752), (87, 30728), (87, 28680), (87, 57384), (16502, 16265), (16853, 8202), (4049, 8204), (16487, 15384), (16471, 8232), (16471, 16264), (16471, 16136), (16471, 15880), (16471, 15368), (16471, 14344), (16471, 12296), (16471, 8200), (16471, 41000), (2128, 25614), (2128, 25612), (2128, 26510), (2128, 26382), (2128, 26126), (2128, 29708), (2128, 9095), (2128, 8198), (2128, 9127), (2128, 9094), (2128, 8966)]
private def lf_11 : List (Nat × Nat) := [(2128, 8710), (2150, 26521), (4198, 26521), (2128, 8196), (2128, 41895), (2128, 10127), (2128, 9230), (2128, 9228), (16487, 14360), (2128, 10159), (2128, 10126), (2128, 9998), (2128, 9742), (2128, 13324), (2128, 42927), (36325, 24602), (3413, 24714), (3669, 24714), (3793, 24844), (119, 31752), (215, 31752), (343, 31752), (599, 31752), (2135, 25608), (4183, 25608), (32855, 31752), (49254, 16281), (119, 30728), (215, 30728), (343, 30728), (599, 30728), (32855, 30728)]
private def lf_12 : List (Nat × Nat) := [(16448, 16271), (16448, 15374), (16448, 15372), (16448, 16319), (16448, 16303), (16448, 16270), (16448, 16142), (16448, 15886), (16448, 49087), (3025, 25612), (2640, 25999), (2641, 25998), (2769, 25868), (83, 31756), (115, 31756), (211, 31756), (851, 31756), (595, 31756), (32851, 31756), (1111, 30728), (91, 9220), (91, 9252), (91, 10116), (91, 9988), (91, 9732), (32874, 26517), (91, 42020), (122, 12165), (5589, 26634), (91, 11268), (32874, 12181), (91, 11300)]
private def lf_13 : List (Nat × Nat) := [(91, 12164), (91, 12036), (91, 11780), (91, 27652), (91, 44068), (16498, 16269), (16467, 15372), (49250, 16285), (16467, 15404), (16467, 16268), (16467, 16140), (16467, 15884), (16467, 48172), (3159, 12296), (16496, 16271), (16496, 15372), (49248, 16287), (3541, 8234), (16496, 16270), (16496, 16142), (3541, 41002)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 107 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 107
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

private def g_s1 : Graph := extend g_0 5 3

private def g_s2 : Graph := extend g_s1 12 5

private def g_s3 : Graph := extend g_s2 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 15 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35911) (b := 24632) sub' (by decide)
  · exact good_sound (a := 35910) (b := 24632) sub' (by decide)
  · exact good_sound (a := 35908) (b := 25531) sub' (by decide)
  · exact good_sound (a := 32840) (b := 16295) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32832) (b := 32703) sub' (by decide)
  · exact good_sound (a := 36038) (b := 24632) sub' (by decide)
  · exact good_sound (a := 36164) (b := 24763) sub' (by decide)
  · exact good_sound (a := 36422) (b := 24632) sub' (by decide)
  · exact good_sound (a := 35904) (b := 25535) sub' (by decide)
  · exact good_sound (a := 34880) (b := 26559) sub' (by decide)
  · exact good_sound (a := 36928) (b := 26559) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 49216) (b := 16295) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 9091) sub' (by decide)
  · exact good_sound (a := 477) (b := 8194) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32872) (b := 9107) sub' (by decide)
  · exact good_sound (a := 477) (b := 8226) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 120) (b := 9090) sub' (by decide)
  · exact good_sound (a := 120) (b := 8962) sub' (by decide)
  · exact good_sound (a := 477) (b := 8706) sub' (by decide)
  · exact good_sound (a := 477) (b := 15394) sub' (by decide)
  · exact good_sound (a := 477) (b := 14370) sub' (by decide)
  · exact good_sound (a := 477) (b := 12322) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32872) (b := 25491) sub' (by decide)
  · exact good_sound (a := 477) (b := 40994) sub' (by decide)

private def g_s4 : Graph := extend g_s1 12 15

private def g_s5 : Graph := extend g_s4 13 6

private def g_s6 : Graph := extend g_s5 15 3

private def g_s7 : Graph := extend g_s6 6 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 31 (extend g_s7 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 47 (extend g_s7 11 15) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 12167) sub' (by decide)
  · exact good_sound (a := 120) (b := 11270) sub' (by decide)
  · exact good_sound (a := 120) (b := 11268) sub' (by decide)
  · exact sound deg 5 31 _ sub' cert_1
  · exact good_sound (a := 32840) (b := 12215) sub' (by decide)
  · exact good_sound (a := 32840) (b := 12199) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 120) (b := 12166) sub' (by decide)
  · exact good_sound (a := 120) (b := 12038) sub' (by decide)
  · exact good_sound (a := 120) (b := 11782) sub' (by decide)
  · exact good_sound (a := 120) (b := 11268) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 120) (b := 11268) sub' (by decide)
  · exact good_sound (a := 32840) (b := 28599) sub' (by decide)
  · exact sound deg 5 47 _ sub' cert_2

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3143) (b := 24632) sub' (by decide)
  · exact good_sound (a := 3142) (b := 24632) sub' (by decide)
  · exact good_sound (a := 3140) (b := 25531) sub' (by decide)
  · exact good_sound (a := 72) (b := 49079) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 104) (b := 49047) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3270) (b := 24632) sub' (by decide)
  · exact good_sound (a := 3396) (b := 24763) sub' (by decide)
  · exact good_sound (a := 3654) (b := 24632) sub' (by decide)
  · exact good_sound (a := 3136) (b := 25535) sub' (by decide)
  · exact good_sound (a := 2112) (b := 26559) sub' (by decide)
  · exact good_sound (a := 4160) (b := 26559) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 16448) (b := 49079) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 63 (extend g_s5 15 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 49031) sub' (by decide)
  · exact good_sound (a := 120) (b := 48134) sub' (by decide)
  · exact good_sound (a := 120) (b := 48132) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32832) (b := 32703) sub' (by decide)
  · exact good_sound (a := 120) (b := 49030) sub' (by decide)
  · exact good_sound (a := 120) (b := 48902) sub' (by decide)
  · exact good_sound (a := 120) (b := 48646) sub' (by decide)
  · exact good_sound (a := 120) (b := 48132) sub' (by decide)
  · exact good_sound (a := 120) (b := 48132) sub' (by decide)
  · exact good_sound (a := 120) (b := 48132) sub' (by decide)
  · exact good_sound (a := 120) (b := 48132) sub' (by decide)
  · exact sound deg 2 63 _ sub' cert_3
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 9091) sub' (by decide)
  · exact good_sound (a := 477) (b := 8194) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32872) (b := 9107) sub' (by decide)
  · exact good_sound (a := 477) (b := 8226) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 120) (b := 9090) sub' (by decide)
  · exact good_sound (a := 120) (b := 8962) sub' (by decide)
  · exact good_sound (a := 477) (b := 8706) sub' (by decide)
  · exact good_sound (a := 477) (b := 48162) sub' (by decide)
  · exact good_sound (a := 477) (b := 47138) sub' (by decide)
  · exact good_sound (a := 477) (b := 45090) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32872) (b := 25491) sub' (by decide)
  · exact good_sound (a := 477) (b := 40994) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 16263) sub' (by decide)
  · exact good_sound (a := 120) (b := 15366) sub' (by decide)
  · exact good_sound (a := 120) (b := 15364) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 32872) (b := 16279) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 120) (b := 16262) sub' (by decide)
  · exact good_sound (a := 120) (b := 16134) sub' (by decide)
  · exact good_sound (a := 120) (b := 15878) sub' (by decide)
  · exact good_sound (a := 120) (b := 15364) sub' (by decide)
  · exact good_sound (a := 120) (b := 15364) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 120) (b := 15364) sub' (by decide)
  · exact good_sound (a := 32872) (b := 32663) sub' (by decide)
  · exact node_4 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 64 (extend g_0 5 4) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 5 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 66 (extend g_s8 15 3) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 15 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 69 (extend g_s9 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 71 (extend g_s9 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 75 (extend g_s9 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 96 (extend g_s9 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 104 (extend g_s9 9 15) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35942) (b := 25497) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35942) (b := 25497) sub' (by decide)
  · exact good_sound (a := 35942) (b := 25497) sub' (by decide)
  · exact sound deg 3 69 _ sub' cert_6
  · exact sound deg 3 71 _ sub' cert_7
  · exact good_sound (a := 35942) (b := 25497) sub' (by decide)
  · exact good_sound (a := 35942) (b := 25497) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 75 _ sub' cert_8
  · exact sound deg 5 96 _ sub' cert_9
  · exact good_sound (a := 35942) (b := 29593) sub' (by decide)
  · exact good_sound (a := 35942) (b := 25497) sub' (by decide)
  · exact good_sound (a := 35942) (b := 25497) sub' (by decide)
  · exact sound deg 2 104 _ sub' cert_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 105 (extend g_s8 15 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35911) (b := 24632) sub' (by decide)
  · exact good_sound (a := 35910) (b := 24632) sub' (by decide)
  · exact good_sound (a := 35908) (b := 25531) sub' (by decide)
  · exact sound deg 3 66 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32832) (b := 32703) sub' (by decide)
  · exact good_sound (a := 36038) (b := 24632) sub' (by decide)
  · exact good_sound (a := 36164) (b := 24763) sub' (by decide)
  · exact good_sound (a := 36422) (b := 24632) sub' (by decide)
  · exact good_sound (a := 35904) (b := 25535) sub' (by decide)
  · exact good_sound (a := 34880) (b := 26559) sub' (by decide)
  · exact good_sound (a := 36928) (b := 26559) sub' (by decide)
  · exact node_9 deg sub'
  · exact sound deg 2 105 _ sub' cert_11
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 106 (extend g_0 5 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35940) (b := 25499) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 2 64 _ sub' cert_4
  · exact absurd rfl hne
  · exact good_sound (a := 32864) (b := 32671) sub' (by decide)
  · exact good_sound (a := 36324) (b := 24603) sub' (by decide)
  · exact good_sound (a := 36196) (b := 24731) sub' (by decide)
  · exact good_sound (a := 36452) (b := 24731) sub' (by decide)
  · exact good_sound (a := 35936) (b := 25503) sub' (by decide)
  · exact good_sound (a := 34912) (b := 26527) sub' (by decide)
  · exact good_sound (a := 36960) (b := 26527) sub' (by decide)
  · exact node_8 deg sub'
  · exact sound deg 2 106 _ sub' cert_12
  · exact good_sound (a := 32864) (b := 32671) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30178

theorem PEqualNP.Outside.L_lib_30178 : let N : List (List ℕ) := [[1, 7], [2, 13], [3, 10], [6, 14], [0, 5], [0, 1], [4, 15], [1, 8], [2, 9], [1, 2], [3, 11], [6, 12], [3, 6], [2, 3], [4, 6], [4, 5]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30178.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
