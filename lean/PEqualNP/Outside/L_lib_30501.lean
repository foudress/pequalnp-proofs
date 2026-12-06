import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30501

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 11], [3, 13], [4, 15], [5, 6], [6, 7], [7, 8], [8, 16], [0, 18], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5], [8, 17], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 10 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [89, 1, 90, 2, 0, 0, 0, 91, 33, 92, 90, 34, 54, 90, 90, 71, 93, 94, 88]), (18, [0, 0, 95, 96, 95, 97, 97, 97, 97, 98, 95, 99, 100, 95, 95, 101, 102, 103, 0]), (18, [0, 0, 95, 3, 95, 97, 97, 97, 97, 98, 95, 10, 14, 95, 95, 101, 102, 103, 0]), (6, [104, 105, 106, 4, 106, 107, 0, 0, 0, 108, 106, 105, 105, 106, 106, 109, 110, 111, 9]), (12, [112, 113, 0, 0, 5, 114, 114, 115, 116, 117, 113, 113, 0, 7, 8, 118, 119, 120, 121]), (9, [122, 0, 123, 124, 6, 122, 122, 122, 122, 0, 0, 125, 126, 127, 128, 129, 130, 131, 132]), (15, [133, 134, 135, 135, 0, 0, 136, 137, 138, 139, 135, 134, 134, 135, 135, 0, 140, 141, 142]), (14, [143, 144, 144, 0, 0, 145, 145, 146, 147, 148, 144, 144, 144, 144, 0, 149, 150, 151, 152]), (14, [143, 144, 144, 0, 0, 153, 153, 146, 147, 148, 144, 144, 144, 144, 0, 154, 150, 151, 152]), (8, [0, 155, 156, 157, 156, 158, 158, 159, 0, 160, 156, 161, 162, 156, 156, 163, 164, 165, 0]), (1, [166, 0, 0, 167, 11, 166, 166, 166, 166, 168, 169, 0, 170, 12, 13, 171, 172, 173, 174]), (14, [175, 176, 177, 0, 0, 178, 178, 178, 178, 179, 177, 180, 181, 177, 0, 182, 183, 184, 185]), (2, [186, 187, 0, 0, 188, 189, 189, 189, 189, 190, 191, 192, 193, 0, 194, 195, 196, 197, 198]), (13, [199, 200, 201, 0, 202, 203, 203, 203, 203, 204, 201, 205, 206, 0, 0, 207, 208, 209, 210]), (6, [104, 211, 106, 15, 106, 107, 0, 0, 0, 108, 106, 211, 19, 106, 106, 109, 110, 111, 32]), (11, [212, 213, 0, 214, 16, 215, 215, 216, 217, 218, 213, 0, 0, 17, 18, 219, 220, 221, 222]), (14, [143, 144, 144, 0, 0, 223, 223, 146, 147, 148, 144, 144, 144, 144, 0, 224, 150, 151, 152]), (2, [225, 226, 0, 0, 227, 228, 228, 229, 230, 231, 226, 226, 226, 0, 232, 233, 234, 235, 236]), (13, [237, 238, 238, 0, 239, 240, 240, 241, 242, 243, 238, 238, 238, 0, 0, 244, 245, 246, 247]), (8, [0, 20, 156, 248, 156, 158, 158, 159, 0, 160, 156, 24, 28, 156, 156, 163, 164, 165, 0]), (11, [215, 215, 0, 249, 21, 215, 215, 215, 215, 250, 251, 0, 0, 22, 23, 219, 252, 253, 254]), (14, [255, 256, 257, 0, 0, 223, 223, 223, 223, 258, 257, 256, 259, 257, 0, 224, 260, 261, 262]), (2, [263, 264, 0, 0, 265, 228, 228, 228, 228, 190, 191, 264, 266, 0, 267, 233, 268, 269, 270]), (13, [271, 272, 201, 0, 273, 240, 240, 240, 240, 204, 201, 272, 274, 0, 0, 244, 275, 276, 277]), (1, [166, 0, 0, 278, 25, 166, 166, 166, 166, 168, 279, 0, 280, 26, 27, 171, 172, 173, 174]), (12, [114, 114, 0, 0, 281, 282, 282, 114, 114, 283, 281, 114, 0, 284, 285, 118, 286, 287, 288]), (2, [289, 290, 0, 0, 291, 292, 292, 292, 292, 190, 191, 192, 193, 0, 293, 294, 295, 296, 297]), (12, [114, 114, 0, 0, 285, 282, 282, 114, 114, 283, 285, 114, 0, 284, 285, 118, 286, 287, 288]), (11, [215, 215, 0, 249, 29, 215, 215, 215, 215, 250, 298, 0, 0, 30, 31, 219, 252, 253, 254]), (14, [299, 300, 257, 0, 0, 301, 301, 301, 301, 258, 257, 300, 259, 257, 0, 302, 303, 304, 262]), (2, [305, 306, 0, 0, 265, 307, 307, 307, 307, 190, 191, 306, 266, 0, 267, 308, 309, 310, 270]), (13, [311, 312, 201, 0, 273, 313, 313, 313, 313, 204, 201, 312, 274, 0, 0, 314, 315, 316, 277])]
private def br_1 : List (Nat × List Nat) := [(8, [0, 155, 156, 157, 156, 158, 158, 159, 0, 160, 156, 161, 162, 156, 156, 163, 164, 165, 0]), (6, [104, 317, 106, 318, 106, 319, 0, 0, 0, 108, 106, 320, 321, 106, 106, 322, 110, 111, 323]), (18, [0, 0, 95, 96, 95, 97, 97, 97, 97, 98, 95, 35, 100, 95, 95, 101, 102, 103, 0]), (6, [104, 324, 106, 325, 106, 107, 0, 0, 0, 108, 106, 36, 326, 106, 106, 109, 110, 111, 53]), (1, [327, 0, 0, 328, 37, 327, 327, 327, 327, 329, 169, 0, 330, 39, 42, 331, 332, 333, 334]), (9, [122, 0, 335, 336, 38, 122, 122, 122, 122, 0, 0, 337, 338, 339, 340, 129, 130, 131, 132]), (15, [341, 134, 342, 342, 0, 0, 343, 344, 345, 346, 342, 347, 348, 342, 342, 0, 349, 350, 351]), (2, [186, 187, 0, 0, 352, 40, 353, 354, 355, 190, 191, 192, 193, 0, 356, 41, 196, 197, 198]), (15, [357, 358, 359, 359, 0, 0, 360, 361, 362, 363, 359, 364, 365, 358, 358, 0, 366, 367, 368]), (3, [369, 369, 370, 0, 0, 369, 369, 369, 369, 371, 370, 372, 373, 369, 374, 0, 375, 376, 377]), (8, [0, 43, 156, 378, 156, 158, 158, 159, 0, 160, 156, 48, 379, 156, 156, 163, 164, 165, 0]), (9, [122, 0, 380, 336, 44, 122, 122, 122, 122, 0, 0, 381, 338, 382, 45, 129, 130, 131, 132]), (14, [383, 383, 384, 0, 0, 383, 383, 383, 383, 385, 384, 386, 386, 384, 0, 387, 388, 389, 390]), (15, [391, 392, 393, 393, 0, 0, 394, 395, 396, 397, 393, 398, 399, 393, 46, 0, 400, 401, 402]), (13, [271, 403, 201, 0, 404, 405, 405, 405, 405, 204, 201, 205, 206, 0, 0, 47, 275, 276, 210]), (3, [406, 406, 407, 0, 0, 406, 406, 406, 406, 408, 407, 409, 410, 407, 406, 0, 411, 412, 413]), (9, [122, 0, 380, 336, 49, 122, 122, 122, 122, 0, 0, 381, 338, 382, 50, 129, 130, 131, 132]), (14, [383, 383, 384, 0, 0, 383, 383, 383, 383, 385, 384, 386, 386, 384, 0, 387, 388, 389, 390]), (15, [414, 392, 393, 393, 0, 0, 394, 415, 396, 397, 393, 398, 399, 393, 51, 0, 416, 417, 402]), (13, [418, 403, 201, 0, 404, 419, 419, 419, 419, 204, 201, 205, 206, 0, 0, 52, 420, 421, 210]), (3, [406, 406, 407, 0, 0, 406, 406, 406, 406, 408, 407, 409, 410, 407, 406, 0, 411, 412, 413]), (8, [0, 155, 156, 378, 156, 158, 158, 159, 0, 160, 156, 161, 379, 156, 156, 163, 164, 165, 0]), (18, [0, 0, 95, 96, 95, 97, 97, 97, 97, 98, 95, 55, 59, 95, 95, 101, 102, 103, 0]), (1, [422, 0, 0, 423, 56, 422, 422, 422, 422, 424, 169, 0, 170, 57, 58, 425, 426, 427, 428]), (14, [175, 176, 177, 0, 0, 429, 429, 429, 429, 179, 177, 180, 181, 177, 0, 430, 183, 184, 185]), (2, [186, 187, 0, 0, 431, 432, 432, 432, 432, 190, 191, 192, 193, 0, 433, 434, 196, 197, 198]), (13, [199, 200, 201, 0, 435, 436, 436, 436, 436, 204, 201, 205, 206, 0, 0, 437, 208, 209, 210]), (6, [104, 211, 106, 325, 106, 107, 0, 0, 0, 108, 106, 211, 60, 106, 106, 109, 110, 111, 70]), (11, [438, 438, 0, 439, 61, 438, 438, 438, 438, 440, 251, 0, 0, 63, 67, 441, 442, 443, 444]), (9, [122, 0, 445, 336, 62, 122, 122, 122, 122, 0, 0, 125, 446, 447, 448, 129, 130, 131, 132]), (15, [449, 134, 450, 450, 0, 0, 451, 452, 453, 454, 450, 134, 455, 450, 450, 0, 456, 457, 458]), (14, [459, 459, 384, 0, 0, 459, 459, 459, 459, 385, 384, 459, 64, 384, 0, 460, 461, 462, 463])]
private def br_2 : List (Nat × List Nat) := [(2, [186, 264, 0, 0, 464, 65, 465, 354, 466, 190, 191, 264, 266, 0, 467, 66, 196, 197, 270]), (15, [468, 469, 470, 470, 0, 0, 471, 472, 473, 474, 470, 469, 475, 469, 469, 0, 476, 477, 478]), (3, [479, 479, 480, 0, 0, 479, 479, 479, 479, 481, 480, 479, 482, 479, 483, 0, 484, 485, 486]), (14, [487, 487, 384, 0, 0, 487, 487, 487, 487, 385, 384, 487, 68, 384, 0, 488, 489, 490, 491]), (9, [122, 0, 492, 493, 386, 122, 122, 122, 122, 0, 0, 125, 494, 495, 69, 129, 130, 131, 132]), (12, [496, 497, 0, 0, 498, 496, 499, 496, 500, 496, 497, 497, 0, 501, 496, 502, 496, 496, 503]), (8, [0, 155, 156, 378, 156, 158, 158, 159, 0, 160, 156, 161, 162, 156, 156, 163, 164, 165, 0]), (3, [504, 504, 72, 0, 0, 504, 504, 504, 504, 505, 74, 504, 504, 75, 80, 0, 506, 507, 508]), (9, [122, 0, 73, 124, 509, 122, 122, 122, 122, 0, 0, 125, 126, 510, 511, 512, 130, 131, 132]), (12, [114, 114, 0, 0, 513, 114, 114, 114, 114, 283, 514, 114, 0, 515, 516, 517, 286, 287, 288]), (9, [122, 0, 518, 124, 509, 122, 122, 122, 122, 0, 0, 125, 126, 510, 511, 512, 130, 131, 132]), (9, [122, 0, 76, 124, 509, 122, 122, 122, 122, 0, 0, 125, 126, 77, 511, 512, 130, 131, 132]), (12, [114, 114, 0, 0, 513, 114, 114, 114, 114, 283, 519, 114, 0, 520, 516, 517, 286, 287, 288]), (2, [186, 521, 0, 0, 522, 78, 523, 354, 524, 190, 191, 521, 521, 0, 525, 522, 196, 197, 526]), (12, [114, 114, 0, 0, 513, 114, 114, 114, 114, 283, 527, 114, 0, 79, 516, 517, 286, 287, 288]), (14, [145, 145, 384, 0, 0, 145, 145, 145, 145, 385, 384, 145, 145, 384, 0, 528, 529, 530, 531]), (9, [122, 0, 81, 124, 509, 122, 122, 122, 122, 0, 0, 125, 126, 82, 85, 512, 130, 131, 132]), (12, [114, 114, 0, 0, 513, 114, 114, 114, 114, 283, 519, 114, 0, 520, 532, 517, 286, 287, 288]), (2, [186, 533, 0, 0, 534, 83, 535, 354, 536, 190, 191, 533, 533, 0, 537, 534, 196, 197, 538]), (12, [114, 114, 0, 0, 513, 114, 114, 114, 114, 283, 539, 114, 0, 84, 540, 517, 286, 287, 288]), (13, [541, 541, 201, 0, 542, 541, 541, 541, 541, 204, 201, 541, 541, 0, 0, 542, 543, 544, 545]), (13, [199, 546, 201, 0, 542, 86, 547, 548, 549, 204, 201, 546, 546, 0, 0, 542, 208, 209, 550]), (12, [114, 114, 0, 0, 513, 114, 114, 114, 114, 283, 551, 114, 0, 541, 87, 517, 286, 287, 288]), (14, [153, 153, 384, 0, 0, 153, 153, 153, 153, 385, 384, 153, 153, 384, 0, 552, 553, 554, 555]), (8, [0, 556, 156, 557, 156, 558, 558, 559, 0, 160, 156, 560, 561, 156, 156, 562, 563, 564, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(301546, 26133), (39403, 25620), (301418, 222869), (39403, 26132), (301546, 222741), (301546, 157205), (235691, 288084), (295400, 31766), (262624, 64542), (235691, 288596), (301544, 25622), (299496, 27670), (295392, 31774), (328160, 64542), (393696, 64542), (301482, 26197), (295336, 31830), (39339, 25684), (96, 64542), (39339, 26196), (32864, 31774), (301482, 222805), (301482, 157269), (120, 7683), (120, 7170), (6627, 58396), (120, 466819), (120, 270083), (120, 7682), (39395, 25628), (120, 466691), (120, 401155)]
private def lf_1 : List (Nat × Nat) := [(120, 269827), (993, 64542), (230061, 269650), (230057, 294230), (236201, 288086), (234153, 290134), (238249, 269650), (246441, 269650), (33761, 31774), (66529, 64542), (132065, 64542), (263137, 64542), (268786, 58893), (1009, 64526), (6643, 58380), (6579, 58444), (268658, 255629), (202995, 320780), (6643, 58892), (268786, 255501), (268786, 189965), (6643, 320524), (120, 32263), (120, 31750), (31203, 33820), (120, 491399), (120, 294663), (120, 32262), (63971, 1052), (120, 491271), (120, 425735), (120, 294407)]
private def lf_2 : List (Nat × Nat) := [(23011, 42012), (55779, 9244), (39338, 288341), (235691, 25940), (33192, 294487), (352, 64542), (480, 64542), (235691, 26452), (39336, 288343), (37288, 290391), (33248, 31774), (66016, 64542), (131552, 64542), (483, 58396), (229547, 294228), (995, 58396), (264700, 1026), (233643, 290132), (33251, 25628), (66019, 58396), (131555, 58396), (262627, 58396), (262642, 26117), (268792, 25606), (499, 25604), (289252, 33818), (499, 26116), (499, 31748), (499, 29700), (322020, 1050), (262642, 222725), (262642, 157189)]
private def lf_3 : List (Nat × Nat) := [(499, 293892), (268794, 1541), (268792, 1030), (237739, 269652), (264676, 58394), (6651, 1540), (6651, 1028), (8699, 7172), (8699, 5124), (237739, 286036), (297444, 25626), (268794, 198149), (268794, 132613), (8699, 269316), (268794, 9733), (268792, 9222), (6651, 9220), (245931, 277844), (272868, 50202), (6651, 9732), (16883, 15364), (16883, 13316), (305636, 17434), (268794, 206341), (268794, 140805), (16883, 277508), (299432, 27734), (120, 3587), (120, 3074), (231595, 292180), (2531, 58396), (120, 462723)]
private def lf_4 : List (Nat × Nat) := [(120, 265987), (120, 3586), (35299, 25628), (120, 462595), (120, 397059), (120, 265731), (291300, 35866), (324068, 3098), (120, 7687), (120, 7174), (239787, 267604), (266724, 60442), (120, 466823), (120, 270087), (120, 7686), (239787, 283988), (299492, 27674), (120, 466695), (120, 401159), (120, 269831), (120, 15879), (120, 15366), (247979, 275796), (274916, 52250), (120, 475015), (120, 278279), (120, 15878), (307684, 19482), (120, 474887), (120, 409351), (120, 278023), (33192, 31830)]
private def lf_5 : List (Nat × Nat) := [(35243, 29780), (3043, 58396), (266748, 3074), (68067, 58396), (133603, 58396), (264675, 58396), (2546, 26117), (266744, 27654), (2547, 25604), (2547, 26116), (2547, 29700), (2546, 222725), (2546, 157189), (2547, 291844), (6650, 1541), (266744, 3078), (43435, 5204), (10747, 5124), (43435, 21588), (6650, 198149), (6650, 132613), (10747, 267268), (6650, 9733), (266744, 11270), (51627, 13396), (18931, 13316), (6650, 206341), (6650, 140805), (18931, 275460), (33195, 29780), (2556, 1026), (233643, 27988)]
private def lf_6 : List (Nat × Nat) := [(35244, 5202), (4192, 60446), (7139, 58396), (35244, 29778), (35244, 21586), (72163, 58396), (137699, 58396), (268771, 58396), (6648, 1543), (6648, 1030), (41387, 5204), (2532, 58394), (41387, 21588), (35300, 25626), (68068, 58394), (133604, 58394), (8699, 267268), (4604, 3074), (4600, 28167), (4600, 27654), (29156, 35866), (61924, 3098), (94692, 35866), (160228, 35866), (4600, 3591), (4600, 3078), (4580, 60442), (37348, 27674), (70116, 60442), (135652, 60442), (4600, 11783), (4600, 11270)]
private def lf_7 : List (Nat × Nat) := [(12772, 52250), (45540, 19482), (78308, 52250), (143844, 52250), (39018, 288533), (32872, 294679), (96, 327455), (39016, 288535), (36968, 290583), (32864, 294687), (301162, 26389), (301480, 25686), (32872, 31766), (36968, 27670), (483, 64540), (33259, 31764), (995, 64540), (37355, 27668), (33251, 31772), (66019, 64540), (131555, 64540), (262627, 64540), (230061, 263506), (33769, 31766), (232109, 263506), (37865, 27670), (238249, 263506), (246441, 263506), (262642, 58893), (499, 58380), (435, 64588), (262514, 255629)]
private def lf_8 : List (Nat × Nat) := [(196851, 326924), (499, 58892), (499, 64524), (499, 62476), (262642, 255501), (262642, 189965), (499, 326668), (41451, 7188), (8635, 7236), (268666, 198277), (205051, 269572), (41451, 23572), (287218, 34317), (264676, 58378), (25075, 33804), (25011, 40012), (287090, 231053), (221427, 302348), (25075, 34316), (25075, 39948), (25075, 37900), (287218, 230925), (287218, 165389), (25075, 302092), (8683, 39956), (25075, 1036), (9195, 39956), (25075, 7180), (12779, 35860), (25067, 39956), (74219, 39956), (139755, 39956)]
private def lf_9 : List (Nat × Nat) := [(270827, 39956), (33256, 31766), (37352, 27670), (230061, 279890), (232109, 279890), (238249, 279890), (16867, 48156), (6651, 25604), (6651, 26116), (1009, 31750), (49635, 15388), (82403, 48156), (147939, 48156), (279011, 48156), (16882, 42509), (17393, 48142), (16883, 41996), (16819, 48204), (16754, 239245), (213235, 310540), (16883, 42508), (16883, 48140), (16883, 46092), (16882, 239117), (16882, 173581), (16883, 310284), (17393, 15366), (49643, 15380), (272868, 50186), (16875, 48148), (16883, 9228), (16883, 9740)]
private def lf_10 : List (Nat × Nat) := [(16883, 15372), (16883, 13324), (82411, 48148), (147947, 48148), (16883, 277516), (279026, 42509), (278898, 239245), (279026, 239117), (279026, 173581), (6648, 9735), (10724, 50186), (76260, 50186), (141796, 50186), (483, 62492), (33259, 29716), (995, 62492), (33251, 29724), (66019, 62492), (131555, 62492), (262627, 62492), (289252, 37914), (322020, 5146), (41451, 5140), (264676, 62490), (41451, 21524), (297444, 29722), (49643, 13332), (272868, 54298), (305636, 21530), (2531, 62492), (35307, 29716), (3043, 62492)]
private def lf_11 : List (Nat × Nat) := [(35299, 29724), (68067, 62492), (133603, 62492), (264675, 62492), (230061, 265554), (234157, 265554), (238249, 265554), (246441, 265554), (264690, 58893), (2547, 58380), (2483, 62540), (264562, 255629), (198899, 324876), (2547, 58892), (2547, 62476), (264690, 255501), (264690, 189965), (2547, 324620), (27107, 37916), (59875, 5148), (92643, 37916), (158179, 37916), (289251, 37916), (43499, 5140), (10683, 5188), (207099, 267524), (10747, 21508), (289266, 34317), (266724, 60426), (27123, 33804), (27059, 37964), (289138, 231053)]
private def lf_12 : List (Nat × Nat) := [(223475, 300300), (27123, 34316), (27123, 37900), (289266, 230925), (289266, 165389), (27123, 300044), (10731, 37908), (27123, 1036), (11243, 37908), (27123, 5132), (27115, 37908), (76267, 37908), (141803, 37908), (272875, 37908), (18915, 46108), (51683, 13340), (84451, 46108), (149987, 46108), (281059, 46108), (230061, 281938), (1017, 31750), (234157, 281938), (238249, 281938), (217761, 306526), (17393, 7170), (50153, 7186), (17329, 7234), (213745, 269570), (225953, 298334), (250529, 273758), (17393, 269314), (6635, 58388)]
private def lf_13 : List (Nat × Nat) := [(7147, 58388), (72171, 58388), (137707, 58388), (268779, 58388), (1009, 31758), (25585, 7182), (17393, 15374), (33761, 31758), (6643, 25612), (1005, 7170), (31219, 1036), (23027, 9228), (39395, 25612), (25589, 7178), (1021, 7170), (230061, 294226), (9193, 7174), (14827, 33812), (205481, 269638), (205545, 269574), (14827, 50196), (9193, 269318), (9193, 7170), (254625, 269662), (96739, 33820), (162275, 33820), (293347, 33820), (230061, 286034), (9209, 7174), (23019, 33812), (205497, 269638), (205561, 269574)]
private def lf_14 : List (Nat × Nat) := [(238249, 286038), (9209, 269318), (9209, 7170), (238249, 286034), (14819, 50204), (23019, 42004), (80355, 50204), (145891, 50204), (276963, 50204), (17385, 15366), (213673, 277830), (268666, 206469), (213737, 277766), (17385, 277510), (17385, 7170), (246433, 277854), (88547, 42012), (154083, 42012), (285155, 42012), (39402, 288277), (33256, 294423), (352, 327199), (480, 327199), (39400, 288279), (37352, 290327), (33248, 294431), (66016, 327199), (131552, 327199)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 89 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 89
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 4 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_s1 18 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 10 (extend g_s1 18 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 14 (extend g_s1 18 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288596) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_2
  · exact sound deg 5 14 _ sub' cert_3
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 295392) (b := 31774) sub' (by decide)
  · exact good_sound (a := 328160) (b := 64542) sub' (by decide)
  · exact good_sound (a := 393696) (b := 64542) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 33 (extend g_0 4 8) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 4 11

private def g_s3 : Graph := extend g_s2 18 11

private def g_s4 : Graph := extend g_s3 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 37 (extend g_s4 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 39 (extend g_s4 1 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 42 (extend g_s4 1 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 483) (b := 64540) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 33259) (b := 31764) sub' (by decide)
  · exact sound deg 3 37 _ sub' cert_5
  · exact good_sound (a := 483) (b := 64540) sub' (by decide)
  · exact good_sound (a := 483) (b := 64540) sub' (by decide)
  · exact good_sound (a := 483) (b := 64540) sub' (by decide)
  · exact good_sound (a := 483) (b := 64540) sub' (by decide)
  · exact good_sound (a := 995) (b := 64540) sub' (by decide)
  · exact good_sound (a := 264700) (b := 1026) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 37355) (b := 27668) sub' (by decide)
  · exact sound deg 3 39 _ sub' cert_6
  · exact sound deg 6 42 _ sub' cert_7
  · exact good_sound (a := 33251) (b := 31772) sub' (by decide)
  · exact good_sound (a := 66019) (b := 64540) sub' (by decide)
  · exact good_sound (a := 131555) (b := 64540) sub' (by decide)
  · exact good_sound (a := 262627) (b := 64540) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 53 (extend g_s3 6 18) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 301482) (b := 26197) sub' (by decide)
  · exact good_sound (a := 301480) (b := 25686) sub' (by decide)
  · exact good_sound (a := 39339) (b := 25684) sub' (by decide)
  · exact good_sound (a := 32872) (b := 31766) sub' (by decide)
  · exact good_sound (a := 39339) (b := 25684) sub' (by decide)
  · exact good_sound (a := 96) (b := 64542) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39339) (b := 26196) sub' (by decide)
  · exact good_sound (a := 39339) (b := 25684) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 36968) (b := 27670) sub' (by decide)
  · exact good_sound (a := 39339) (b := 25684) sub' (by decide)
  · exact good_sound (a := 39339) (b := 25684) sub' (by decide)
  · exact good_sound (a := 32864) (b := 31774) sub' (by decide)
  · exact good_sound (a := 301482) (b := 222805) sub' (by decide)
  · exact good_sound (a := 301482) (b := 157269) sub' (by decide)
  · exact sound deg 2 53 _ sub' cert_8

private theorem node_2 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 295400) (b := 31766) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288596) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 299496) (b := 27670) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 295392) (b := 31774) sub' (by decide)
  · exact good_sound (a := 328160) (b := 64542) sub' (by decide)
  · exact good_sound (a := 393696) (b := 64542) sub' (by decide)
  · exact absurd rfl hne

private def g_s5 : Graph := extend g_0 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 55 (extend g_s5 18 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 59 (extend g_s5 18 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 295400) (b := 31766) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 262624) (b := 64542) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288596) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact sound deg 3 55 _ sub' cert_9
  · exact sound deg 6 59 _ sub' cert_10
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 235691) (b := 288084) sub' (by decide)
  · exact good_sound (a := 295392) (b := 31774) sub' (by decide)
  · exact good_sound (a := 328160) (b := 64542) sub' (by decide)
  · exact good_sound (a := 393696) (b := 64542) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 71 (extend g_0 4 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 88 (extend g_0 4 18) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 301546) (b := 26133) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 39403) (b := 25620) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 301418) (b := 222869) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_4
  · exact good_sound (a := 39403) (b := 26132) sub' (by decide)
  · exact good_sound (a := 39403) (b := 25620) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_5 deg sub'
  · exact good_sound (a := 39403) (b := 25620) sub' (by decide)
  · exact good_sound (a := 39403) (b := 25620) sub' (by decide)
  · exact sound deg 6 71 _ sub' cert_11
  · exact good_sound (a := 301546) (b := 222741) sub' (by decide)
  · exact good_sound (a := 301546) (b := 157205) sub' (by decide)
  · exact sound deg 2 88 _ sub' cert_12

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30501

theorem PEqualNP.Outside.L_lib_30501 : let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 6], [6, 7], [7, 8], [8, 16], [0, 18], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5], [8, 17], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30501.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
