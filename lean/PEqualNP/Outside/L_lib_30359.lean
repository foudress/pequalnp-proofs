import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30359

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 11], [0, 2], [3, 4], [4, 9], [5, 10], [6, 12], [1, 7], [1, 2], [2, 3], [4, 5], [5, 6], [3, 8], [6, 13], [7, 14], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 11 ∧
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
  a.testBit 0 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 17, 21, 131, 64, 131, 0, 0, 131, 131, 100, 131, 131, 131, 0]), (0, [0, 132, 0, 133, 134, 135, 136, 2, 15, 137, 138, 0, 139, 140, 141]), (6, [3, 0, 142, 142, 142, 142, 0, 0, 142, 142, 142, 142, 142, 142, 142]), (1, [0, 0, 0, 143, 4, 143, 6, 143, 143, 143, 12, 143, 143, 143, 143]), (2, [144, 5, 0, 0, 0, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154]), (7, [155, 0, 0, 156, 156, 156, 156, 0, 156, 156, 156, 156, 156, 156, 156]), (10, [157, 7, 157, 158, 157, 0, 0, 159, 160, 158, 0, 158, 161, 162, 163]), (4, [164, 8, 164, 165, 0, 0, 10, 166, 167, 165, 0, 165, 168, 169, 170]), (7, [155, 0, 0, 171, 9, 171, 171, 0, 171, 171, 172, 171, 171, 171, 171]), (2, [144, 156, 0, 0, 0, 145, 173, 147, 148, 149, 174, 151, 152, 153, 154]), (7, [155, 0, 0, 175, 11, 175, 176, 0, 175, 175, 177, 175, 175, 175, 175]), (2, [144, 156, 0, 0, 0, 145, 173, 147, 148, 149, 174, 151, 152, 153, 154]), (4, [178, 13, 178, 165, 0, 0, 179, 180, 181, 165, 0, 165, 182, 183, 184]), (7, [155, 0, 0, 171, 14, 171, 171, 0, 171, 171, 172, 171, 171, 171, 171]), (2, [144, 156, 0, 0, 0, 145, 146, 147, 148, 149, 185, 151, 152, 153, 154]), (8, [186, 187, 0, 0, 188, 189, 190, 16, 0, 191, 192, 193, 194, 195, 196]), (7, [197, 0, 0, 198, 199, 200, 201, 0, 202, 203, 204, 202, 205, 206, 207]), (0, [0, 132, 0, 208, 134, 209, 136, 18, 19, 210, 138, 0, 211, 212, 213]), (7, [155, 0, 0, 198, 214, 198, 215, 0, 198, 198, 216, 198, 198, 198, 198]), (8, [186, 187, 0, 0, 188, 217, 190, 20, 0, 218, 192, 193, 219, 220, 221]), (7, [197, 0, 0, 198, 222, 200, 223, 0, 202, 203, 224, 202, 205, 206, 207]), (7, [22, 0, 0, 198, 24, 198, 35, 0, 198, 198, 50, 198, 198, 198, 198]), (0, [0, 132, 0, 225, 134, 226, 136, 155, 23, 227, 138, 0, 228, 229, 230]), (8, [186, 187, 0, 0, 188, 231, 190, 197, 0, 232, 192, 193, 233, 234, 235]), (2, [236, 156, 0, 0, 0, 237, 238, 25, 239, 240, 241, 28, 242, 243, 244]), (0, [0, 132, 0, 245, 246, 247, 136, 248, 26, 249, 250, 0, 251, 252, 253]), (1, [0, 0, 0, 147, 147, 147, 147, 27, 147, 147, 147, 147, 147, 147, 147]), (6, [143, 0, 143, 254, 254, 254, 0, 0, 254, 254, 254, 254, 254, 254, 254]), (0, [0, 132, 0, 255, 256, 257, 136, 248, 29, 258, 259, 0, 260, 261, 253]), (11, [30, 262, 263, 0, 264, 265, 264, 264, 0, 266, 264, 0, 267, 268, 269]), (8, [186, 187, 0, 0, 199, 31, 199, 199, 0, 32, 199, 193, 33, 34, 270]), (9, [271, 272, 271, 271, 0, 0, 273, 274, 275, 0, 276, 275, 277, 278, 279])]
private def br_1 : List (Nat × List Nat) := [(3, [280, 281, 280, 0, 0, 282, 283, 284, 285, 0, 286, 285, 287, 288, 289]), (5, [290, 291, 290, 290, 292, 0, 0, 293, 294, 290, 292, 294, 0, 295, 296]), (12, [297, 298, 297, 297, 299, 297, 0, 300, 301, 297, 299, 301, 0, 0, 302]), (2, [236, 156, 0, 0, 0, 237, 36, 39, 239, 240, 42, 43, 242, 243, 244]), (10, [303, 176, 303, 304, 303, 0, 0, 37, 305, 304, 0, 304, 306, 307, 308]), (0, [0, 132, 0, 309, 134, 310, 136, 248, 38, 311, 138, 0, 312, 313, 253]), (8, [186, 187, 0, 0, 199, 314, 201, 201, 0, 315, 204, 193, 316, 317, 270]), (0, [0, 132, 0, 245, 246, 247, 136, 248, 40, 249, 250, 0, 251, 252, 253]), (1, [0, 0, 0, 147, 147, 147, 147, 41, 147, 147, 147, 147, 147, 147, 147]), (6, [143, 0, 143, 254, 254, 254, 0, 0, 254, 254, 254, 254, 254, 254, 254]), (4, [318, 171, 318, 319, 0, 0, 320, 320, 321, 319, 0, 319, 322, 323, 324]), (0, [0, 132, 0, 255, 256, 257, 136, 248, 44, 258, 259, 0, 260, 261, 253]), (11, [45, 262, 263, 0, 264, 265, 325, 325, 0, 266, 326, 0, 267, 268, 269]), (8, [186, 187, 0, 0, 199, 46, 201, 201, 0, 47, 204, 193, 48, 49, 270]), (9, [327, 328, 327, 327, 0, 0, 329, 329, 275, 0, 330, 275, 331, 332, 333]), (3, [280, 281, 280, 0, 0, 282, 334, 334, 285, 0, 335, 285, 287, 288, 289]), (5, [336, 337, 336, 336, 336, 0, 0, 293, 294, 338, 339, 294, 0, 340, 341]), (10, [342, 343, 342, 342, 342, 0, 0, 317, 305, 344, 0, 345, 306, 307, 346]), (2, [236, 156, 0, 0, 0, 237, 238, 51, 239, 240, 54, 56, 242, 243, 244]), (0, [0, 132, 0, 245, 246, 247, 136, 248, 52, 249, 250, 0, 251, 252, 253]), (1, [0, 0, 0, 147, 147, 147, 147, 53, 147, 147, 147, 147, 147, 147, 147]), (6, [143, 0, 143, 254, 254, 254, 0, 0, 254, 254, 254, 254, 254, 254, 254]), (4, [347, 172, 347, 319, 0, 0, 348, 55, 349, 319, 0, 319, 350, 351, 352]), (1, [0, 0, 0, 166, 353, 166, 166, 353, 166, 166, 180, 166, 166, 166, 166]), (0, [0, 132, 0, 255, 256, 257, 136, 248, 57, 258, 259, 0, 260, 261, 253]), (11, [58, 354, 263, 0, 264, 265, 326, 326, 0, 266, 326, 0, 267, 268, 269]), (4, [347, 172, 347, 59, 0, 0, 348, 60, 349, 61, 0, 63, 350, 351, 352]), (8, [186, 187, 0, 0, 199, 355, 355, 355, 0, 356, 355, 357, 355, 355, 355]), (8, [186, 187, 0, 0, 199, 358, 204, 204, 0, 359, 204, 360, 361, 362, 270]), (8, [186, 187, 0, 0, 199, 363, 363, 363, 0, 62, 363, 364, 363, 363, 363]), (3, [280, 281, 280, 0, 0, 365, 283, 366, 367, 0, 368, 367, 369, 370, 289]), (8, [186, 187, 0, 0, 371, 372, 204, 204, 0, 373, 204, 193, 374, 375, 270])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 132, 0, 65, 134, 66, 136, 248, 75, 93, 138, 0, 98, 99, 376]), (2, [377, 378, 0, 0, 0, 379, 380, 381, 382, 383, 384, 255, 385, 386, 387]), (9, [67, 388, 389, 275, 0, 0, 390, 391, 275, 0, 392, 275, 393, 394, 395]), (2, [377, 378, 0, 0, 0, 68, 380, 381, 382, 396, 384, 257, 397, 398, 399]), (3, [69, 400, 401, 0, 0, 72, 402, 403, 285, 0, 404, 285, 405, 406, 407]), (10, [70, 71, 408, 409, 409, 0, 0, 310, 409, 409, 0, 409, 410, 411, 412]), (1, [0, 0, 0, 157, 145, 157, 157, 157, 157, 157, 145, 157, 157, 157, 157]), (6, [413, 0, 414, 415, 416, 415, 0, 0, 415, 415, 416, 415, 415, 415, 415]), (10, [73, 74, 408, 409, 409, 0, 0, 310, 409, 409, 0, 409, 410, 411, 412]), (1, [0, 0, 0, 157, 145, 157, 157, 157, 157, 157, 145, 157, 157, 157, 157]), (6, [413, 0, 414, 415, 416, 415, 0, 0, 415, 415, 416, 415, 415, 415, 415]), (7, [76, 0, 0, 198, 77, 198, 82, 0, 198, 198, 87, 198, 198, 198, 198]), (8, [186, 187, 0, 0, 188, 231, 190, 197, 0, 232, 192, 193, 233, 234, 235]), (8, [186, 187, 0, 0, 188, 78, 190, 417, 0, 79, 192, 193, 80, 81, 418]), (9, [271, 272, 271, 271, 0, 0, 273, 419, 275, 0, 276, 275, 420, 421, 422]), (3, [280, 281, 280, 0, 0, 423, 283, 424, 285, 0, 286, 285, 425, 426, 427]), (5, [290, 291, 290, 290, 292, 0, 0, 293, 294, 290, 292, 294, 0, 428, 429]), (10, [430, 431, 432, 345, 433, 0, 0, 433, 433, 345, 0, 433, 434, 433, 433]), (8, [186, 187, 0, 0, 188, 83, 201, 201, 0, 84, 204, 193, 85, 86, 418]), (9, [271, 272, 271, 271, 0, 0, 435, 419, 275, 0, 436, 275, 420, 421, 437]), (3, [280, 281, 280, 0, 0, 423, 438, 424, 285, 0, 439, 285, 425, 426, 440]), (5, [336, 337, 336, 336, 336, 0, 0, 293, 294, 338, 339, 294, 0, 340, 341]), (10, [342, 343, 342, 342, 342, 0, 0, 317, 441, 344, 0, 441, 442, 441, 346]), (4, [347, 172, 347, 88, 0, 0, 348, 89, 349, 90, 0, 92, 350, 351, 352]), (8, [186, 187, 0, 0, 188, 355, 355, 355, 0, 356, 355, 357, 355, 355, 355]), (8, [186, 187, 0, 0, 188, 358, 204, 204, 0, 359, 204, 360, 361, 362, 418]), (8, [186, 187, 0, 0, 188, 363, 363, 363, 0, 91, 363, 364, 363, 363, 363]), (3, [280, 281, 280, 0, 0, 365, 283, 424, 367, 0, 368, 367, 369, 370, 443]), (8, [186, 187, 0, 0, 371, 372, 204, 204, 0, 373, 204, 193, 444, 445, 446]), (2, [377, 378, 0, 0, 0, 447, 380, 381, 382, 94, 384, 258, 448, 449, 450]), (3, [95, 451, 452, 0, 0, 453, 454, 455, 285, 0, 456, 285, 457, 458, 459]), (9, [460, 461, 396, 275, 0, 0, 462, 463, 275, 0, 464, 275, 96, 97, 465])]
private def br_3 : List (Nat × List Nat) := [(5, [466, 467, 468, 294, 469, 0, 0, 470, 294, 294, 469, 294, 0, 471, 472]), (12, [473, 474, 475, 301, 476, 301, 0, 477, 301, 301, 476, 301, 0, 0, 478]), (10, [479, 480, 481, 481, 481, 0, 0, 312, 481, 481, 0, 481, 479, 482, 483]), (10, [484, 485, 486, 486, 486, 0, 0, 313, 486, 486, 0, 486, 479, 484, 487]), (0, [0, 132, 0, 101, 134, 103, 136, 248, 104, 123, 138, 0, 129, 130, 253]), (2, [377, 378, 0, 0, 0, 379, 380, 381, 382, 383, 102, 255, 385, 386, 387]), (4, [488, 489, 488, 319, 0, 0, 490, 491, 492, 319, 0, 319, 493, 494, 495]), (4, [488, 489, 488, 496, 0, 0, 490, 491, 492, 496, 0, 496, 497, 498, 499]), (7, [105, 0, 0, 198, 106, 198, 111, 0, 198, 198, 117, 198, 198, 198, 198]), (8, [186, 187, 0, 0, 188, 231, 190, 197, 0, 232, 192, 193, 233, 234, 235]), (8, [186, 187, 0, 0, 188, 107, 190, 417, 0, 108, 192, 193, 109, 110, 270]), (4, [488, 500, 488, 501, 0, 0, 502, 503, 492, 504, 0, 372, 505, 506, 507]), (3, [280, 281, 280, 0, 0, 423, 283, 424, 285, 0, 286, 285, 425, 426, 427]), (4, [488, 500, 488, 501, 0, 0, 502, 503, 508, 504, 0, 508, 508, 508, 508]), (4, [488, 500, 488, 501, 0, 0, 502, 503, 509, 504, 0, 509, 508, 509, 509]), (8, [186, 187, 0, 0, 188, 112, 510, 510, 0, 113, 192, 193, 115, 116, 270]), (4, [347, 511, 347, 355, 0, 0, 502, 503, 349, 363, 0, 372, 505, 506, 507]), (3, [280, 281, 280, 0, 0, 423, 438, 424, 285, 0, 114, 285, 425, 426, 440]), (4, [347, 512, 347, 356, 0, 0, 513, 514, 368, 368, 0, 368, 515, 516, 517]), (5, [518, 519, 518, 518, 518, 0, 0, 293, 294, 520, 339, 294, 0, 521, 522]), (10, [342, 343, 342, 342, 342, 0, 0, 317, 523, 344, 0, 523, 524, 523, 523]), (8, [186, 187, 0, 0, 188, 118, 190, 417, 0, 119, 192, 193, 121, 122, 270]), (4, [347, 511, 347, 355, 0, 0, 525, 503, 349, 363, 0, 372, 505, 506, 526]), (3, [280, 281, 280, 0, 0, 423, 283, 424, 285, 0, 120, 285, 425, 426, 427]), (4, [347, 512, 347, 356, 0, 0, 527, 514, 368, 368, 0, 368, 515, 516, 528]), (5, [518, 519, 518, 518, 518, 0, 0, 293, 294, 520, 292, 294, 0, 428, 429]), (10, [529, 530, 432, 345, 433, 0, 0, 531, 531, 345, 0, 531, 532, 531, 531]), (4, [488, 489, 488, 533, 0, 0, 490, 491, 492, 124, 0, 533, 534, 535, 536]), (2, [377, 378, 0, 0, 0, 537, 380, 381, 382, 125, 319, 538, 539, 540, 541]), (3, [126, 542, 543, 0, 0, 544, 545, 546, 367, 0, 544, 367, 544, 544, 544]), (9, [460, 461, 396, 275, 0, 0, 462, 463, 275, 0, 547, 275, 127, 128, 465]), (5, [466, 467, 468, 294, 469, 0, 0, 470, 294, 294, 469, 294, 0, 471, 472])]
private def br_4 : List (Nat × List Nat) := [(10, [548, 549, 550, 551, 552, 0, 0, 311, 551, 551, 0, 551, 553, 551, 551]), (10, [554, 555, 481, 481, 481, 0, 0, 312, 481, 481, 0, 481, 554, 482, 483]), (10, [556, 557, 486, 486, 486, 0, 0, 313, 486, 486, 0, 486, 554, 556, 487])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(1111, 31528), (3, 32764), (29225, 3542), (1107, 31660), (28705, 4062), (67, 32700), (29217, 3550), (1091, 31676), (28673, 4094), (24577, 8190), (16385, 16382), (131, 32636), (1109, 31658), (5, 32762), (12453, 3930), (69, 32698), (133, 32634), (261, 32506), (12965, 3418), (1093, 31674), (131, 2308), (12421, 3962), (8325, 8058), (16389, 16378), (129, 32638), (7, 32760), (1045, 31722), (131, 3868), (1173, 31594), (1301, 31466), (13461, 2922), (9365, 7018)]
private def lf_1 : List (Nat × Nat) := [(17429, 15338), (21, 31722), (131, 2844), (149, 31594), (277, 31466), (12437, 2922), (8341, 7018), (16405, 15338), (23, 31720), (23, 32744), (69, 32696), (1031, 31736), (85, 31656), (1047, 31720), (85, 32680), (21, 32746), (85, 32682), (149, 32618), (277, 32490), (12437, 3946), (8341, 8042), (16405, 16362), (1093, 31672), (257, 32510), (259, 32508), (1363, 31404), (28961, 3806), (323, 32444), (29473, 3294), (1347, 31420), (127, 2304), (28929, 3838)]
private def lf_2 : List (Nat × Nat) := [(24833, 7934), (16641, 16126), (385, 32382), (1111, 31656), (29229, 3536), (1119, 31136), (28733, 2496), (127, 2432), (1119, 31648), (28733, 3520), (127, 31104), (127, 27008), (127, 18816), (29227, 3540), (28707, 4060), (29219, 3548), (28675, 4092), (24579, 8188), (16387, 16380), (1233, 31534), (193, 32574), (1217, 31550), (28963, 3804), (29475, 3292), (28931, 3836), (24835, 7932), (16643, 16124), (29231, 3536), (28735, 2496), (28735, 3520), (12969, 3414), (12449, 3934)]
private def lf_3 : List (Nat × Nat) := [(12961, 3422), (12417, 3966), (8321, 8062), (16513, 8062), (12705, 3678), (13217, 3166), (12673, 3710), (8577, 7806), (16769, 7806), (5, 32760), (28709, 4056), (71, 32696), (261, 32504), (29221, 3544), (1095, 31672), (28677, 4088), (24581, 8184), (16389, 16376), (123, 2436), (115, 2436), (99, 2436), (131, 32572), (627, 2436), (1123, 2436), (4163, 2436), (24643, 2436), (16451, 16316), (133, 32632), (123, 2308), (115, 2308), (99, 2308), (627, 2308)]
private def lf_4 : List (Nat × Nat) := [(1123, 2308), (4163, 2308), (8323, 2308), (505, 2054), (379, 2052), (29229, 3280), (1371, 30884), (1371, 31396), (379, 30852), (379, 26756), (379, 18564), (16707, 16060), (525, 32240), (527, 32240), (591, 32176), (355, 2700), (119, 2824), (1615, 31152), (29197, 3568), (25101, 7664), (16909, 15856), (13, 32752), (15, 32752), (28717, 4048), (79, 32688), (883, 2188), (119, 2312), (1103, 31664), (28685, 4080), (24589, 8176), (16397, 16368), (557, 32208)]
private def lf_5 : List (Nat × Nat) := [(559, 32208), (4419, 3640), (4419, 3772), (1111, 2856), (25133, 7632), (16941, 15824), (4653, 28112), (4655, 28112), (8579, 7736), (24899, 7868), (1111, 6952), (21037, 11728), (1045, 31720), (71, 3864), (1301, 31464), (29717, 3048), (25621, 7144), (17429, 15336), (619, 3476), (99, 3996), (611, 3484), (4163, 3996), (24643, 3996), (355, 3740), (867, 3228), (4419, 3740), (24899, 3740), (21, 31720), (1127, 2840), (29733, 3032), (277, 31464), (28693, 3048)]
private def lf_6 : List (Nat × Nat) := [(24597, 7144), (16405, 15336), (28733, 2240), (28733, 3264), (525, 31200), (527, 31200), (28725, 3016), (28725, 4040), (29197, 2528), (25101, 6624), (16909, 14816), (28725, 2504), (28725, 3528), (61, 31168), (63, 31168), (573, 31168), (1085, 31168), (24637, 6592), (16445, 14784), (1053, 27072), (1055, 27072), (1565, 27072), (8579, 3608), (17437, 10688), (21, 32744), (87, 32680), (277, 32488), (28693, 4072), (24597, 8168), (16405, 16360), (29733, 2970), (1529, 2054)]
private def lf_7 : List (Nat × Nat) := [(29, 32224), (29, 32736), (29, 2304), (355, 2716), (867, 2204), (157, 2304), (4419, 2716), (24899, 2716), (541, 32224), (541, 2304), (111, 2832), (141, 2832), (533, 2312), (1135, 2832), (4175, 2832), (8333, 2832), (623, 2320), (355, 2584), (867, 2072), (4419, 2584), (8579, 2584), (17491, 15276), (5, 32568), (7, 32568), (1115, 31140), (71, 32568), (133, 32568), (261, 32312), (1115, 31652), (1095, 31544), (123, 31108), (123, 27012)]
private def lf_8 : List (Nat × Nat) := [(123, 18820), (28721, 2830), (99, 2828), (28721, 3022), (99, 2956), (28721, 4046), (99, 31628), (99, 27532), (99, 19340), (517, 32056), (99, 31108), (99, 27012), (99, 18820), (28721, 2318), (99, 2316), (28721, 2510), (99, 2444), (28721, 3534), (99, 31116), (99, 27020), (99, 18828), (99, 3868), (103, 3864), (103, 32536), (103, 28440), (103, 20248), (97, 3870), (12451, 3932), (1047, 31592), (12453, 3928), (387, 32312), (17747, 15020)]
private def lf_9 : List (Nat × Nat) := [(653, 32048), (355, 31372), (355, 27276), (16975, 15792), (1875, 30892), (141, 32560), (883, 30860), (883, 26764), (16463, 16304), (4419, 28348), (4419, 20156), (9617, 6766), (25875, 6892), (8579, 3612), (623, 28048), (623, 32144), (591, 32048), (1615, 31024), (355, 19084), (79, 32560), (1103, 31536), (883, 18572), (623, 27920), (623, 32016), (16525, 2832), (623, 30992), (623, 26896), (623, 18704), (1619, 31140), (627, 31108), (627, 27012), (627, 18820)]
private def lf_10 : List (Nat × Nat) := [(29233, 2318), (627, 2316), (1619, 31148), (29233, 2510), (627, 2444), (29233, 3534), (627, 31116), (627, 27020), (627, 18828), (513, 32254), (519, 32056), (583, 32056), (645, 32056), (1607, 31032), (16963, 15804), (545, 3550), (547, 3548), (4675, 3388), (4679, 3384), (4675, 3516), (4679, 27960), (4679, 19768), (4641, 3550), (4643, 3548), (8835, 7484), (8837, 7480), (25155, 7612), (8837, 23864), (29713, 3054), (29715, 3052), (4163, 3868), (4163, 28572)]
private def lf_11 : List (Nat × Nat) := [(4163, 20380), (25617, 7150), (25619, 7148), (8323, 3868), (8323, 20252), (21, 32552), (23, 32552), (87, 32552), (149, 32552), (277, 32296), (619, 31124), (619, 27028), (16475, 15780), (99, 2844), (99, 31644), (99, 27548), (99, 19356), (31, 32032), (29, 32032), (95, 32032), (157, 32032), (541, 32032), (355, 31388), (355, 27292), (355, 19100), (623, 31120), (623, 27024), (29757, 2496), (31, 32224), (31, 32736), (95, 32544), (157, 32544)]
private def lf_12 : List (Nat × Nat) := [(867, 30876), (867, 26780), (17235, 15532), (61, 32192), (63, 32192), (573, 32192), (25661, 6592), (17469, 14784), (127, 27904), (127, 32000), (95, 32160), (16479, 15776), (95, 32672), (16479, 16288), (9601, 6782), (25859, 6908), (127, 28032), (127, 32128), (611, 2332), (611, 31132), (611, 27036), (611, 18844), (103, 2840), (529, 2308), (4167, 2840), (8325, 2840), (16517, 2840), (529, 2318), (529, 2316), (533, 32040), (529, 2510), (529, 2446)]
private def lf_13 : List (Nat × Nat) := [(1603, 31164), (26113, 6654), (26115, 6652), (611, 3356), (119, 28424), (615, 3352), (119, 32520), (29697, 3070), (29699, 3068), (25601, 7166), (25603, 7164)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 131 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 131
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

private def g_s1 : Graph := extend g_0 14 0

private def g_s2 : Graph := extend g_s1 0 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 6 0) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 3 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)
  · exact good_sound (a := 131) (b := 32636) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 15 (extend g_s1 0 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 3) (b := 32764) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29225) (b := 3542) sub' (by decide)
  · exact good_sound (a := 1107) (b := 31660) sub' (by decide)
  · exact good_sound (a := 28705) (b := 4062) sub' (by decide)
  · exact good_sound (a := 67) (b := 32700) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 3 15 _ sub' cert_1
  · exact good_sound (a := 29217) (b := 3550) sub' (by decide)
  · exact good_sound (a := 1091) (b := 31676) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 28673) (b := 4094) sub' (by decide)
  · exact good_sound (a := 24577) (b := 8190) sub' (by decide)
  · exact good_sound (a := 16385) (b := 16382) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 17 (extend g_0 14 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 22 (extend g_s3 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 24 (extend g_s3 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 35 (extend g_s3 7 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 7 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 51 (extend g_s4 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 54 (extend g_s4 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 56 (extend g_s4 2 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 32760) sub' (by decide)
  · exact good_sound (a := 7) (b := 32760) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 28709) (b := 4056) sub' (by decide)
  · exact good_sound (a := 71) (b := 32696) sub' (by decide)
  · exact sound deg 4 51 _ sub' cert_6
  · exact good_sound (a := 261) (b := 32504) sub' (by decide)
  · exact good_sound (a := 29221) (b := 3544) sub' (by decide)
  · exact sound deg 3 54 _ sub' cert_7
  · exact sound deg 6 56 _ sub' cert_8
  · exact good_sound (a := 28677) (b := 4088) sub' (by decide)
  · exact good_sound (a := 24581) (b := 8184) sub' (by decide)
  · exact good_sound (a := 16389) (b := 16376) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 22 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_4
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_5
  · exact absurd rfl hne
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)
  · exact good_sound (a := 1111) (b := 31656) sub' (by decide)

private def g_s5 : Graph := extend g_0 14 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 65 (extend g_s5 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 66 (extend g_s5 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 75 (extend g_s5 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 93 (extend g_s5 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 98 (extend g_s5 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 99 (extend g_s5 0 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 3) (b := 32764) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 65 _ sub' cert_9
  · exact good_sound (a := 1107) (b := 31660) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_10
  · exact good_sound (a := 67) (b := 32700) sub' (by decide)
  · exact good_sound (a := 131) (b := 32572) sub' (by decide)
  · exact sound deg 5 75 _ sub' cert_11
  · exact sound deg 5 93 _ sub' cert_12
  · exact good_sound (a := 1091) (b := 31676) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 98 _ sub' cert_13
  · exact sound deg 2 99 _ sub' cert_14
  · exact good_sound (a := 17491) (b := 15276) sub' (by decide)

private def g_s6 : Graph := extend g_0 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 101 (extend g_s6 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 103 (extend g_s6 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 104 (extend g_s6 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 123 (extend g_s6 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 129 (extend g_s6 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 130 (extend g_s6 0 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 3) (b := 32764) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 101 _ sub' cert_15
  · exact good_sound (a := 1107) (b := 31660) sub' (by decide)
  · exact sound deg 2 103 _ sub' cert_16
  · exact good_sound (a := 67) (b := 32700) sub' (by decide)
  · exact good_sound (a := 131) (b := 32572) sub' (by decide)
  · exact sound deg 5 104 _ sub' cert_17
  · exact sound deg 6 123 _ sub' cert_18
  · exact good_sound (a := 1091) (b := 31676) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 129 _ sub' cert_19
  · exact sound deg 2 130 _ sub' cert_20
  · exact good_sound (a := 16451) (b := 16316) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact sound deg 4 17 _ sub' cert_2
  · exact node_3 deg sub'
  · exact good_sound (a := 1111) (b := 31528) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1111) (b := 31528) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1111) (b := 31528) sub' (by decide)
  · exact good_sound (a := 1111) (b := 31528) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 1111) (b := 31528) sub' (by decide)
  · exact good_sound (a := 1111) (b := 31528) sub' (by decide)
  · exact good_sound (a := 1111) (b := 31528) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30359

theorem PEqualNP.Outside.L_lib_30359 : let N : List (List ℕ) := [[2, 11], [0, 2], [3, 4], [4, 9], [5, 10], [6, 12], [1, 7], [1, 2], [2, 3], [4, 5], [5, 6], [3, 8], [6, 13], [7, 14], [6, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30359.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
