import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30121

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 8], [4, 10], [1, 9], [1, 4], [5, 6], [6, 7], [7, 11], [0, 13], [2, 3], [1, 3], [4, 5], [7, 12], [0, 7], [0, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 129, 1, 0, 2, 129, 46, 129, 87, 88, 129, 89, 110, 0]), (9, [130, 0, 131, 0, 132, 133, 134, 135, 136, 0, 137, 138, 139, 140]), (3, [141, 0, 142, 0, 0, 3, 143, 26, 144, 142, 33, 145, 146, 39]), (8, [147, 147, 0, 0, 147, 4, 147, 13, 0, 21, 148, 147, 147, 22]), (5, [149, 150, 151, 151, 5, 0, 0, 0, 152, 151, 153, 154, 155, 12]), (12, [0, 156, 157, 157, 156, 6, 156, 0, 9, 157, 158, 156, 0, 159]), (4, [160, 161, 162, 162, 0, 0, 0, 163, 164, 162, 165, 7, 8, 166]), (6, [167, 168, 169, 169, 168, 169, 0, 0, 170, 169, 171, 0, 172, 173]), (11, [174, 175, 176, 176, 175, 176, 175, 0, 177, 176, 178, 0, 0, 179]), (0, [0, 180, 10, 0, 180, 181, 180, 181, 0, 11, 182, 180, 180, 183]), (9, [184, 0, 185, 0, 186, 187, 188, 189, 190, 0, 191, 192, 193, 194]), (2, [195, 0, 0, 196, 197, 196, 198, 199, 200, 0, 201, 202, 203, 204]), (7, [0, 205, 206, 206, 205, 207, 205, 0, 208, 206, 209, 210, 211, 0]), (5, [149, 150, 151, 151, 14, 0, 0, 0, 152, 151, 153, 154, 155, 212]), (12, [0, 156, 157, 157, 156, 15, 156, 0, 18, 157, 158, 156, 0, 159]), (4, [213, 161, 162, 162, 0, 0, 0, 163, 213, 162, 165, 16, 17, 166]), (6, [167, 168, 169, 169, 168, 169, 0, 0, 170, 169, 171, 0, 172, 173]), (11, [174, 175, 214, 214, 175, 214, 175, 0, 177, 214, 178, 0, 0, 179]), (0, [0, 180, 19, 0, 180, 181, 180, 181, 0, 20, 182, 180, 180, 183]), (9, [189, 0, 185, 0, 186, 187, 188, 189, 189, 0, 191, 192, 193, 189]), (2, [199, 0, 0, 196, 197, 196, 198, 199, 199, 0, 201, 202, 203, 199]), (2, [215, 0, 0, 216, 217, 216, 218, 216, 219, 0, 220, 221, 222, 216]), (12, [0, 156, 223, 223, 156, 23, 156, 0, 224, 223, 158, 156, 0, 159]), (4, [225, 161, 226, 226, 0, 0, 0, 163, 227, 226, 165, 24, 25, 166]), (6, [167, 168, 169, 169, 168, 169, 0, 0, 228, 169, 171, 0, 172, 173]), (11, [174, 175, 229, 229, 175, 229, 175, 0, 230, 229, 178, 0, 0, 179]), (8, [231, 231, 0, 0, 231, 231, 231, 27, 0, 31, 232, 231, 231, 32]), (12, [0, 233, 157, 157, 233, 233, 233, 0, 28, 157, 234, 233, 0, 235]), (0, [0, 236, 29, 0, 236, 236, 236, 181, 0, 30, 237, 236, 236, 183]), (9, [238, 0, 239, 0, 186, 187, 240, 241, 242, 0, 191, 243, 244, 245]), (2, [215, 0, 0, 246, 197, 196, 218, 246, 219, 0, 201, 221, 222, 246]), (2, [215, 0, 0, 247, 217, 216, 218, 247, 219, 0, 220, 221, 222, 247])]
private def br_1 : List (Nat × List Nat) := [(12, [0, 233, 223, 223, 233, 233, 233, 0, 248, 223, 234, 233, 0, 235]), (5, [249, 150, 153, 153, 34, 0, 0, 0, 250, 153, 153, 251, 252, 35]), (10, [253, 254, 255, 255, 0, 0, 256, 257, 258, 255, 0, 259, 260, 261]), (10, [262, 254, 263, 263, 0, 0, 264, 265, 266, 263, 0, 267, 268, 36]), (9, [269, 0, 270, 0, 132, 271, 272, 273, 274, 0, 37, 275, 276, 38]), (7, [0, 277, 278, 279, 277, 277, 280, 0, 281, 278, 278, 282, 283, 0]), (12, [0, 284, 285, 286, 284, 284, 284, 0, 287, 285, 288, 284, 0, 289]), (8, [290, 290, 0, 0, 290, 290, 290, 290, 0, 40, 291, 292, 293, 41]), (2, [215, 0, 0, 294, 217, 216, 218, 247, 219, 0, 220, 221, 222, 294]), (12, [0, 295, 223, 223, 295, 295, 295, 0, 42, 223, 296, 295, 0, 45]), (0, [0, 297, 43, 0, 297, 297, 297, 297, 0, 44, 298, 299, 300, 183]), (9, [238, 0, 239, 0, 287, 187, 240, 241, 242, 0, 191, 243, 244, 245]), (2, [215, 0, 0, 301, 302, 196, 218, 246, 219, 0, 201, 221, 222, 301]), (9, [238, 0, 239, 0, 285, 303, 240, 304, 242, 0, 305, 243, 244, 285]), (4, [306, 47, 307, 307, 0, 0, 0, 48, 308, 307, 74, 309, 310, 85]), (3, [311, 0, 312, 0, 0, 161, 313, 313, 314, 312, 315, 313, 313, 313]), (9, [238, 0, 239, 0, 132, 316, 134, 49, 242, 0, 317, 243, 244, 73]), (2, [215, 0, 0, 50, 217, 318, 319, 61, 219, 0, 320, 221, 222, 72]), (5, [321, 188, 51, 322, 188, 0, 0, 0, 323, 324, 325, 326, 327, 328]), (10, [329, 254, 52, 330, 0, 0, 331, 331, 332, 333, 0, 334, 335, 336]), (1, [337, 0, 53, 338, 0, 57, 339, 339, 340, 341, 0, 342, 343, 344]), (12, [0, 345, 54, 346, 345, 345, 345, 0, 56, 347, 348, 345, 0, 304]), (8, [349, 349, 0, 0, 55, 349, 349, 157, 0, 350, 349, 349, 349, 223]), (3, [141, 0, 142, 0, 0, 151, 351, 231, 144, 142, 352, 145, 146, 290]), (0, [0, 353, 241, 0, 354, 187, 353, 241, 0, 241, 355, 353, 353, 241]), (12, [0, 345, 58, 346, 345, 345, 345, 0, 60, 356, 348, 345, 0, 304]), (8, [357, 357, 0, 0, 59, 357, 357, 358, 0, 359, 349, 357, 357, 360]), (3, [141, 0, 142, 0, 0, 151, 351, 231, 144, 142, 352, 145, 146, 290]), (0, [0, 361, 241, 0, 362, 187, 361, 241, 0, 241, 355, 361, 361, 241]), (5, [321, 188, 62, 322, 188, 0, 0, 0, 323, 363, 325, 326, 327, 328]), (10, [329, 254, 63, 330, 0, 0, 331, 331, 332, 333, 0, 334, 335, 336]), (1, [337, 0, 64, 338, 0, 68, 339, 339, 340, 341, 0, 342, 343, 344])]
private def br_2 : List (Nat × List Nat) := [(12, [0, 345, 65, 346, 345, 345, 345, 0, 67, 364, 348, 345, 0, 304]), (8, [349, 349, 0, 0, 66, 349, 349, 157, 0, 350, 349, 349, 349, 223]), (3, [141, 0, 142, 0, 0, 151, 351, 231, 144, 142, 352, 145, 146, 290]), (0, [0, 353, 241, 0, 354, 187, 353, 241, 0, 241, 355, 353, 353, 241]), (12, [0, 345, 69, 346, 345, 345, 345, 0, 71, 364, 348, 345, 0, 304]), (8, [357, 357, 0, 0, 70, 357, 357, 358, 0, 359, 349, 357, 357, 360]), (3, [141, 0, 142, 0, 0, 151, 351, 231, 144, 142, 352, 145, 146, 290]), (0, [0, 361, 241, 0, 362, 187, 361, 241, 0, 241, 355, 361, 361, 241]), (7, [0, 365, 366, 367, 365, 368, 369, 0, 370, 371, 372, 373, 374, 0]), (12, [0, 375, 376, 286, 375, 375, 375, 0, 377, 376, 288, 375, 0, 376]), (3, [378, 0, 379, 0, 0, 165, 380, 380, 381, 379, 75, 380, 380, 380]), (9, [382, 0, 383, 0, 132, 384, 385, 385, 386, 0, 76, 385, 385, 385]), (1, [387, 0, 77, 388, 0, 389, 390, 391, 392, 84, 0, 393, 394, 395]), (2, [396, 0, 0, 78, 217, 397, 398, 398, 399, 0, 81, 398, 398, 398]), (5, [249, 150, 153, 153, 79, 0, 0, 0, 250, 153, 153, 251, 252, 80]), (10, [253, 254, 255, 255, 0, 0, 256, 256, 258, 255, 0, 256, 256, 256]), (7, [0, 400, 278, 401, 400, 278, 400, 0, 281, 402, 278, 403, 404, 0]), (5, [249, 150, 153, 153, 82, 0, 0, 0, 250, 153, 153, 251, 252, 83]), (10, [253, 254, 255, 255, 0, 0, 256, 256, 258, 255, 0, 256, 256, 256]), (7, [0, 400, 278, 401, 400, 278, 400, 0, 281, 402, 278, 403, 404, 0]), (2, [405, 0, 0, 405, 405, 405, 405, 405, 405, 0, 405, 405, 405, 405]), (9, [238, 0, 239, 0, 132, 406, 134, 407, 242, 0, 408, 243, 244, 86]), (12, [0, 375, 376, 286, 375, 375, 375, 0, 377, 376, 288, 375, 0, 376]), (9, [130, 0, 131, 0, 132, 409, 134, 410, 136, 0, 411, 138, 139, 412]), (9, [130, 0, 131, 0, 132, 133, 134, 135, 136, 0, 137, 138, 139, 140]), (6, [413, 90, 414, 414, 414, 91, 0, 0, 415, 414, 96, 0, 416, 108]), (9, [417, 0, 418, 0, 132, 419, 134, 420, 421, 0, 422, 420, 420, 420]), (4, [423, 92, 424, 424, 0, 0, 0, 425, 426, 424, 93, 425, 425, 425]), (3, [311, 0, 312, 0, 0, 161, 161, 427, 314, 312, 315, 427, 427, 427]), (3, [378, 0, 379, 0, 0, 165, 165, 428, 381, 379, 94, 428, 428, 428]), (9, [382, 0, 383, 0, 132, 384, 384, 429, 386, 0, 95, 429, 429, 429]), (10, [430, 254, 431, 431, 0, 0, 432, 433, 434, 431, 0, 433, 433, 433])]
private def br_3 : List (Nat × List Nat) := [(9, [435, 0, 436, 0, 132, 437, 134, 438, 439, 0, 97, 438, 438, 438]), (4, [440, 441, 424, 442, 0, 0, 0, 443, 444, 424, 98, 445, 446, 408]), (3, [378, 0, 379, 0, 0, 165, 380, 428, 381, 379, 99, 428, 428, 428]), (1, [387, 0, 100, 388, 0, 447, 448, 449, 392, 107, 0, 450, 394, 395]), (2, [396, 0, 0, 101, 217, 397, 398, 451, 399, 0, 104, 451, 451, 451]), (5, [452, 150, 453, 454, 102, 0, 0, 0, 455, 453, 453, 456, 457, 103]), (10, [253, 254, 255, 255, 0, 0, 256, 259, 258, 255, 0, 259, 259, 259]), (7, [0, 458, 278, 459, 458, 278, 458, 0, 281, 460, 278, 403, 404, 0]), (5, [452, 150, 453, 454, 105, 0, 0, 0, 455, 453, 453, 456, 457, 106]), (10, [253, 254, 255, 255, 0, 0, 256, 259, 258, 255, 0, 259, 259, 259]), (7, [0, 458, 278, 459, 458, 278, 458, 0, 281, 460, 278, 403, 404, 0]), (2, [405, 0, 0, 405, 405, 405, 405, 405, 405, 0, 405, 405, 405, 405]), (9, [130, 0, 131, 0, 132, 461, 134, 462, 136, 0, 463, 138, 139, 109]), (12, [0, 375, 464, 286, 375, 375, 375, 0, 465, 464, 288, 464, 0, 464]), (9, [130, 0, 131, 0, 132, 111, 134, 114, 136, 0, 115, 138, 139, 128]), (11, [466, 467, 468, 469, 467, 112, 467, 0, 470, 468, 471, 0, 0, 472]), (4, [473, 474, 475, 476, 0, 0, 0, 477, 478, 475, 384, 113, 479, 406]), (6, [480, 481, 482, 483, 481, 482, 0, 0, 484, 482, 485, 0, 486, 461]), (11, [487, 488, 468, 489, 488, 488, 488, 0, 490, 468, 491, 0, 0, 492]), (4, [440, 441, 493, 442, 0, 0, 0, 317, 444, 493, 116, 126, 127, 408]), (3, [378, 0, 379, 0, 0, 165, 380, 494, 381, 379, 117, 428, 494, 494]), (1, [387, 0, 118, 388, 0, 447, 448, 391, 392, 125, 0, 393, 495, 395]), (2, [396, 0, 0, 119, 217, 397, 398, 496, 399, 0, 122, 451, 496, 496]), (5, [452, 150, 453, 497, 120, 0, 0, 0, 455, 453, 453, 456, 457, 121]), (10, [253, 254, 255, 255, 0, 0, 256, 260, 258, 255, 0, 259, 260, 260]), (7, [0, 498, 278, 499, 498, 278, 498, 0, 281, 500, 278, 501, 404, 0]), (5, [452, 150, 453, 497, 123, 0, 0, 0, 455, 453, 453, 456, 457, 124]), (10, [253, 254, 255, 255, 0, 0, 256, 260, 258, 255, 0, 259, 260, 260]), (7, [0, 498, 278, 499, 498, 278, 498, 0, 281, 500, 278, 501, 404, 0]), (2, [405, 0, 0, 405, 405, 405, 405, 405, 405, 0, 405, 405, 405, 405]), (6, [502, 503, 504, 505, 503, 504, 0, 0, 506, 504, 504, 0, 507, 463]), (11, [508, 509, 510, 511, 509, 510, 509, 0, 512, 510, 510, 0, 0, 513])]
private def br_4 : List (Nat × List Nat) := [(12, [0, 375, 514, 286, 375, 375, 375, 0, 515, 514, 288, 464, 0, 514])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(9378, 7005), (8442, 773), (251, 516), (9386, 6997), (6235, 8868), (8378, 6981), (6267, 8836), (251, 772), (6235, 9892), (8442, 6917), (8442, 4869), (251, 8708), (8434, 781), (8434, 524), (8370, 6989), (8434, 780), (8434, 6925), (8434, 4877), (6483, 8876), (7507, 8876), (8402, 813), (1058, 15325), (8402, 556), (8402, 812), (8402, 1580), (8402, 6957), (8402, 4909), (6226, 9133), (1443, 6748), (7250, 9133), (14418, 941), (7266, 797)]
private def lf_1 : List (Nat × Nat) := [(18, 15341), (1507, 540), (8338, 7021), (7266, 796), (1042, 15341), (8210, 7149), (10386, 877), (82, 9133), (10386, 620), (10386, 876), (1106, 9133), (10386, 4973), (8274, 941), (12434, 2925), (2130, 9133), (12434, 2668), (12434, 2924), (3154, 9133), (10322, 941), (6227, 8876), (1187, 7004), (7251, 8876), (9379, 7004), (50, 773), (50, 516), (1195, 6996), (6490, 8869), (50, 15301), (50, 9093), (50, 772), (6490, 9893), (50, 15237)]
private def lf_2 : List (Nat × Nat) := [(50, 13189), (50, 8965), (50, 261), (6739, 8364), (1195, 6484), (50, 14789), (50, 8581), (50, 260), (6739, 9388), (50, 14725), (50, 12677), (50, 8453), (210, 9005), (9507, 6876), (1186, 7005), (1442, 6749), (1234, 9005), (2258, 9005), (4306, 9005), (467, 8748), (403, 6764), (4499, 2668), (8434, 261), (6995, 8364), (9386, 6485), (8370, 6469), (8434, 260), (6995, 9388), (8434, 6405), (8434, 4357), (9635, 6748), (14674, 685)]
private def lf_3 : List (Nat × Nat) := [(8467, 6764), (9699, 540), (8466, 6893), (8530, 685), (12563, 2668), (10578, 685), (6515, 8844), (7539, 8844), (6258, 9101), (7282, 9101), (14450, 909), (6259, 8844), (7283, 8844), (8434, 773), (8434, 516), (8370, 6981), (6522, 8837), (8434, 772), (8434, 6917), (8434, 4869), (6522, 8709), (6771, 8332), (7027, 8332), (14706, 653), (8402, 1837), (8402, 1836), (8402, 7981), (8402, 5933), (50, 1805), (1026, 15357), (50, 1548), (50, 16333)]
private def lf_4 : List (Nat × Nat) := [(50, 10125), (50, 1804), (50, 16269), (50, 14221), (50, 9997), (8242, 1805), (8242, 1548), (8242, 8141), (8242, 1933), (8242, 1804), (8242, 8077), (8242, 6029), (8242, 773), (8242, 516), (9226, 7141), (8242, 7109), (8242, 901), (8242, 772), (8242, 7045), (8242, 4997), (178, 9997), (6235, 1700), (250, 9989), (242, 9997), (6235, 1956), (2290, 9997), (4338, 9997), (6258, 9997), (1195, 14932), (6266, 8965), (1195, 15188), (7282, 8965)]
private def lf_5 : List (Nat × Nat) := [(14418, 1965), (499, 8716), (1523, 8716), (2547, 8716), (4595, 8716), (1011, 8204), (6258, 8973), (7282, 8973), (243, 8716), (1267, 8716), (2291, 8716), (4339, 8716), (755, 8204), (1195, 14676), (14418, 933), (14450, 901), (14418, 1957), (9442, 797), (9442, 540), (9442, 796), (9442, 6941), (9442, 4893), (18, 781), (18, 524), (18, 15309), (18, 780), (18, 16365), (8346, 7013), (8346, 8037), (8346, 6501), (8378, 6469), (8346, 7525)]
private def lf_6 : List (Nat × Nat) := [(59, 15044), (58, 15301), (314, 15044), (1570, 14813), (1074, 15301), (6203, 8900), (4155, 10948), (8250, 901), (1035, 15044), (1034, 15301), (9410, 572), (1290, 15044), (1538, 14845), (11458, 572), (5131, 10948), (9226, 901), (11, 15044), (10, 15301), (8386, 572), (266, 15044), (514, 14845), (10434, 572), (4107, 10948), (8202, 901), (6258, 9093), (6266, 9093), (7778, 8605), (7282, 9093), (7523, 8860), (8035, 8348), (435, 6732), (8434, 1548)]
private def lf_7 : List (Nat × Nat) := [(7267, 8860), (7530, 8853), (6522, 9861), (6754, 8605), (6499, 8860), (419, 6748), (7011, 8348), (8611, 6748), (6243, 8860), (6506, 8853), (562, 14789), (6770, 8581), (146, 14661), (6267, 644), (250, 8453), (178, 14661), (242, 8453), (6267, 900), (754, 8453), (1266, 8453), (2290, 8453), (4338, 8453), (6258, 8965), (187, 14916), (187, 15172), (1042, 781), (1042, 524), (1042, 15309), (1042, 780), (1042, 773), (1042, 516), (1042, 15333)]
private def lf_8 : List (Nat × Nat) := [(1042, 15301), (1042, 772), (11, 16116), (10, 16373), (8418, 1564), (8386, 1564), (139, 1556), (266, 16116), (2187, 1556), (4107, 12020), (8202, 8181), (1042, 261), (1042, 14821), (1042, 14789), (1042, 260), (210, 10029), (218, 10021), (722, 9517), (2258, 10029), (4306, 10029), (514, 15869), (8218, 7141), (8218, 901), (8218, 8165), (6235, 9124), (6267, 9092), (6235, 10148), (251, 8964), (11426, 861), (11426, 604), (11426, 860), (11426, 4957)]
private def lf_9 : List (Nat × Nat) := [(82, 773), (82, 516), (82, 15269), (82, 15237), (82, 772), (82, 16293), (1122, 797), (1122, 540), (1122, 15261), (1122, 796), (18, 15245), (1042, 15245), (1042, 15237), (114, 1805), (114, 1548), (8378, 8005), (114, 16269), (114, 1804), (1138, 773), (1138, 516), (1106, 15269), (1138, 15237), (1138, 772), (27, 16100), (18, 16357), (26, 16357), (155, 1636), (282, 16100), (10386, 1636), (4123, 12004), (235, 1556), (203, 1556)]
private def lf_10 : List (Nat × Nat) := [(139, 1652), (10370, 1660), (1042, 14725), (8410, 1829), (219, 1572), (10450, 1580), (219, 1828), (8410, 7973), (8410, 5925), (210, 16173), (218, 16165), (722, 15661), (8282, 933), (8314, 901), (8282, 1957), (251, 14852), (251, 15108), (2139, 12964), (2130, 13221), (13474, 2652), (2138, 13221), (2394, 12964), (3154, 13221), (10330, 933), (27, 15076), (18, 15333), (3170, 540), (26, 15333), (155, 2660), (282, 15076), (4123, 2660), (91, 12964)]
private def lf_11 : List (Nat × Nat) := [(82, 13221), (2203, 612), (90, 13221), (346, 12964), (1106, 13221), (10394, 4965), (2171, 12932), (2162, 13189), (2170, 13189), (2426, 12932), (3186, 13189), (10362, 901), (13538, 540), (1042, 13197), (4107, 1556), (1042, 12677), (12498, 1580), (210, 14125), (218, 14117), (722, 13613), (2258, 14125), (91, 13988), (82, 14245), (2203, 1636), (90, 14245), (346, 13988), (10394, 5989), (2139, 13988), (2130, 14245), (4123, 3684), (2138, 14245), (2394, 13988)]
private def lf_12 : List (Nat × Nat) := [(10330, 1957), (251, 12804), (251, 13060)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 129 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 129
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 13 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 26 (extend g_s1 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 33 (extend g_s1 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 39 (extend g_s1 3 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8434) (b := 781) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8434) (b := 524) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 8370) (b := 6989) sub' (by decide)
  · exact sound deg 5 26 _ sub' cert_2
  · exact good_sound (a := 8434) (b := 780) sub' (by decide)
  · exact good_sound (a := 8434) (b := 524) sub' (by decide)
  · exact sound deg 5 33 _ sub' cert_3
  · exact good_sound (a := 8434) (b := 6925) sub' (by decide)
  · exact good_sound (a := 8434) (b := 4877) sub' (by decide)
  · exact sound deg 5 39 _ sub' cert_4

private def g_s2 : Graph := extend g_0 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 47 (extend g_s2 4 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 7

private def g_s4 : Graph := extend g_s3 9 7

private def g_s5 : Graph := extend g_s4 2 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 51 (extend g_s5 5 2) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 59) (b := 15044) sub' (by decide)
  · exact good_sound (a := 50) (b := 15301) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_6
  · exact good_sound (a := 58) (b := 15301) sub' (by decide)
  · exact good_sound (a := 50) (b := 15301) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 314) (b := 15044) sub' (by decide)
  · exact good_sound (a := 1570) (b := 14813) sub' (by decide)
  · exact good_sound (a := 1074) (b := 15301) sub' (by decide)
  · exact good_sound (a := 6203) (b := 8900) sub' (by decide)
  · exact good_sound (a := 4155) (b := 10948) sub' (by decide)
  · exact good_sound (a := 8250) (b := 901) sub' (by decide)

private def g_s6 : Graph := extend g_s4 2 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 62 (extend g_s6 5 2) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 59) (b := 15044) sub' (by decide)
  · exact good_sound (a := 50) (b := 15301) sub' (by decide)
  · exact sound deg 6 62 _ sub' cert_7
  · exact good_sound (a := 58) (b := 15301) sub' (by decide)
  · exact good_sound (a := 50) (b := 15301) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 314) (b := 15044) sub' (by decide)
  · exact good_sound (a := 562) (b := 14789) sub' (by decide)
  · exact good_sound (a := 1074) (b := 15301) sub' (by decide)
  · exact good_sound (a := 6203) (b := 8900) sub' (by decide)
  · exact good_sound (a := 4155) (b := 10948) sub' (by decide)
  · exact good_sound (a := 8250) (b := 901) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 72 (extend g_s4 2 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8434) (b := 261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 9386) (b := 6485) sub' (by decide)
  · exact good_sound (a := 8346) (b := 6501) sub' (by decide)
  · exact good_sound (a := 8378) (b := 6469) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 8434) (b := 260) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8346) (b := 7525) sub' (by decide)
  · exact good_sound (a := 8434) (b := 6405) sub' (by decide)
  · exact good_sound (a := 8434) (b := 4357) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 73 (extend g_s3 9 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8434) (b := 773) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8434) (b := 516) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9386) (b := 6997) sub' (by decide)
  · exact good_sound (a := 8346) (b := 7013) sub' (by decide)
  · exact good_sound (a := 8378) (b := 6981) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 8434) (b := 772) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8346) (b := 8037) sub' (by decide)
  · exact good_sound (a := 8434) (b := 6917) sub' (by decide)
  · exact good_sound (a := 8434) (b := 4869) sub' (by decide)
  · exact sound deg 2 73 _ sub' cert_9

private def g_s7 : Graph := extend g_s2 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 75 (extend g_s7 3 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1042) (b := 781) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 524) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15309) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15309) sub' (by decide)
  · exact good_sound (a := 1042) (b := 780) sub' (by decide)
  · exact good_sound (a := 1042) (b := 524) sub' (by decide)
  · exact sound deg 6 75 _ sub' cert_10
  · exact good_sound (a := 1042) (b := 15309) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15309) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15309) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 85 (extend g_s2 4 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9442) (b := 797) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_5
  · exact good_sound (a := 9442) (b := 540) sub' (by decide)
  · exact good_sound (a := 9442) (b := 540) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 9442) (b := 796) sub' (by decide)
  · exact good_sound (a := 9442) (b := 540) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 9442) (b := 6941) sub' (by decide)
  · exact good_sound (a := 9442) (b := 4893) sub' (by decide)
  · exact sound deg 3 85 _ sub' cert_11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 87 (extend g_0 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 88 (extend g_0 13 9) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 90 (extend g_s8 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 91 (extend g_s8 6 5) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 6 10

private def g_s10 : Graph := extend g_s9 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 98 (extend g_s10 4 10) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27) (b := 16100) sub' (by decide)
  · exact good_sound (a := 18) (b := 16357) sub' (by decide)
  · exact good_sound (a := 1122) (b := 540) sub' (by decide)
  · exact good_sound (a := 26) (b := 16357) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 155) (b := 1636) sub' (by decide)
  · exact good_sound (a := 282) (b := 16100) sub' (by decide)
  · exact good_sound (a := 1122) (b := 540) sub' (by decide)
  · exact sound deg 6 98 _ sub' cert_16
  · exact good_sound (a := 10386) (b := 1636) sub' (by decide)
  · exact good_sound (a := 4123) (b := 12004) sub' (by decide)
  · exact good_sound (a := 8218) (b := 8165) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1138) (b := 773) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1138) (b := 516) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9386) (b := 6997) sub' (by decide)
  · exact good_sound (a := 1106) (b := 15269) sub' (by decide)
  · exact good_sound (a := 8378) (b := 6981) sub' (by decide)
  · exact good_sound (a := 1138) (b := 15237) sub' (by decide)
  · exact good_sound (a := 1138) (b := 772) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 1138) (b := 15237) sub' (by decide)
  · exact good_sound (a := 1138) (b := 15237) sub' (by decide)
  · exact good_sound (a := 1138) (b := 15237) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 108 (extend g_s8 6 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11426) (b := 861) sub' (by decide)
  · exact sound deg 2 90 _ sub' cert_14
  · exact good_sound (a := 11426) (b := 604) sub' (by decide)
  · exact good_sound (a := 11426) (b := 604) sub' (by decide)
  · exact good_sound (a := 11426) (b := 604) sub' (by decide)
  · exact sound deg 5 91 _ sub' cert_15
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 11426) (b := 860) sub' (by decide)
  · exact good_sound (a := 11426) (b := 604) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 11426) (b := 4957) sub' (by decide)
  · exact sound deg 3 108 _ sub' cert_17

private def g_s11 : Graph := extend g_0 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 111 (extend g_s11 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 114 (extend g_s11 9 7) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 116 (extend g_s12 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 126 (extend g_s12 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 127 (extend g_s12 4 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27) (b := 16100) sub' (by decide)
  · exact good_sound (a := 18) (b := 16357) sub' (by decide)
  · exact good_sound (a := 13538) (b := 540) sub' (by decide)
  · exact good_sound (a := 26) (b := 16357) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8346) (b := 8037) sub' (by decide)
  · exact good_sound (a := 282) (b := 16100) sub' (by decide)
  · exact good_sound (a := 13538) (b := 540) sub' (by decide)
  · exact sound deg 6 116 _ sub' cert_20
  · exact sound deg 2 126 _ sub' cert_21
  · exact sound deg 2 127 _ sub' cert_22
  · exact good_sound (a := 8218) (b := 8165) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 128 (extend g_s11 9 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8442) (b := 773) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 251) (b := 516) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9386) (b := 6997) sub' (by decide)
  · exact sound deg 4 111 _ sub' cert_18
  · exact good_sound (a := 8378) (b := 6981) sub' (by decide)
  · exact sound deg 2 114 _ sub' cert_19
  · exact good_sound (a := 251) (b := 772) sub' (by decide)
  · exact absurd rfl hne
  · exact node_12 deg sub'
  · exact good_sound (a := 8442) (b := 6917) sub' (by decide)
  · exact good_sound (a := 8442) (b := 4869) sub' (by decide)
  · exact sound deg 2 128 _ sub' cert_23

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9378) (b := 7005) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 9378) (b := 7005) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 9378) (b := 7005) sub' (by decide)
  · exact sound deg 2 87 _ sub' cert_12
  · exact sound deg 2 88 _ sub' cert_13
  · exact good_sound (a := 9378) (b := 7005) sub' (by decide)
  · exact node_8 deg sub'
  · exact node_11 deg sub'
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30121

theorem PEqualNP.Outside.L_lib_30121 : let N : List (List ℕ) := [[3, 8], [4, 10], [1, 9], [1, 4], [5, 6], [6, 7], [7, 11], [0, 13], [2, 3], [1, 3], [4, 5], [7, 12], [0, 7], [0, 3]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30121.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
