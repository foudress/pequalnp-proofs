import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30167

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 3], [3, 11], [4, 13], [5, 14], [6, 15], [0, 10], [1, 2], [1, 9], [2, 7], [0, 1], [3, 12], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 10 ∧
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
  a.testBit 7 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [106, 1, 107, 0, 0, 108, 103, 107, 109, 110, 104, 107, 0, 111, 105, 112]), (7, [113, 0, 0, 114, 115, 116, 117, 0, 118, 119, 2, 101, 102, 120, 121, 122]), (9, [123, 3, 0, 124, 125, 126, 127, 0, 123, 0, 123, 83, 92, 128, 129, 130]), (10, [0, 0, 131, 132, 133, 134, 135, 4, 136, 137, 0, 138, 139, 140, 141, 142]), (14, [143, 5, 144, 79, 144, 0, 0, 144, 145, 146, 80, 144, 144, 81, 0, 147]), (11, [148, 6, 148, 0, 42, 149, 150, 151, 148, 148, 148, 0, 0, 152, 78, 153]), (8, [154, 0, 7, 155, 156, 157, 158, 24, 0, 0, 154, 41, 159, 160, 161, 162]), (0, [0, 0, 8, 163, 164, 165, 166, 13, 0, 18, 167, 23, 168, 169, 170, 171]), (1, [9, 0, 0, 0, 172, 10, 173, 174, 175, 176, 177, 178, 179, 11, 180, 12]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 183, 184, 185, 186, 187, 181, 188, 0]), (13, [189, 190, 191, 190, 0, 0, 192, 190, 193, 194, 195, 196, 197, 0, 198, 199]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 204, 205, 200, 200, 200, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 211, 212, 213, 214, 215, 209, 216, 0]), (1, [14, 0, 0, 0, 172, 15, 173, 174, 217, 176, 177, 178, 179, 16, 180, 17]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 218, 184, 185, 186, 187, 181, 188, 0]), (13, [189, 190, 191, 190, 0, 0, 192, 190, 219, 194, 195, 196, 197, 0, 198, 199]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 200, 205, 200, 200, 200, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 220, 212, 213, 214, 215, 209, 216, 0]), (1, [19, 0, 0, 0, 172, 20, 221, 174, 222, 176, 223, 178, 179, 21, 180, 22]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 224, 184, 225, 186, 187, 181, 188, 0]), (13, [226, 190, 191, 190, 0, 0, 227, 190, 228, 194, 229, 196, 197, 0, 198, 230]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 231, 205, 200, 200, 200, 0, 206, 207]), (5, [232, 209, 210, 209, 210, 0, 0, 209, 233, 212, 234, 214, 215, 209, 216, 0]), (2, [235, 236, 0, 0, 237, 238, 239, 240, 241, 242, 235, 0, 243, 244, 245, 246]), (0, [0, 0, 25, 163, 164, 165, 166, 30, 0, 35, 167, 40, 168, 169, 170, 171]), (1, [26, 0, 0, 0, 172, 27, 173, 174, 175, 247, 177, 178, 179, 28, 180, 29]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 183, 248, 185, 186, 187, 181, 188, 0]), (13, [189, 190, 191, 190, 0, 0, 192, 190, 193, 249, 195, 196, 197, 0, 198, 199]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 204, 250, 200, 200, 200, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 211, 251, 213, 214, 215, 209, 216, 0]), (1, [31, 0, 0, 0, 172, 32, 173, 174, 217, 252, 177, 178, 179, 33, 180, 34]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 218, 253, 185, 186, 187, 181, 188, 0])]
private def br_1 : List (Nat × List Nat) := [(13, [189, 190, 191, 190, 0, 0, 192, 190, 219, 254, 195, 196, 197, 0, 198, 199]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 200, 200, 200, 200, 200, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 220, 255, 213, 214, 215, 209, 216, 0]), (1, [36, 0, 0, 0, 172, 37, 221, 174, 222, 256, 223, 178, 179, 38, 180, 39]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 224, 253, 225, 186, 187, 181, 188, 0]), (13, [226, 190, 191, 190, 0, 0, 227, 190, 228, 254, 229, 196, 197, 0, 198, 230]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 231, 200, 200, 200, 200, 0, 206, 207]), (5, [232, 209, 210, 209, 210, 0, 0, 209, 233, 255, 234, 214, 215, 209, 216, 0]), (2, [235, 236, 0, 0, 237, 238, 239, 240, 241, 242, 235, 0, 243, 244, 245, 246]), (2, [235, 257, 0, 0, 258, 238, 239, 240, 235, 259, 235, 0, 260, 244, 261, 246]), (8, [262, 0, 43, 263, 264, 265, 266, 60, 0, 0, 262, 77, 267, 268, 269, 270]), (0, [0, 0, 44, 271, 272, 273, 274, 49, 0, 54, 275, 59, 276, 277, 278, 279]), (1, [45, 0, 0, 0, 172, 46, 173, 174, 175, 176, 177, 280, 179, 47, 180, 48]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 183, 184, 281, 186, 282, 181, 188, 0]), (13, [189, 190, 191, 190, 0, 0, 283, 190, 193, 194, 284, 196, 285, 0, 198, 199]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 204, 205, 200, 200, 286, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 211, 212, 287, 214, 288, 209, 216, 0]), (1, [50, 0, 0, 0, 172, 51, 173, 174, 217, 176, 177, 280, 179, 52, 180, 53]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 218, 184, 281, 186, 282, 181, 188, 0]), (13, [189, 190, 191, 190, 0, 0, 283, 190, 219, 194, 284, 196, 285, 0, 198, 199]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 200, 205, 200, 200, 286, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 220, 212, 287, 214, 288, 209, 216, 0]), (1, [55, 0, 0, 0, 172, 56, 221, 174, 222, 176, 223, 280, 179, 57, 180, 58]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 224, 184, 289, 186, 282, 181, 188, 0]), (13, [226, 190, 191, 190, 0, 0, 290, 190, 228, 194, 291, 196, 285, 0, 198, 230]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 231, 205, 200, 200, 286, 0, 206, 207]), (5, [232, 209, 210, 209, 210, 0, 0, 209, 233, 212, 292, 214, 288, 209, 216, 0]), (2, [235, 236, 0, 0, 237, 238, 239, 240, 241, 242, 235, 0, 243, 244, 245, 246]), (0, [0, 0, 61, 271, 272, 273, 274, 66, 0, 71, 275, 76, 276, 277, 278, 279]), (1, [62, 0, 0, 0, 172, 63, 173, 174, 175, 247, 177, 280, 179, 64, 180, 65]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 183, 248, 281, 186, 282, 181, 188, 0]), (13, [189, 190, 191, 190, 0, 0, 283, 190, 193, 249, 284, 196, 285, 0, 198, 199])]
private def br_2 : List (Nat × List Nat) := [(3, [200, 201, 200, 0, 0, 202, 203, 201, 204, 250, 200, 200, 286, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 211, 251, 287, 214, 288, 209, 216, 0]), (1, [67, 0, 0, 0, 172, 68, 173, 174, 217, 252, 177, 280, 179, 69, 180, 70]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 218, 253, 281, 186, 282, 181, 188, 0]), (13, [189, 190, 191, 190, 0, 0, 283, 190, 219, 254, 284, 196, 285, 0, 198, 199]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 200, 200, 200, 200, 286, 0, 206, 207]), (5, [208, 209, 210, 209, 210, 0, 0, 209, 220, 255, 287, 214, 288, 209, 216, 0]), (1, [72, 0, 0, 0, 172, 73, 221, 174, 222, 256, 223, 280, 179, 74, 180, 75]), (15, [0, 181, 182, 181, 182, 181, 0, 181, 224, 253, 289, 186, 282, 181, 188, 0]), (13, [226, 190, 191, 190, 0, 0, 290, 190, 228, 254, 291, 196, 285, 0, 198, 230]), (3, [200, 201, 200, 0, 0, 202, 203, 201, 231, 200, 200, 200, 286, 0, 206, 207]), (5, [232, 209, 210, 209, 210, 0, 0, 209, 233, 255, 292, 214, 288, 209, 216, 0]), (2, [235, 236, 0, 0, 237, 238, 239, 240, 241, 242, 235, 0, 243, 244, 245, 246]), (2, [235, 257, 0, 0, 258, 238, 239, 240, 235, 259, 235, 0, 260, 244, 261, 246]), (4, [293, 294, 295, 294, 0, 0, 296, 294, 297, 298, 299, 295, 300, 301, 0, 302]), (1, [303, 0, 0, 0, 304, 305, 306, 174, 303, 303, 303, 280, 179, 307, 308, 309]), (6, [0, 310, 311, 310, 311, 310, 0, 310, 312, 313, 0, 311, 311, 310, 311, 314]), (1, [315, 0, 0, 0, 304, 316, 317, 174, 315, 315, 318, 280, 179, 82, 308, 319]), (3, [200, 320, 200, 0, 0, 202, 203, 320, 200, 200, 200, 200, 200, 0, 321, 207]), (10, [0, 0, 131, 132, 133, 134, 135, 84, 322, 323, 0, 138, 139, 140, 141, 142]), (2, [324, 325, 0, 0, 85, 326, 89, 240, 327, 328, 90, 0, 329, 330, 91, 331]), (14, [332, 333, 333, 86, 333, 0, 0, 333, 334, 335, 87, 336, 337, 88, 0, 338]), (1, [339, 0, 0, 0, 304, 340, 341, 174, 339, 339, 339, 280, 179, 342, 308, 343]), (6, [0, 344, 344, 344, 345, 344, 0, 344, 346, 347, 0, 348, 349, 344, 345, 350]), (3, [351, 320, 352, 0, 0, 353, 354, 320, 351, 351, 351, 351, 351, 0, 355, 356]), (14, [143, 239, 336, 239, 239, 0, 0, 239, 145, 146, 357, 358, 359, 360, 0, 147]), (6, [0, 361, 362, 361, 361, 361, 0, 361, 312, 313, 0, 363, 364, 365, 366, 367]), (4, [293, 368, 369, 368, 0, 0, 370, 368, 297, 298, 371, 372, 373, 374, 0, 302]), (10, [0, 0, 131, 132, 133, 134, 135, 93, 375, 376, 0, 138, 139, 140, 141, 142]), (11, [377, 378, 378, 0, 94, 379, 98, 378, 380, 381, 99, 0, 0, 382, 100, 383]), (14, [384, 385, 385, 95, 385, 0, 0, 385, 386, 387, 96, 385, 336, 97, 0, 388]), (1, [389, 0, 0, 0, 304, 390, 391, 174, 389, 389, 389, 280, 179, 392, 308, 393])]
private def br_3 : List (Nat × List Nat) := [(6, [0, 394, 394, 394, 395, 394, 0, 394, 396, 397, 0, 398, 399, 394, 395, 400]), (3, [401, 320, 402, 0, 0, 403, 404, 320, 401, 401, 401, 405, 401, 0, 406, 407]), (14, [143, 150, 336, 150, 150, 0, 0, 150, 145, 146, 408, 336, 409, 410, 0, 147]), (6, [0, 411, 362, 411, 411, 411, 0, 411, 312, 313, 0, 362, 412, 413, 414, 415]), (4, [293, 294, 369, 294, 0, 0, 296, 294, 297, 298, 299, 369, 300, 301, 0, 302]), (2, [324, 416, 0, 0, 417, 326, 418, 419, 327, 328, 416, 0, 420, 330, 421, 331]), (11, [377, 422, 423, 0, 424, 379, 425, 423, 380, 381, 422, 0, 0, 382, 426, 383]), (14, [143, 427, 336, 427, 427, 0, 0, 427, 145, 146, 428, 336, 336, 429, 0, 147]), (6, [0, 430, 362, 430, 430, 430, 0, 430, 312, 313, 0, 362, 362, 431, 432, 433]), (4, [293, 434, 369, 434, 0, 0, 435, 434, 297, 298, 436, 369, 369, 437, 0, 302])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(7045, 58490), (6276, 58747), (39845, 25690), (7044, 58491), (6788, 58747), (48037, 17498), (39813, 25722), (897, 64638), (1017, 7174), (1009, 7174), (993, 7174), (961, 7174), (896, 64639), (640, 64895), (9201, 7174), (17377, 7174), (33665, 31870), (6278, 1793), (6278, 59257), (6278, 51057), (6278, 34657), (6278, 1857), (6278, 59249), (6278, 51041), (6278, 34625), (41131, 23636), (6278, 58488), (41135, 17488), (6278, 33888), (32959, 1088), (41131, 24404), (41131, 24148)]
private def lf_1 : List (Nat × Nat) := [(41135, 23632), (41135, 21584), (6278, 58480), (32959, 17472), (6278, 33856), (23445, 42090), (22676, 42859), (23444, 42091), (23188, 42347), (56213, 9322), (16538, 3845), (16538, 36709), (16538, 3909), (2180, 59259), (16538, 44901), (16538, 36677), (2182, 1281), (2182, 58745), (2182, 50545), (2182, 34145), (2182, 1345), (2182, 62841), (2182, 58737), (2182, 50529), (2182, 34113), (2182, 58489), (2182, 50289), (2182, 33889), (2182, 1089), (2182, 1025), (2182, 62585), (2182, 58481)]
private def lf_2 : List (Nat × Nat) := [(2182, 50273), (2182, 33857), (16530, 49005), (32957, 1090), (130, 65405), (386, 64637), (642, 64893), (253, 1026), (2178, 59261), (4226, 61309), (16514, 49021), (41130, 24405), (32956, 1795), (41386, 23637), (41642, 23893), (22741, 42026), (35004, 1795), (37052, 1795), (49340, 1795), (8333, 33890), (8330, 57205), (8332, 34659), (39093, 9290), (8586, 56437), (8842, 56693), (6389, 9226), (10380, 34659), (12428, 34659), (24714, 40821), (41101, 1122), (24722, 7949), (138, 57205)]
private def lf_3 : List (Nat × Nat) := [(24722, 40813), (24722, 8013), (394, 56437), (650, 56693), (16522, 40821), (24722, 40781), (189, 33858), (8362, 24405), (188, 34627), (8618, 23637), (8874, 23893), (22741, 9258), (2236, 34627), (4284, 34627), (16572, 34627), (253, 1794), (33212, 1027), (8588, 33891), (444, 33859), (33213, 1090), (386, 65149), (509, 1026), (41386, 24149), (22997, 42026), (8589, 33890), (39349, 9290), (8586, 56949), (6645, 9226), (41357, 1122), (394, 56949), (445, 33858), (8618, 24149)]
private def lf_4 : List (Nat × Nat) := [(22997, 9258), (16538, 1797), (134, 64633), (16534, 48233), (16538, 34661), (16538, 1861), (132, 65403), (390, 64633), (646, 64633), (4230, 60537), (16538, 42853), (16518, 48249), (16538, 34629), (642, 64637), (41642, 23637), (8842, 56437), (650, 56437), (8874, 23637), (253, 1538), (33468, 1283), (8844, 34147), (700, 34115), (509, 1538), (134, 64889), (16534, 48489), (646, 64889), (4230, 60793), (16518, 48505), (16542, 1281), (6278, 58745), (6278, 50545), (16542, 34145)]
private def lf_5 : List (Nat × Nat) := [(16542, 1345), (18582, 46441), (16542, 42337), (6278, 50529), (16542, 34113), (6278, 58489), (6278, 50289), (16542, 33889), (16542, 1089), (16542, 1025), (18582, 46185), (16542, 42081), (6278, 50273), (16542, 33857), (6274, 59261), (18645, 42026), (45226, 20309), (34997, 9290), (2293, 9226), (12426, 53109), (4234, 53109), (18645, 9258), (12458, 20309), (18901, 42026), (35253, 9290), (2549, 9226), (18901, 9258), (7061, 42090), (154, 53093), (6292, 42859), (52133, 9306), (7060, 42091)]
private def lf_6 : List (Nat × Nat) := [(6804, 42347), (19429, 9242), (4250, 53093), (8346, 53093), (39829, 9322), (16540, 1795), (41901, 17490), (16540, 34659), (16540, 1859), (16540, 42851), (33725, 17474), (16540, 34627), (8426, 24341), (22740, 42795), (23508, 42027), (23252, 42283), (41194, 24341), (24732, 1795), (24732, 34659), (33725, 1090), (1021, 1026), (24732, 34627), (138, 65397), (39861, 17482), (41135, 24400), (41135, 24144), (901, 58490), (134, 65401), (33701, 25690), (900, 58491), (644, 58747), (4230, 61305)]
private def lf_7 : List (Nat × Nat) := [(41893, 17498), (33669, 25722), (17301, 42090), (16534, 49001), (17300, 42091), (17044, 42347), (22676, 42347), (20630, 44905), (50069, 9322), (16540, 7939), (16540, 40803), (16540, 8003), (16540, 48995), (16540, 40771), (8430, 24337), (16598, 48937), (17364, 42027), (17108, 42283), (10474, 18197), (20694, 44841), (41198, 24337), (24726, 7945), (142, 65393), (24726, 40809), (24726, 8009), (33717, 17482), (24726, 40777), (965, 25626), (18586, 1861), (20634, 1861), (24730, 1861), (250, 1797)]
private def lf_8 : List (Nat × Nat) := [(22740, 42283), (2298, 1797), (4346, 1797), (8442, 1797), (16634, 1797), (33018, 1797), (154, 51045), (6292, 42347), (50085, 9306), (17381, 9242), (2202, 51045), (4250, 51045), (8346, 51045), (41135, 22352), (41135, 22096), (2949, 58490), (2182, 63353), (35749, 25690), (2948, 58491), (2692, 58747), (43941, 17498), (35717, 25722), (19349, 42090), (18582, 46953), (19348, 42091), (19092, 42347), (52117, 9322), (16540, 5891), (16540, 38755), (16540, 5955), (16540, 46947), (16540, 38723)]
private def lf_9 : List (Nat × Nat) := [(8430, 22289), (18646, 46889), (19412, 42027), (19156, 42283), (10478, 22289), (12522, 20245), (41198, 22289), (26774, 5897), (142, 63345), (26774, 38761), (26774, 5961), (2190, 63345), (35765, 17482), (26774, 38729), (3013, 25626), (20634, 3909), (24730, 3909), (250, 3845), (4346, 3845), (8442, 3845), (16634, 3845), (33018, 3845), (3065, 1030), (43945, 17494), (35769, 1094), (132, 58747), (3065, 5126), (35769, 17478), (5113, 3078), (2180, 58747), (45993, 19542), (37817, 3142)]
private def lf_10 : List (Nat × Nat) := [(37817, 19526), (16538, 8005), (7109, 25626), (24730, 8005), (250, 7941), (8442, 7941), (16634, 7941), (33018, 7941), (154, 57189), (56229, 9306), (23525, 9242), (8346, 57189)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 106 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 106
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

private def g_s1 : Graph := extend g_0 12 1

private def g_s2 : Graph := extend g_s1 7 10

private def g_s3 : Graph := extend g_s2 9 1

private def g_s4 : Graph := extend g_s3 10 7

private def g_s5 : Graph := extend g_s4 14 1

private def g_s6 : Graph := extend g_s5 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 7 (extend g_s6 8 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 24 (extend g_s6 8 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 41 (extend g_s6 8 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2182) (b := 1281) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 7 _ sub' cert_0
  · exact good_sound (a := 2182) (b := 58745) sub' (by decide)
  · exact good_sound (a := 2182) (b := 50545) sub' (by decide)
  · exact good_sound (a := 2182) (b := 34145) sub' (by decide)
  · exact good_sound (a := 2182) (b := 1345) sub' (by decide)
  · exact sound deg 4 24 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2182) (b := 1281) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_2
  · exact good_sound (a := 2182) (b := 62841) sub' (by decide)
  · exact good_sound (a := 2182) (b := 58737) sub' (by decide)
  · exact good_sound (a := 2182) (b := 50529) sub' (by decide)
  · exact good_sound (a := 2182) (b := 34113) sub' (by decide)

private def g_s7 : Graph := extend g_s5 11 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 43 (extend g_s7 8 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 60 (extend g_s7 8 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 77 (extend g_s7 8 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16542) (b := 1281) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 43 _ sub' cert_3
  · exact good_sound (a := 6278) (b := 58745) sub' (by decide)
  · exact good_sound (a := 6278) (b := 50545) sub' (by decide)
  · exact good_sound (a := 16542) (b := 34145) sub' (by decide)
  · exact good_sound (a := 16542) (b := 1345) sub' (by decide)
  · exact sound deg 4 60 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16542) (b := 1281) sub' (by decide)
  · exact sound deg 2 77 _ sub' cert_5
  · exact good_sound (a := 18582) (b := 46441) sub' (by decide)
  · exact good_sound (a := 16542) (b := 42337) sub' (by decide)
  · exact good_sound (a := 6278) (b := 50529) sub' (by decide)
  · exact good_sound (a := 16542) (b := 34113) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 78 (extend g_s5 11 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16538) (b := 3845) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 16538) (b := 3845) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 16538) (b := 36709) sub' (by decide)
  · exact good_sound (a := 16538) (b := 3909) sub' (by decide)
  · exact good_sound (a := 2180) (b := 59259) sub' (by decide)
  · exact good_sound (a := 16538) (b := 3845) sub' (by decide)
  · exact good_sound (a := 16538) (b := 3845) sub' (by decide)
  · exact good_sound (a := 16538) (b := 3845) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16538) (b := 44901) sub' (by decide)
  · exact sound deg 2 78 _ sub' cert_6
  · exact good_sound (a := 16538) (b := 36677) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 79 (extend g_s4 14 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 80 (extend g_s4 14 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 81 (extend g_s4 14 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23445) (b := 42090) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 22676) (b := 42859) sub' (by decide)
  · exact sound deg 2 79 _ sub' cert_7
  · exact good_sound (a := 22676) (b := 42859) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22676) (b := 42859) sub' (by decide)
  · exact good_sound (a := 23444) (b := 42091) sub' (by decide)
  · exact good_sound (a := 23188) (b := 42347) sub' (by decide)
  · exact sound deg 2 80 _ sub' cert_8
  · exact good_sound (a := 22676) (b := 42859) sub' (by decide)
  · exact good_sound (a := 22676) (b := 42859) sub' (by decide)
  · exact sound deg 3 81 _ sub' cert_9
  · exact absurd rfl hne
  · exact good_sound (a := 56213) (b := 9322) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 41131) (b := 23636) sub' (by decide)
  · exact good_sound (a := 6278) (b := 58488) sub' (by decide)
  · exact good_sound (a := 41135) (b := 17488) sub' (by decide)
  · exact good_sound (a := 6278) (b := 33888) sub' (by decide)
  · exact good_sound (a := 32959) (b := 1088) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 41131) (b := 24404) sub' (by decide)
  · exact good_sound (a := 41131) (b := 24148) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 41135) (b := 23632) sub' (by decide)
  · exact good_sound (a := 41135) (b := 21584) sub' (by decide)
  · exact good_sound (a := 6278) (b := 58480) sub' (by decide)
  · exact good_sound (a := 32959) (b := 17472) sub' (by decide)
  · exact good_sound (a := 6278) (b := 33856) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 83 (extend g_s2 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 92 (extend g_s2 9 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6278) (b := 1793) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 6278) (b := 59257) sub' (by decide)
  · exact good_sound (a := 6278) (b := 51057) sub' (by decide)
  · exact good_sound (a := 6278) (b := 34657) sub' (by decide)
  · exact good_sound (a := 6278) (b := 1857) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6278) (b := 1793) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6278) (b := 1793) sub' (by decide)
  · exact sound deg 5 83 _ sub' cert_10
  · exact sound deg 5 92 _ sub' cert_11
  · exact good_sound (a := 6278) (b := 59249) sub' (by decide)
  · exact good_sound (a := 6278) (b := 51041) sub' (by decide)
  · exact good_sound (a := 6278) (b := 34625) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 101 (extend g_s1 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 102 (extend g_s1 7 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1017) (b := 7174) sub' (by decide)
  · exact good_sound (a := 1009) (b := 7174) sub' (by decide)
  · exact good_sound (a := 993) (b := 7174) sub' (by decide)
  · exact good_sound (a := 961) (b := 7174) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 896) (b := 64639) sub' (by decide)
  · exact good_sound (a := 640) (b := 64895) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 2 101 _ sub' cert_12
  · exact sound deg 2 102 _ sub' cert_13
  · exact good_sound (a := 9201) (b := 7174) sub' (by decide)
  · exact good_sound (a := 17377) (b := 7174) sub' (by decide)
  · exact good_sound (a := 33665) (b := 31870) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 103 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 104 (extend g_0 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 105 (extend g_0 12 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7045) (b := 58490) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 6276) (b := 58747) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39845) (b := 25690) sub' (by decide)
  · exact sound deg 2 103 _ sub' cert_14
  · exact good_sound (a := 6276) (b := 58747) sub' (by decide)
  · exact good_sound (a := 7044) (b := 58491) sub' (by decide)
  · exact good_sound (a := 6788) (b := 58747) sub' (by decide)
  · exact sound deg 2 104 _ sub' cert_15
  · exact good_sound (a := 6276) (b := 58747) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 48037) (b := 17498) sub' (by decide)
  · exact sound deg 2 105 _ sub' cert_16
  · exact good_sound (a := 39813) (b := 25722) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30167

theorem PEqualNP.Outside.L_lib_30167 : let N : List (List ℕ) := [[1, 8], [2, 3], [3, 11], [4, 13], [5, 14], [6, 15], [0, 10], [1, 2], [1, 9], [2, 7], [0, 1], [3, 12], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30167.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
