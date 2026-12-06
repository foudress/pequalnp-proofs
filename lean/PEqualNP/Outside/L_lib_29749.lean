import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29749

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[12, 13], [6, 15], [7, 8], [4, 10], [0, 11], [1, 6], [2, 3], [3, 8, 9], [3, 4, 9], [3, 4], [0, 4], [0, 5], [5, 13, 14], [1, 5, 14], [1, 5], [2, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [0, 106, 106, 1, 106, 0, 40, 106, 106, 106, 90, 0, 107, 108, 109, 106]), (4, [0, 110, 110, 2, 0, 11, 20, 110, 110, 110, 27, 0, 111, 112, 113, 110]), (14, [114, 0, 3, 115, 4, 0, 116, 117, 118, 119, 120, 121, 114, 122, 0, 6]), (6, [123, 124, 0, 0, 125, 123, 0, 126, 127, 128, 129, 130, 123, 131, 132, 124]), (10, [0, 133, 133, 133, 0, 134, 133, 133, 133, 133, 0, 135, 136, 137, 5, 133]), (6, [138, 139, 0, 0, 140, 138, 0, 141, 142, 143, 129, 144, 138, 145, 132, 139]), (6, [123, 146, 0, 0, 147, 123, 0, 148, 149, 150, 129, 130, 123, 131, 132, 7]), (1, [8, 0, 151, 152, 152, 153, 0, 154, 155, 156, 152, 152, 157, 158, 159, 0]), (5, [160, 0, 161, 162, 163, 0, 0, 164, 165, 166, 167, 168, 160, 169, 170, 9]), (9, [171, 172, 172, 0, 0, 171, 10, 172, 172, 0, 173, 174, 171, 175, 176, 172]), (15, [177, 178, 0, 179, 179, 177, 0, 180, 181, 182, 179, 179, 177, 183, 184, 0]), (14, [114, 0, 12, 115, 13, 0, 116, 117, 118, 119, 120, 185, 114, 122, 0, 15]), (6, [123, 124, 0, 0, 125, 123, 0, 126, 127, 128, 129, 186, 123, 131, 132, 124]), (10, [0, 133, 133, 133, 0, 134, 133, 133, 133, 133, 0, 135, 136, 137, 14, 133]), (6, [138, 139, 0, 0, 140, 138, 0, 141, 142, 143, 129, 187, 138, 145, 132, 139]), (6, [123, 146, 0, 0, 147, 123, 0, 148, 149, 150, 129, 188, 123, 131, 132, 16]), (1, [17, 0, 151, 152, 152, 153, 0, 154, 155, 156, 152, 152, 157, 158, 159, 0]), (5, [160, 0, 161, 162, 163, 0, 0, 164, 165, 166, 167, 189, 160, 169, 170, 18]), (9, [171, 172, 172, 0, 0, 171, 19, 172, 172, 0, 173, 190, 171, 175, 176, 172]), (15, [177, 178, 0, 179, 179, 177, 0, 180, 181, 182, 179, 179, 177, 183, 184, 0]), (5, [160, 0, 21, 191, 23, 0, 0, 192, 193, 194, 167, 168, 160, 169, 170, 25]), (6, [123, 161, 0, 0, 195, 123, 0, 196, 197, 198, 129, 22, 123, 199, 200, 161]), (14, [114, 0, 186, 201, 202, 0, 116, 203, 204, 205, 120, 121, 114, 122, 0, 188]), (10, [0, 206, 206, 206, 0, 24, 206, 206, 206, 206, 0, 207, 208, 209, 210, 206]), (14, [114, 0, 211, 115, 134, 0, 116, 117, 212, 213, 120, 185, 114, 122, 0, 214]), (9, [171, 172, 172, 0, 0, 171, 26, 172, 172, 0, 173, 174, 171, 175, 176, 172]), (15, [177, 178, 0, 179, 179, 177, 0, 180, 181, 215, 179, 179, 177, 183, 184, 0]), (3, [216, 28, 29, 0, 0, 216, 216, 217, 218, 219, 0, 220, 216, 221, 222, 34]), (14, [114, 0, 223, 115, 224, 0, 116, 117, 225, 226, 120, 121, 114, 122, 0, 227]), (6, [123, 30, 0, 0, 228, 123, 0, 229, 230, 231, 129, 130, 123, 131, 132, 31]), (5, [160, 0, 232, 162, 233, 0, 0, 232, 234, 235, 167, 168, 160, 169, 170, 236]), (5, [160, 0, 232, 162, 233, 0, 0, 232, 234, 235, 167, 168, 160, 169, 170, 32])]
private def br_1 : List (Nat × List Nat) := [(9, [171, 172, 172, 0, 0, 171, 33, 172, 172, 0, 173, 174, 171, 175, 176, 172]), (15, [177, 237, 0, 179, 238, 177, 0, 239, 240, 241, 238, 179, 177, 242, 243, 0]), (14, [114, 0, 223, 115, 224, 0, 116, 117, 225, 226, 120, 121, 114, 122, 0, 35]), (6, [123, 244, 0, 0, 228, 123, 0, 229, 230, 231, 129, 130, 123, 131, 132, 36]), (1, [37, 0, 151, 152, 152, 153, 0, 154, 155, 156, 152, 152, 157, 158, 159, 0]), (5, [160, 0, 161, 162, 233, 0, 0, 164, 234, 235, 167, 168, 160, 169, 170, 38]), (9, [171, 172, 172, 0, 0, 171, 39, 172, 172, 0, 173, 174, 171, 175, 176, 172]), (15, [177, 178, 0, 179, 179, 177, 0, 245, 181, 246, 179, 179, 177, 183, 184, 0]), (4, [0, 110, 110, 41, 0, 48, 71, 110, 110, 110, 81, 0, 111, 112, 113, 110]), (5, [160, 0, 42, 247, 43, 0, 0, 248, 249, 250, 167, 168, 160, 169, 170, 45]), (6, [251, 161, 0, 0, 252, 251, 0, 253, 254, 255, 256, 257, 251, 199, 200, 161]), (10, [0, 206, 206, 206, 0, 44, 206, 206, 206, 206, 0, 207, 208, 209, 210, 206]), (14, [114, 0, 211, 115, 134, 0, 116, 117, 212, 213, 120, 185, 114, 122, 0, 214]), (6, [251, 258, 0, 0, 259, 251, 0, 260, 261, 262, 256, 130, 251, 263, 264, 46]), (9, [171, 172, 172, 0, 0, 171, 47, 172, 172, 0, 173, 174, 171, 175, 176, 172]), (15, [177, 178, 0, 265, 265, 177, 0, 266, 267, 268, 265, 269, 177, 183, 184, 0]), (14, [114, 0, 49, 115, 58, 0, 116, 117, 118, 119, 120, 185, 114, 122, 0, 60]), (9, [270, 172, 172, 0, 0, 50, 53, 172, 172, 0, 271, 272, 270, 175, 176, 172]), (5, [160, 0, 273, 247, 51, 0, 0, 274, 275, 276, 167, 52, 160, 169, 170, 171]), (10, [0, 206, 206, 206, 0, 211, 206, 206, 206, 206, 0, 207, 208, 209, 210, 206]), (10, [0, 277, 277, 277, 0, 278, 277, 277, 277, 277, 0, 278, 279, 280, 281, 277]), (15, [54, 178, 0, 282, 283, 284, 0, 285, 286, 287, 288, 289, 290, 183, 184, 0]), (5, [160, 0, 55, 291, 292, 0, 0, 293, 294, 250, 167, 295, 160, 169, 170, 177]), (10, [0, 296, 56, 296, 0, 211, 296, 297, 298, 299, 0, 300, 301, 302, 303, 296]), (6, [304, 161, 0, 0, 252, 304, 0, 305, 306, 307, 57, 257, 304, 199, 200, 161]), (3, [308, 309, 308, 0, 0, 308, 309, 308, 310, 311, 0, 312, 308, 313, 314, 315]), (10, [0, 133, 133, 133, 0, 134, 133, 133, 133, 133, 0, 135, 136, 137, 59, 133]), (5, [316, 0, 303, 247, 210, 0, 0, 248, 317, 318, 167, 281, 316, 319, 170, 320]), (9, [321, 172, 172, 0, 0, 61, 65, 172, 172, 0, 322, 190, 321, 175, 176, 172]), (15, [323, 178, 0, 324, 325, 62, 0, 326, 327, 182, 328, 329, 323, 183, 184, 0]), (5, [160, 0, 273, 247, 63, 0, 0, 274, 275, 276, 167, 64, 160, 169, 170, 177]), (10, [0, 206, 206, 206, 0, 214, 206, 206, 206, 206, 0, 207, 208, 209, 210, 206])]
private def br_2 : List (Nat × List Nat) := [(10, [0, 277, 277, 277, 0, 330, 277, 277, 277, 277, 0, 330, 279, 280, 281, 277]), (1, [66, 0, 331, 332, 333, 334, 0, 335, 336, 337, 338, 339, 340, 341, 342, 0]), (15, [323, 178, 0, 343, 344, 67, 0, 345, 346, 182, 328, 329, 323, 183, 184, 0]), (5, [160, 0, 68, 291, 292, 0, 0, 293, 294, 250, 167, 295, 160, 169, 170, 177]), (10, [0, 296, 69, 296, 0, 214, 296, 297, 298, 299, 0, 300, 301, 302, 303, 296]), (6, [304, 161, 0, 0, 252, 304, 0, 305, 306, 307, 70, 257, 304, 199, 200, 161]), (3, [308, 309, 308, 0, 0, 308, 309, 308, 310, 311, 0, 312, 308, 313, 314, 315]), (5, [160, 0, 72, 247, 77, 0, 0, 248, 249, 250, 167, 168, 160, 169, 170, 79]), (9, [273, 172, 273, 0, 0, 273, 73, 273, 347, 0, 348, 349, 273, 350, 351, 352]), (10, [0, 296, 74, 296, 0, 76, 296, 297, 298, 299, 0, 300, 301, 302, 303, 296]), (6, [304, 161, 0, 0, 252, 304, 0, 305, 306, 307, 75, 257, 304, 199, 200, 161]), (3, [308, 309, 308, 0, 0, 308, 309, 308, 310, 311, 0, 353, 308, 313, 314, 315]), (14, [114, 0, 211, 354, 134, 0, 116, 355, 212, 213, 120, 185, 114, 122, 0, 214]), (10, [0, 206, 206, 206, 0, 78, 206, 206, 206, 206, 0, 207, 208, 209, 210, 206]), (14, [114, 0, 211, 115, 134, 0, 116, 117, 212, 213, 120, 185, 114, 122, 0, 214]), (9, [171, 172, 172, 0, 0, 171, 80, 172, 172, 0, 173, 174, 171, 175, 176, 172]), (15, [177, 178, 0, 356, 357, 177, 0, 358, 359, 268, 360, 269, 177, 183, 184, 0]), (3, [216, 82, 83, 0, 0, 216, 216, 217, 218, 219, 0, 220, 216, 221, 222, 86]), (5, [160, 0, 309, 247, 233, 0, 0, 248, 234, 235, 167, 168, 160, 169, 170, 361]), (5, [160, 0, 84, 247, 233, 0, 0, 248, 234, 235, 167, 168, 160, 169, 170, 85]), (6, [251, 232, 0, 0, 308, 251, 0, 362, 363, 364, 308, 365, 251, 366, 367, 232]), (15, [177, 237, 0, 368, 238, 177, 0, 239, 240, 241, 238, 269, 177, 242, 243, 0]), (5, [160, 0, 309, 247, 233, 0, 0, 248, 234, 235, 167, 168, 160, 169, 170, 87]), (6, [251, 236, 0, 0, 228, 251, 0, 229, 230, 231, 369, 130, 251, 263, 264, 88]), (9, [171, 172, 172, 0, 0, 171, 89, 172, 172, 0, 173, 174, 171, 175, 176, 172]), (15, [177, 178, 0, 265, 370, 177, 0, 245, 267, 246, 370, 269, 177, 183, 184, 0]), (3, [371, 91, 92, 0, 0, 371, 371, 372, 373, 374, 0, 97, 371, 375, 376, 99]), (14, [114, 0, 223, 115, 224, 0, 116, 117, 225, 226, 120, 377, 114, 122, 0, 227]), (6, [123, 93, 0, 0, 228, 123, 0, 229, 230, 231, 369, 378, 123, 131, 132, 94]), (5, [160, 0, 232, 162, 233, 0, 0, 232, 234, 235, 379, 380, 160, 169, 170, 236]), (5, [160, 0, 232, 162, 233, 0, 0, 232, 234, 235, 379, 380, 160, 169, 170, 95]), (14, [114, 0, 381, 382, 224, 0, 116, 381, 225, 226, 120, 377, 114, 122, 0, 96])]
private def br_3 : List (Nat × List Nat) := [(15, [177, 237, 0, 383, 384, 177, 0, 385, 386, 387, 384, 384, 177, 242, 243, 0]), (14, [114, 0, 388, 115, 389, 0, 116, 117, 390, 391, 120, 98, 114, 122, 0, 392]), (4, [0, 110, 110, 121, 0, 185, 121, 110, 110, 110, 220, 0, 111, 112, 113, 110]), (14, [114, 0, 223, 115, 224, 0, 116, 117, 225, 226, 120, 377, 114, 122, 0, 100]), (6, [123, 244, 0, 0, 228, 123, 0, 229, 230, 231, 369, 378, 123, 131, 132, 101]), (1, [102, 0, 151, 152, 393, 153, 0, 154, 155, 156, 393, 393, 157, 158, 159, 0]), (5, [160, 0, 161, 162, 233, 0, 0, 164, 234, 235, 379, 380, 160, 169, 170, 103]), (9, [171, 172, 172, 0, 0, 171, 104, 172, 172, 0, 322, 105, 171, 175, 176, 172]), (15, [177, 178, 0, 179, 394, 177, 0, 245, 181, 246, 394, 394, 177, 183, 184, 0]), (4, [0, 110, 110, 174, 0, 190, 174, 110, 110, 110, 174, 0, 111, 112, 113, 110])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(5225, 35734), (9321, 56214), (5225, 60310), (5225, 52118), (5225, 33686), (9321, 54166), (5225, 58262), (5225, 50070), (20481, 36862), (29705, 35830), (29769, 35766), (29833, 35702), (29961, 35574), (30217, 35318), (29697, 35838), (30721, 34782), (28673, 36862), (4193, 36766), (28829, 32834), (29837, 34930), (29965, 35570), (29837, 35698), (29837, 35442), (5217, 35742), (6241, 34718), (12385, 36766), (20577, 36766), (28689, 34766), (28689, 34798), (28689, 36846), (24593, 38894), (20497, 42990)]
private def lf_1 : List (Nat × Nat) := [(4193, 53150), (28689, 32834), (4209, 51086), (4849, 50446), (4465, 50830), (4721, 50574), (6241, 51102), (12385, 53150), (61597, 66), (62605, 2162), (62733, 2802), (62605, 2930), (62605, 2674), (36961, 3998), (36961, 3098), (61505, 34), (36961, 3994), (36961, 3866), (36961, 3610), (41057, 20482), (36961, 24578), (36961, 16386), (4129, 36830), (4285, 32834), (4153, 32834), (4145, 32834), (4281, 32834), (4401, 32834), (4657, 32834), (5153, 35806), (6177, 34782), (12321, 36830)]
private def lf_2 : List (Nat × Nat) := [(20513, 36830), (37541, 3162), (4217, 33670), (38821, 2138), (39845, 1114), (4217, 58246), (4217, 50054), (36897, 4062), (4837, 32770), (4837, 35866), (4965, 35994), (4837, 36122), (62985, 2550), (4837, 57346), (4837, 49154), (30721, 34814), (28829, 34914), (6241, 51086), (61597, 2146), (6177, 32834), (64389, 1146), (5161, 33750), (5289, 33622), (5417, 33494), (5673, 33238), (5293, 32850), (5421, 33490), (5293, 33618), (5293, 33362), (4285, 57410), (4285, 49218), (28697, 34914)]
private def lf_3 : List (Nat × Nat) := [(28689, 34914), (28825, 34914), (28945, 34914), (29201, 34914), (4145, 34766), (4145, 36814), (8241, 55246), (4145, 59342), (4145, 51150), (29077, 33898), (28945, 34542), (29201, 34286), (61845, 1130), (38441, 470), (4201, 34710), (4329, 34582), (4457, 34454), (4713, 34198), (6249, 34710), (12393, 34710), (20585, 34710), (29077, 32842), (28689, 33742), (28945, 33486), (29201, 33230), (61845, 74), (4209, 33678), (4849, 33038), (4465, 33422), (4721, 33166), (4269, 32834), (4145, 33742)]
private def lf_4 : List (Nat × Nat) := [(4401, 33486), (4657, 33230), (37037, 66), (4333, 32770), (4333, 33810), (4461, 34450), (4333, 34578), (4333, 34322), (4333, 57346), (4333, 49154), (61581, 66), (4469, 33418), (4597, 33290), (5161, 35798), (5289, 35670), (5417, 35542), (5673, 35286), (4193, 34718), (5293, 34898), (5421, 35538), (5293, 35666), (5293, 35410), (5217, 33694), (4285, 34882), (37053, 66), (38061, 2130), (38189, 2770), (38061, 2898), (38061, 2642), (12385, 34718), (20577, 34718), (4837, 33818)]
private def lf_5 : List (Nat × Nat) := [(4965, 33946), (4837, 34074), (38441, 2518), (38945, 2014), (29317, 35962), (30597, 34938), (31621, 33914), (4773, 35930), (4769, 36190), (4897, 36062), (4641, 36318), (6177, 34766), (29077, 35946), (10273, 55246), (6177, 59342), (6177, 51150), (29637, 35898), (29837, 34866), (28829, 32802), (29965, 35506), (29837, 35634), (29837, 35378), (29637, 35890), (28829, 34850), (8933, 53250), (4153, 33734), (4145, 33734), (4281, 33606), (4401, 33478), (6177, 33734), (4533, 33866), (4405, 34506)]
private def lf_6 : List (Nat × Nat) := [(4789, 34122), (4533, 34378), (4533, 35914), (8629, 54346), (4533, 58442), (4533, 50250), (4193, 34702), (4405, 33474), (4285, 33602), (4285, 33346), (4269, 35922), (4533, 32842), (4525, 35922), (4781, 35922), (4533, 34890), (12461, 35922), (20653, 35922), (37037, 3154), (4129, 53214), (4401, 50894), (4657, 50638), (12321, 53214), (37301, 17482), (62085, 3194), (63365, 2170), (61441, 4094), (61465, 998), (61457, 998), (61593, 870), (61713, 742), (62465, 3070), (63489, 2046)]
private def lf_7 : List (Nat × Nat) := [(61845, 3178), (62537, 2998), (62405, 3130), (62605, 2098), (61597, 34), (62733, 2738), (62605, 2866), (62605, 2610), (62405, 3122), (61597, 2082), (8933, 20482), (4837, 24578), (4837, 16386), (61465, 966), (61457, 966), (61593, 838), (61713, 710), (5029, 35930), (6053, 34906), (7077, 33882), (13221, 35930), (21413, 35930), (37797, 3162), (6317, 33874), (28697, 33734), (28825, 33606), (36921, 966), (36913, 966), (37049, 838), (37169, 710), (37921, 3038), (37301, 74)]
private def lf_8 : List (Nat × Nat) := [(4397, 36562), (4269, 36690), (4269, 36434), (4269, 34882), (4269, 57410), (4269, 49218), (37929, 3030), (5217, 33678), (4837, 33810), (4201, 36758), (4329, 36630), (4457, 36502), (4713, 36246), (12393, 36758), (20585, 36758), (30721, 33742), (6241, 33678), (5153, 33742), (6177, 33742), (28813, 32834), (28697, 32834), (62473, 3062), (4333, 35858), (4461, 36498), (4333, 36626), (4333, 36370), (29077, 34922), (28689, 35822), (28945, 35566), (29201, 35310), (61845, 2154), (36961, 3090)]
private def lf_9 : List (Nat × Nat) := [(4837, 35858)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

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

private def g_s1 : Graph := extend g_0 11 3

private def g_s2 : Graph := extend g_s1 4 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 14 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s2 14 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s2 14 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 3 _ sub' cert_0
  · exact good_sound (a := 29705) (b := 35830) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact good_sound (a := 29769) (b := 35766) sub' (by decide)
  · exact good_sound (a := 29833) (b := 35702) sub' (by decide)
  · exact good_sound (a := 29961) (b := 35574) sub' (by decide)
  · exact good_sound (a := 30217) (b := 35318) sub' (by decide)
  · exact good_sound (a := 29697) (b := 35838) sub' (by decide)
  · exact good_sound (a := 30721) (b := 34782) sub' (by decide)
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact good_sound (a := 28673) (b := 36862) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 6 _ sub' cert_2

private def g_s3 : Graph := extend g_s1 4 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 12 (extend g_s3 14 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 13 (extend g_s3 14 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 15 (extend g_s3 14 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 12 _ sub' cert_3
  · exact good_sound (a := 29705) (b := 35830) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 29769) (b := 35766) sub' (by decide)
  · exact good_sound (a := 29833) (b := 35702) sub' (by decide)
  · exact good_sound (a := 29961) (b := 35574) sub' (by decide)
  · exact good_sound (a := 30217) (b := 35318) sub' (by decide)
  · exact good_sound (a := 29697) (b := 35838) sub' (by decide)
  · exact good_sound (a := 30721) (b := 34814) sub' (by decide)
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact good_sound (a := 28673) (b := 36862) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 15 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 20 (extend g_s1 4 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 28 (extend g_s4 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 29 (extend g_s4 3 2) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 3 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 35 (extend g_s5 14 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29077) (b := 32842) sub' (by decide)
  · exact good_sound (a := 29705) (b := 35830) sub' (by decide)
  · exact good_sound (a := 28689) (b := 33742) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29769) (b := 35766) sub' (by decide)
  · exact good_sound (a := 29833) (b := 35702) sub' (by decide)
  · exact good_sound (a := 28945) (b := 33486) sub' (by decide)
  · exact good_sound (a := 29201) (b := 33230) sub' (by decide)
  · exact good_sound (a := 29697) (b := 35838) sub' (by decide)
  · exact good_sound (a := 30721) (b := 34782) sub' (by decide)
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact good_sound (a := 28673) (b := 36862) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 35 _ sub' cert_9

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4201) (b := 34710) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_7
  · exact sound deg 5 29 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4201) (b := 34710) sub' (by decide)
  · exact good_sound (a := 4201) (b := 34710) sub' (by decide)
  · exact good_sound (a := 4329) (b := 34582) sub' (by decide)
  · exact good_sound (a := 4457) (b := 34454) sub' (by decide)
  · exact good_sound (a := 4713) (b := 34198) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6249) (b := 34710) sub' (by decide)
  · exact good_sound (a := 4201) (b := 34710) sub' (by decide)
  · exact good_sound (a := 12393) (b := 34710) sub' (by decide)
  · exact good_sound (a := 20585) (b := 34710) sub' (by decide)
  · exact node_5 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact node_3 deg sub'
  · exact sound deg 4 20 _ sub' cert_6
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 9321) (b := 54166) sub' (by decide)
  · exact good_sound (a := 5225) (b := 58262) sub' (by decide)
  · exact good_sound (a := 5225) (b := 50070) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)

private def g_s6 : Graph := extend g_0 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 41 (extend g_s6 4 3) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 4 5

private def g_s8 : Graph := extend g_s7 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 50 (extend g_s8 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 53 (extend g_s8 9 6) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 29317) (b := 35962) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 50 _ sub' cert_11
  · exact sound deg 6 53 _ sub' cert_12
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30597) (b := 34938) sub' (by decide)
  · exact good_sound (a := 31621) (b := 33914) sub' (by decide)
  · exact good_sound (a := 29317) (b := 35962) sub' (by decide)
  · exact good_sound (a := 4217) (b := 58246) sub' (by decide)
  · exact good_sound (a := 4217) (b := 50054) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 58 (extend g_s7 14 4) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s7 14 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 61 (extend g_s9 9 5) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 66 (extend g_s10 1 0) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 66 _ sub' cert_15
  · exact absurd rfl hne
  · exact good_sound (a := 62537) (b := 2998) sub' (by decide)
  · exact good_sound (a := 62405) (b := 3130) sub' (by decide)
  · exact good_sound (a := 62605) (b := 2098) sub' (by decide)
  · exact good_sound (a := 61597) (b := 34) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 62733) (b := 2738) sub' (by decide)
  · exact good_sound (a := 62605) (b := 2866) sub' (by decide)
  · exact good_sound (a := 62605) (b := 2610) sub' (by decide)
  · exact good_sound (a := 62405) (b := 3122) sub' (by decide)
  · exact good_sound (a := 61597) (b := 2082) sub' (by decide)
  · exact good_sound (a := 8933) (b := 20482) sub' (by decide)
  · exact good_sound (a := 4837) (b := 24578) sub' (by decide)
  · exact good_sound (a := 4837) (b := 16386) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62085) (b := 3194) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 61 _ sub' cert_14
  · exact node_10 deg sub'
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 63365) (b := 2170) sub' (by decide)
  · exact good_sound (a := 64389) (b := 1146) sub' (by decide)
  · exact good_sound (a := 62085) (b := 3194) sub' (by decide)
  · exact good_sound (a := 4217) (b := 58246) sub' (by decide)
  · exact good_sound (a := 4217) (b := 50054) sub' (by decide)
  · exact good_sound (a := 4217) (b := 33670) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 29705) (b := 35830) sub' (by decide)
  · exact sound deg 3 58 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact good_sound (a := 29769) (b := 35766) sub' (by decide)
  · exact good_sound (a := 29833) (b := 35702) sub' (by decide)
  · exact good_sound (a := 29961) (b := 35574) sub' (by decide)
  · exact good_sound (a := 30217) (b := 35318) sub' (by decide)
  · exact good_sound (a := 29697) (b := 35838) sub' (by decide)
  · exact good_sound (a := 30721) (b := 34814) sub' (by decide)
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact good_sound (a := 28673) (b := 36862) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 71 (extend g_s6 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 81 (extend g_s6 4 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact sound deg 5 41 _ sub' cert_10
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact sound deg 6 71 _ sub' cert_16
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)
  · exact sound deg 6 81 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact good_sound (a := 9321) (b := 54166) sub' (by decide)
  · exact good_sound (a := 5225) (b := 58262) sub' (by decide)
  · exact good_sound (a := 5225) (b := 50070) sub' (by decide)
  · exact good_sound (a := 5225) (b := 33686) sub' (by decide)

private def g_s11 : Graph := extend g_0 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 91 (extend g_s11 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 5 92 (extend g_s11 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 97 (extend g_s11 3 11) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 3 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 100 (extend g_s12 14 15) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29077) (b := 32842) sub' (by decide)
  · exact good_sound (a := 29705) (b := 35830) sub' (by decide)
  · exact good_sound (a := 28689) (b := 33742) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29769) (b := 35766) sub' (by decide)
  · exact good_sound (a := 29833) (b := 35702) sub' (by decide)
  · exact good_sound (a := 28945) (b := 33486) sub' (by decide)
  · exact good_sound (a := 29201) (b := 33230) sub' (by decide)
  · exact good_sound (a := 29697) (b := 35838) sub' (by decide)
  · exact good_sound (a := 30721) (b := 33742) sub' (by decide)
  · exact good_sound (a := 20481) (b := 36862) sub' (by decide)
  · exact good_sound (a := 28673) (b := 36862) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 100 _ sub' cert_21

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4201) (b := 36758) sub' (by decide)
  · exact sound deg 2 91 _ sub' cert_18
  · exact sound deg 5 92 _ sub' cert_19
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4201) (b := 36758) sub' (by decide)
  · exact good_sound (a := 4201) (b := 36758) sub' (by decide)
  · exact good_sound (a := 4329) (b := 36630) sub' (by decide)
  · exact good_sound (a := 4457) (b := 36502) sub' (by decide)
  · exact good_sound (a := 4713) (b := 36246) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 97 _ sub' cert_20
  · exact good_sound (a := 4201) (b := 36758) sub' (by decide)
  · exact good_sound (a := 12393) (b := 36758) sub' (by decide)
  · exact good_sound (a := 20585) (b := 36758) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5225) (b := 35734) sub' (by decide)
  · exact good_sound (a := 5225) (b := 35734) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 5225) (b := 35734) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 5225) (b := 35734) sub' (by decide)
  · exact good_sound (a := 5225) (b := 35734) sub' (by decide)
  · exact good_sound (a := 5225) (b := 35734) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 9321) (b := 56214) sub' (by decide)
  · exact good_sound (a := 5225) (b := 60310) sub' (by decide)
  · exact good_sound (a := 5225) (b := 52118) sub' (by decide)
  · exact good_sound (a := 5225) (b := 35734) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29749

theorem PEqualNP.Outside.L_lib_29749 : let N : List (List ℕ) := [[12, 13], [6, 15], [7, 8], [4, 10], [0, 11], [1, 6], [2, 3], [3, 8, 9], [3, 4, 9], [3, 4], [0, 4], [0, 5], [5, 13, 14], [1, 5, 14], [1, 5], [2, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29749.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
