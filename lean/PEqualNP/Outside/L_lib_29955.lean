import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29955

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 9], [3, 11], [5, 12], [1, 2], [6, 7], [0, 7], [0, 1], [1, 4], [2, 10], [2, 3], [3, 5], [5, 13], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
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
  a.testBit 4 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [115, 0, 0, 116, 0, 1, 117, 2, 118, 3, 119, 114, 120, 121]), (11, [122, 123, 124, 0, 124, 0, 125, 126, 127, 128, 128, 0, 129, 130]), (5, [131, 132, 133, 134, 133, 0, 0, 0, 135, 134, 134, 133, 134, 134]), (11, [122, 4, 124, 0, 124, 0, 125, 5, 127, 6, 17, 0, 129, 130]), (7, [0, 0, 136, 137, 136, 137, 137, 0, 138, 137, 137, 136, 137, 137]), (5, [131, 139, 133, 140, 133, 0, 0, 0, 135, 140, 140, 133, 140, 140]), (1, [141, 0, 0, 142, 143, 144, 145, 146, 147, 0, 148, 7, 149, 150]), (2, [151, 8, 0, 0, 152, 9, 153, 16, 154, 155, 155, 0, 156, 157]), (7, [0, 0, 136, 158, 136, 158, 158, 0, 138, 158, 158, 159, 158, 158]), (8, [160, 0, 161, 160, 0, 10, 160, 13, 0, 160, 160, 162, 160, 160]), (6, [0, 163, 164, 165, 163, 11, 0, 0, 12, 165, 165, 166, 165, 165]), (13, [167, 168, 169, 170, 168, 0, 0, 171, 172, 170, 170, 173, 170, 0]), (0, [0, 0, 174, 175, 176, 174, 175, 174, 0, 175, 175, 177, 175, 175]), (6, [0, 163, 164, 165, 163, 14, 0, 0, 15, 165, 165, 166, 165, 165]), (13, [178, 168, 169, 170, 168, 0, 0, 178, 178, 170, 170, 173, 170, 0]), (0, [0, 0, 174, 175, 176, 174, 175, 174, 0, 175, 175, 177, 175, 175]), (5, [131, 179, 133, 180, 133, 0, 0, 0, 135, 180, 180, 181, 180, 180]), (1, [141, 0, 0, 142, 143, 144, 145, 146, 147, 0, 18, 103, 149, 150]), (9, [182, 183, 0, 184, 19, 185, 186, 187, 188, 0, 0, 189, 190, 191]), (8, [192, 0, 20, 192, 0, 46, 192, 70, 0, 192, 192, 102, 192, 192]), (2, [193, 21, 0, 0, 194, 22, 195, 32, 196, 197, 33, 0, 198, 199]), (7, [0, 0, 200, 158, 136, 158, 158, 0, 201, 158, 158, 159, 158, 158]), (6, [0, 202, 23, 165, 202, 27, 0, 0, 31, 165, 165, 166, 165, 165]), (13, [203, 204, 24, 170, 204, 0, 0, 205, 206, 170, 170, 173, 170, 0]), (10, [207, 208, 0, 0, 208, 209, 210, 211, 212, 213, 0, 214, 25, 26]), (3, [215, 216, 217, 0, 216, 0, 218, 219, 220, 221, 221, 222, 0, 223]), (12, [224, 225, 226, 227, 225, 0, 228, 229, 230, 227, 227, 231, 0, 0]), (13, [203, 204, 28, 170, 204, 0, 0, 205, 206, 170, 170, 173, 170, 0]), (10, [207, 208, 0, 0, 208, 232, 232, 211, 212, 213, 0, 214, 29, 30]), (3, [233, 234, 234, 0, 234, 0, 218, 235, 236, 221, 221, 237, 0, 238]), (12, [239, 240, 240, 240, 240, 0, 228, 241, 242, 227, 227, 243, 0, 0]), (0, [0, 0, 244, 175, 245, 244, 175, 244, 0, 175, 175, 177, 175, 175])]
private def br_1 : List (Nat × List Nat) := [(5, [246, 247, 248, 180, 247, 0, 0, 0, 249, 180, 180, 181, 180, 180]), (6, [0, 202, 34, 250, 202, 39, 0, 0, 44, 250, 250, 45, 250, 250]), (13, [203, 204, 35, 251, 204, 0, 0, 205, 206, 251, 251, 38, 251, 0]), (10, [207, 208, 0, 0, 208, 209, 210, 211, 212, 213, 0, 214, 36, 37]), (3, [215, 216, 217, 0, 216, 0, 218, 219, 220, 252, 252, 217, 0, 223]), (12, [224, 225, 226, 253, 225, 0, 228, 229, 230, 253, 253, 226, 0, 0]), (10, [207, 208, 0, 0, 208, 209, 210, 211, 212, 213, 0, 214, 254, 255]), (13, [203, 204, 40, 251, 204, 0, 0, 205, 206, 251, 251, 43, 251, 0]), (10, [207, 208, 0, 0, 208, 232, 232, 211, 212, 213, 0, 214, 41, 42]), (3, [233, 234, 234, 0, 234, 0, 218, 235, 236, 252, 252, 237, 0, 238]), (12, [239, 240, 240, 240, 240, 0, 228, 241, 242, 253, 253, 243, 0, 0]), (10, [207, 208, 0, 0, 208, 256, 256, 211, 212, 213, 0, 214, 254, 255]), (0, [0, 0, 244, 257, 258, 244, 257, 244, 0, 257, 257, 244, 257, 257]), (10, [207, 208, 0, 0, 208, 209, 259, 211, 212, 260, 0, 261, 262, 263]), (2, [264, 265, 0, 0, 194, 47, 266, 267, 268, 197, 57, 0, 269, 270]), (6, [0, 202, 48, 165, 202, 52, 0, 0, 56, 165, 165, 166, 165, 165]), (13, [203, 204, 49, 170, 204, 0, 0, 205, 206, 170, 170, 173, 170, 0]), (10, [271, 208, 0, 0, 208, 271, 271, 271, 271, 213, 0, 214, 50, 51]), (3, [215, 272, 272, 0, 272, 0, 273, 274, 220, 221, 221, 275, 0, 276]), (12, [224, 277, 277, 277, 277, 0, 278, 279, 230, 227, 227, 280, 0, 0]), (13, [203, 204, 53, 170, 204, 0, 0, 205, 206, 170, 170, 173, 170, 0]), (10, [271, 208, 0, 0, 208, 271, 271, 271, 271, 213, 0, 214, 54, 55]), (3, [233, 272, 272, 0, 272, 0, 281, 274, 236, 221, 221, 275, 0, 276]), (12, [239, 277, 277, 277, 277, 0, 282, 279, 242, 227, 227, 280, 0, 0]), (0, [0, 0, 244, 175, 245, 244, 175, 244, 0, 175, 175, 177, 175, 175]), (6, [0, 202, 58, 250, 202, 63, 0, 0, 68, 250, 250, 69, 250, 250]), (13, [203, 204, 59, 251, 204, 0, 0, 205, 206, 251, 251, 62, 251, 0]), (10, [271, 208, 0, 0, 208, 271, 271, 271, 271, 213, 0, 214, 60, 61]), (3, [215, 272, 272, 0, 272, 0, 273, 274, 220, 252, 252, 275, 0, 276]), (12, [224, 277, 277, 277, 277, 0, 278, 279, 230, 253, 253, 280, 0, 0]), (10, [283, 208, 0, 0, 208, 283, 284, 283, 283, 213, 0, 214, 254, 255]), (13, [203, 204, 64, 251, 204, 0, 0, 205, 206, 251, 251, 67, 251, 0])]
private def br_2 : List (Nat × List Nat) := [(10, [271, 208, 0, 0, 208, 271, 271, 271, 271, 213, 0, 214, 65, 66]), (3, [233, 272, 272, 0, 272, 0, 281, 274, 236, 252, 252, 275, 0, 276]), (12, [239, 277, 277, 277, 277, 0, 282, 279, 242, 253, 253, 280, 0, 0]), (10, [284, 208, 0, 0, 208, 284, 284, 284, 284, 213, 0, 214, 254, 255]), (0, [0, 0, 244, 257, 258, 244, 257, 244, 0, 257, 257, 244, 257, 257]), (10, [285, 208, 0, 0, 208, 285, 259, 285, 285, 260, 0, 261, 262, 263]), (2, [264, 265, 0, 0, 194, 71, 266, 81, 268, 197, 82, 0, 269, 270]), (6, [0, 202, 72, 165, 202, 76, 0, 0, 80, 165, 165, 166, 165, 165]), (13, [178, 204, 73, 170, 204, 0, 0, 178, 178, 170, 170, 173, 170, 0]), (10, [286, 208, 0, 0, 208, 271, 287, 286, 286, 213, 0, 214, 74, 75]), (3, [288, 272, 272, 0, 272, 0, 273, 288, 288, 221, 221, 275, 0, 276]), (12, [289, 277, 277, 277, 277, 0, 278, 289, 289, 227, 227, 280, 0, 0]), (13, [178, 204, 77, 170, 204, 0, 0, 178, 178, 170, 170, 173, 170, 0]), (10, [286, 208, 0, 0, 208, 271, 271, 286, 286, 213, 0, 214, 78, 79]), (3, [233, 272, 272, 0, 272, 0, 281, 235, 236, 221, 221, 275, 0, 276]), (12, [239, 277, 277, 277, 277, 0, 282, 241, 242, 227, 227, 280, 0, 0]), (0, [0, 0, 244, 175, 245, 244, 175, 244, 0, 175, 175, 177, 175, 175]), (5, [131, 290, 290, 180, 290, 0, 0, 0, 135, 180, 180, 181, 180, 180]), (5, [131, 290, 290, 83, 290, 0, 0, 0, 135, 248, 84, 290, 97, 99]), (10, [291, 208, 0, 0, 208, 292, 293, 291, 291, 294, 0, 295, 296, 297]), (6, [0, 202, 85, 250, 202, 90, 0, 0, 95, 250, 250, 96, 250, 250]), (13, [298, 204, 86, 251, 204, 0, 0, 298, 298, 251, 251, 89, 251, 0]), (10, [286, 208, 0, 0, 208, 271, 287, 286, 286, 213, 0, 214, 87, 88]), (3, [299, 272, 272, 0, 272, 0, 273, 300, 301, 252, 252, 275, 0, 276]), (12, [302, 277, 277, 277, 277, 0, 278, 303, 304, 253, 253, 280, 0, 0]), (10, [286, 208, 0, 0, 208, 283, 305, 286, 286, 213, 0, 214, 254, 255]), (13, [298, 204, 91, 251, 204, 0, 0, 298, 298, 251, 251, 94, 251, 0]), (10, [286, 208, 0, 0, 208, 271, 271, 286, 286, 213, 0, 214, 92, 93]), (3, [233, 272, 272, 0, 272, 0, 306, 235, 236, 252, 252, 275, 0, 276]), (12, [239, 277, 277, 277, 277, 0, 307, 241, 242, 253, 253, 280, 0, 0]), (10, [286, 208, 0, 0, 208, 284, 284, 286, 286, 213, 0, 214, 254, 255]), (0, [0, 0, 244, 257, 258, 244, 257, 244, 0, 257, 257, 244, 257, 257])]
private def br_3 : List (Nat × List Nat) := [(10, [308, 208, 0, 0, 208, 309, 259, 308, 308, 260, 0, 261, 262, 263]), (10, [310, 208, 0, 0, 208, 292, 311, 310, 310, 260, 0, 261, 98, 312]), (3, [299, 272, 272, 0, 272, 0, 306, 300, 301, 313, 313, 275, 0, 314]), (10, [315, 208, 0, 0, 208, 292, 316, 315, 315, 260, 0, 261, 100, 101]), (3, [299, 272, 272, 0, 272, 0, 306, 300, 301, 313, 313, 275, 0, 317]), (12, [302, 277, 277, 277, 277, 0, 307, 303, 304, 318, 318, 280, 0, 0]), (10, [319, 208, 0, 0, 208, 209, 320, 211, 321, 260, 0, 261, 322, 323]), (9, [182, 183, 0, 184, 104, 189, 186, 187, 188, 0, 0, 189, 190, 191]), (2, [151, 105, 0, 0, 152, 106, 153, 113, 154, 155, 155, 0, 156, 157]), (7, [0, 0, 136, 158, 136, 158, 158, 0, 138, 158, 158, 159, 158, 158]), (8, [160, 0, 161, 160, 0, 107, 160, 110, 0, 160, 160, 162, 160, 160]), (6, [0, 163, 164, 165, 163, 108, 0, 0, 109, 165, 165, 166, 165, 165]), (13, [167, 168, 169, 170, 168, 0, 0, 171, 172, 170, 170, 173, 170, 0]), (0, [0, 0, 174, 175, 176, 174, 175, 174, 0, 175, 175, 177, 175, 175]), (6, [0, 163, 164, 165, 163, 111, 0, 0, 112, 165, 165, 166, 165, 165]), (13, [178, 168, 169, 170, 168, 0, 0, 178, 178, 170, 170, 173, 170, 0]), (0, [0, 0, 174, 175, 176, 174, 175, 174, 0, 175, 175, 177, 175, 175]), (5, [131, 179, 133, 180, 133, 0, 0, 0, 135, 180, 180, 181, 180, 180]), (2, [264, 324, 0, 0, 194, 325, 266, 326, 268, 327, 327, 0, 269, 270])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(273, 16110), (12633, 3750), (337, 16046), (272, 16111), (13657, 2726), (12625, 3758), (8529, 7854), (2325, 14058), (369, 3590), (2068, 14315), (2389, 13994), (369, 3718), (2324, 14059), (369, 3588), (14677, 1706), (10581, 5802), (2357, 14026), (401, 15918), (2100, 14283), (401, 15916), (2356, 14027), (2228, 14155), (2070, 14056), (2484, 13899), (2453, 13866), (2198, 13864), (19, 3588), (186, 3588), (18, 3588), (178, 3588), (83, 3588), (146, 3588)]
private def lf_1 : List (Nat × Nat) := [(274, 3588), (1210, 2564), (4274, 3588), (8370, 3588), (277, 16106), (20, 16363), (341, 16042), (276, 16107), (2234, 1540), (12629, 3754), (8533, 7850), (22, 14056), (22, 16104), (182, 14153), (2226, 14157), (182, 16201), (14426, 1957), (2226, 13900), (182, 13896), (182, 15944), (14363, 1636), (14362, 2021), (2162, 13836), (118, 13832), (14490, 1893), (14618, 1636), (118, 15880), (14682, 1701), (182, 13897), (181, 16202), (182, 15945), (118, 14217)]
private def lf_2 : List (Nat × Nat) := [(405, 15914), (150, 13864), (150, 15912), (3092, 771), (381, 514), (3092, 13291), (12637, 674), (3092, 963), (381, 642), (3092, 770), (12637, 2722), (3092, 13283), (3092, 9187), (2230, 14153), (1210, 773), (20, 14315), (1210, 837), (1210, 772), (1210, 516), (1210, 13125), (1210, 9029), (13403, 2724), (13403, 2980), (13402, 2981), (13339, 2660), (13338, 3045), (13466, 2917), (13594, 2660), (1043, 14956), (1042, 15341), (1202, 15181), (1107, 14860)]
private def lf_3 : List (Nat × Nat) := [(1170, 15213), (1298, 14956), (126, 1536), (126, 3584), (1051, 2660), (1050, 3045), (5298, 2572), (5298, 2893), (1178, 2917), (1306, 2660), (118, 1544), (118, 3592), (5298, 11085), (5147, 2660), (5146, 3045), (9394, 6668), (118, 5640), (9394, 6989), (5274, 2917), (5402, 2660), (118, 7688), (12318, 1632), (31, 13920), (30, 13920), (158, 13920), (286, 13920), (2078, 13920), (8222, 5728), (4127, 9824), (4126, 9824), (4254, 9824), (4382, 9824)]
private def lf_4 : List (Nat × Nat) := [(6174, 9824), (13658, 2725), (181, 14154), (13530, 2853), (1082, 901), (13403, 2596), (13403, 2852), (2230, 13896), (2166, 13832), (2166, 1544), (2166, 5640), (126, 15872), (126, 11776), (14366, 1632), (2230, 13897), (2229, 14154), (190, 3648), (190, 1536), (190, 3584), (190, 15936), (190, 11840), (277, 14058), (22, 14313), (341, 13994), (150, 14185), (276, 14059), (12629, 1706), (8533, 5802), (12318, 2017), (30, 14305), (94, 14241), (158, 14177)]
private def lf_5 : List (Nat × Nat) := [(2078, 14305), (8222, 6113), (4126, 10209), (4190, 10145), (4254, 10081), (6174, 10209), (349, 13986), (4445, 9890), (12382, 1953), (14366, 2017), (14430, 1953), (126, 1921), (12318, 1985), (118, 1929), (118, 6025), (2102, 14281), (62, 1921), (12637, 1698), (62, 1985), (62, 1536), (62, 3584), (62, 14273), (62, 10177), (2166, 14217), (31, 13856), (158, 13856), (286, 13856), (4127, 9760), (4254, 9760), (4382, 9760), (14366, 1985), (95, 13856)]
private def lf_6 : List (Nat × Nat) := [(4191, 9760), (2174, 1921), (12383, 1568), (4158, 1921), (4158, 1985), (4158, 10177), (2230, 1544), (8287, 5664), (8254, 1921), (8254, 1985), (8541, 5794), (2230, 5640), (190, 3841), (190, 3905), (190, 3840), (190, 16193), (190, 12097), (2425, 1542), (14681, 1702), (2425, 1670), (2425, 1540)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 115 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 115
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
private theorem cert_0 : check 2 1 (extend g_0 4 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 4 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 4 (extend g_s1 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 5 (extend g_s1 11 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 6 (extend g_s1 11 9) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 10

private def g_s3 : Graph := extend g_s2 1 10

private def g_s4 : Graph := extend g_s3 9 4

private def g_s5 : Graph := extend g_s4 8 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 21 (extend g_s5 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 22 (extend g_s5 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 32 (extend g_s5 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 33 (extend g_s5 2 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1210) (b := 773) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 20) (b := 14315) sub' (by decide)
  · exact sound deg 5 22 _ sub' cert_6
  · exact good_sound (a := 1210) (b := 837) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_7
  · exact good_sound (a := 1210) (b := 772) sub' (by decide)
  · exact good_sound (a := 1210) (b := 516) sub' (by decide)
  · exact sound deg 5 33 _ sub' cert_8
  · exact absurd (by decide) hn
  · exact good_sound (a := 1210) (b := 13125) sub' (by decide)
  · exact good_sound (a := 1210) (b := 9029) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 46 (extend g_s4 8 5) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s4 8 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 71 (extend g_s6 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 81 (extend g_s6 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 82 (extend g_s6 2 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 277) (b := 14058) sub' (by decide)
  · exact good_sound (a := 22) (b := 14313) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 20) (b := 14315) sub' (by decide)
  · exact sound deg 5 71 _ sub' cert_10
  · exact good_sound (a := 341) (b := 13994) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_11
  · exact good_sound (a := 276) (b := 14059) sub' (by decide)
  · exact good_sound (a := 1210) (b := 516) sub' (by decide)
  · exact sound deg 6 82 _ sub' cert_12
  · exact absurd (by decide) hn
  · exact good_sound (a := 12629) (b := 1706) sub' (by decide)
  · exact good_sound (a := 8533) (b := 5802) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 102 (extend g_s4 8 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2230) (b := 14153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 2230) (b := 14153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 46 _ sub' cert_9
  · exact good_sound (a := 2230) (b := 14153) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 2230) (b := 14153) sub' (by decide)
  · exact good_sound (a := 2230) (b := 14153) sub' (by decide)
  · exact sound deg 2 102 _ sub' cert_13
  · exact good_sound (a := 2230) (b := 14153) sub' (by decide)
  · exact good_sound (a := 2230) (b := 14153) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3092) (b := 771) sub' (by decide)
  · exact good_sound (a := 381) (b := 514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3092) (b := 13291) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 12637) (b := 674) sub' (by decide)
  · exact good_sound (a := 3092) (b := 963) sub' (by decide)
  · exact good_sound (a := 381) (b := 642) sub' (by decide)
  · exact good_sound (a := 3092) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12637) (b := 2722) sub' (by decide)
  · exact good_sound (a := 3092) (b := 13283) sub' (by decide)
  · exact good_sound (a := 3092) (b := 9187) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 103 (extend g_s2 1 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19) (b := 3588) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 186) (b := 3588) sub' (by decide)
  · exact good_sound (a := 18) (b := 3588) sub' (by decide)
  · exact good_sound (a := 178) (b := 3588) sub' (by decide)
  · exact good_sound (a := 83) (b := 3588) sub' (by decide)
  · exact good_sound (a := 146) (b := 3588) sub' (by decide)
  · exact good_sound (a := 274) (b := 3588) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact sound deg 6 103 _ sub' cert_14
  · exact good_sound (a := 4274) (b := 3588) sub' (by decide)
  · exact good_sound (a := 8370) (b := 3588) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2325) (b := 14058) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_2
  · exact good_sound (a := 2068) (b := 14315) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2068) (b := 14315) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2389) (b := 13994) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_3
  · exact good_sound (a := 2324) (b := 14059) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_4
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 14677) (b := 1706) sub' (by decide)
  · exact good_sound (a := 10581) (b := 5802) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 114 (extend g_0 4 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 273) (b := 16110) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12633) (b := 3750) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 337) (b := 16046) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 272) (b := 16111) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 13657) (b := 2726) sub' (by decide)
  · exact sound deg 2 114 _ sub' cert_15
  · exact good_sound (a := 12625) (b := 3758) sub' (by decide)
  · exact good_sound (a := 8529) (b := 7854) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29955

theorem PEqualNP.Outside.L_lib_29955 : let N : List (List ℕ) := [[1, 8], [2, 9], [3, 11], [5, 12], [1, 2], [6, 7], [0, 7], [0, 1], [1, 4], [2, 10], [2, 3], [3, 5], [5, 13], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29955.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
