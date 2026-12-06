import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30193

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [0, 6], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 11 ∧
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
  a.testBit 3 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 98, 1, 99, 25, 100, 101, 102, 103, 104, 100, 96, 100, 0]), (11, [105, 106, 107, 2, 108, 0, 0, 109, 110, 111, 112, 0, 113, 23, 24]), (1, [3, 0, 0, 0, 114, 6, 115, 11, 15, 116, 117, 115, 21, 115, 115]), (12, [0, 118, 119, 120, 120, 120, 0, 121, 122, 123, 124, 4, 0, 125, 126]), (4, [127, 128, 129, 130, 0, 0, 131, 132, 133, 134, 135, 0, 5, 136, 137]), (5, [138, 138, 139, 140, 141, 0, 0, 142, 143, 144, 145, 146, 0, 147, 148]), (3, [149, 150, 151, 0, 0, 0, 152, 153, 154, 155, 156, 7, 157, 158, 159]), (4, [160, 8, 129, 130, 0, 0, 161, 162, 133, 163, 135, 0, 164, 136, 137]), (10, [165, 9, 165, 0, 0, 165, 165, 165, 165, 165, 0, 165, 165, 165, 165]), (9, [166, 0, 0, 167, 167, 166, 166, 166, 166, 0, 10, 166, 166, 166, 166]), (2, [168, 169, 0, 0, 170, 168, 168, 168, 168, 168, 0, 168, 168, 168, 168]), (12, [0, 118, 119, 120, 120, 120, 0, 12, 122, 123, 124, 13, 0, 125, 126]), (0, [0, 0, 171, 172, 172, 172, 173, 0, 174, 175, 176, 173, 172, 173, 173]), (4, [127, 128, 129, 130, 0, 0, 131, 132, 133, 134, 135, 0, 14, 136, 137]), (5, [138, 177, 139, 140, 141, 0, 0, 177, 143, 144, 145, 146, 0, 147, 148]), (12, [0, 118, 119, 120, 120, 120, 0, 16, 17, 178, 124, 19, 0, 125, 126]), (0, [0, 0, 179, 180, 180, 180, 173, 0, 181, 182, 183, 173, 180, 173, 173]), (7, [184, 0, 185, 184, 184, 184, 186, 0, 0, 18, 187, 186, 184, 186, 186]), (8, [188, 189, 0, 190, 191, 190, 189, 188, 0, 0, 192, 189, 190, 189, 189]), (4, [127, 128, 129, 130, 0, 0, 131, 132, 193, 134, 135, 0, 20, 136, 137]), (5, [138, 194, 139, 140, 141, 0, 0, 177, 194, 194, 145, 146, 0, 147, 148]), (5, [195, 196, 197, 140, 198, 0, 0, 199, 200, 201, 202, 22, 0, 203, 204]), (4, [205, 206, 129, 130, 0, 0, 207, 208, 133, 209, 135, 0, 146, 136, 137]), (6, [0, 210, 211, 212, 213, 212, 0, 214, 215, 216, 217, 218, 219, 0, 220]), (13, [0, 221, 222, 223, 224, 223, 225, 226, 227, 228, 229, 225, 230, 0, 0]), (4, [231, 232, 233, 234, 0, 0, 26, 235, 236, 237, 238, 0, 239, 71, 88]), (3, [240, 150, 241, 0, 0, 0, 242, 243, 244, 155, 245, 27, 246, 247, 248]), (10, [249, 28, 249, 0, 0, 249, 59, 249, 249, 249, 0, 249, 249, 69, 70]), (11, [250, 251, 251, 29, 108, 0, 0, 252, 253, 254, 251, 0, 255, 57, 58]), (13, [0, 30, 222, 256, 256, 36, 225, 226, 227, 257, 229, 225, 56, 0, 0]), (9, [167, 0, 0, 167, 167, 167, 31, 167, 167, 0, 34, 258, 167, 35, 259]), (12, [0, 260, 261, 262, 262, 262, 0, 32, 33, 178, 263, 131, 0, 264, 265])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 266, 267, 267, 267, 173, 0, 268, 269, 270, 173, 267, 173, 271]), (7, [272, 0, 273, 272, 272, 272, 186, 0, 0, 274, 275, 186, 272, 186, 276]), (2, [277, 169, 0, 0, 170, 277, 169, 277, 277, 277, 0, 169, 277, 169, 169]), (12, [0, 260, 261, 262, 262, 262, 0, 278, 279, 280, 263, 131, 0, 281, 265]), (6, [0, 37, 211, 282, 282, 42, 0, 214, 215, 283, 217, 218, 49, 0, 50]), (9, [167, 0, 0, 167, 167, 167, 38, 167, 167, 0, 41, 284, 167, 285, 286]), (12, [0, 260, 261, 262, 262, 262, 0, 39, 40, 178, 263, 287, 0, 288, 265]), (0, [0, 0, 266, 267, 267, 267, 173, 0, 268, 269, 270, 173, 267, 289, 290]), (7, [272, 0, 273, 272, 272, 272, 186, 0, 0, 274, 275, 186, 272, 291, 292]), (2, [293, 169, 0, 0, 170, 293, 169, 293, 293, 293, 0, 169, 293, 169, 169]), (9, [167, 0, 0, 167, 167, 167, 43, 167, 167, 0, 46, 294, 167, 47, 48]), (12, [0, 260, 261, 262, 262, 262, 0, 44, 45, 178, 263, 131, 0, 288, 265]), (0, [0, 0, 266, 267, 267, 267, 173, 0, 268, 269, 270, 173, 267, 173, 173]), (7, [272, 0, 273, 272, 272, 272, 186, 0, 0, 274, 275, 186, 272, 186, 186]), (2, [295, 169, 0, 0, 170, 295, 169, 295, 295, 295, 0, 169, 295, 169, 169]), (12, [0, 260, 261, 262, 262, 262, 0, 296, 297, 298, 263, 131, 0, 288, 265]), (12, [0, 260, 261, 262, 262, 262, 0, 299, 300, 301, 263, 131, 0, 302, 265]), (5, [303, 304, 305, 140, 306, 0, 0, 307, 308, 309, 310, 311, 0, 312, 313]), (9, [167, 0, 0, 167, 167, 167, 51, 167, 167, 0, 54, 294, 167, 314, 55]), (12, [0, 260, 261, 262, 262, 262, 0, 52, 53, 178, 263, 131, 0, 302, 265]), (0, [0, 0, 266, 267, 267, 267, 173, 0, 268, 269, 270, 173, 267, 315, 173]), (7, [272, 0, 273, 272, 272, 272, 186, 0, 0, 274, 275, 186, 272, 316, 186]), (2, [295, 169, 0, 0, 170, 295, 169, 295, 295, 295, 0, 169, 295, 169, 169]), (12, [0, 260, 261, 262, 262, 262, 0, 299, 300, 301, 263, 131, 0, 302, 265]), (5, [317, 318, 319, 140, 306, 0, 0, 320, 321, 322, 323, 207, 0, 324, 313]), (6, [0, 210, 211, 325, 325, 326, 0, 214, 215, 216, 217, 218, 327, 0, 328]), (13, [0, 221, 222, 329, 329, 329, 329, 226, 227, 228, 229, 225, 330, 0, 0]), (11, [105, 106, 107, 60, 108, 0, 0, 109, 110, 111, 112, 0, 113, 67, 68]), (9, [167, 0, 0, 167, 167, 167, 61, 167, 167, 0, 64, 294, 167, 65, 66]), (12, [0, 331, 261, 262, 262, 262, 0, 62, 63, 332, 263, 131, 0, 281, 265]), (0, [0, 0, 333, 267, 267, 267, 173, 0, 334, 335, 336, 173, 267, 173, 173]), (7, [272, 0, 337, 272, 272, 272, 186, 0, 0, 274, 338, 186, 272, 186, 186])]
private def br_2 : List (Nat × List Nat) := [(2, [295, 169, 0, 0, 170, 295, 169, 295, 295, 295, 0, 169, 295, 169, 169]), (12, [0, 331, 261, 262, 262, 262, 0, 278, 279, 332, 263, 131, 0, 281, 265]), (12, [0, 331, 261, 262, 262, 262, 0, 299, 300, 332, 263, 131, 0, 281, 265]), (6, [0, 210, 339, 212, 213, 212, 0, 340, 341, 342, 343, 218, 219, 0, 220]), (13, [0, 221, 344, 223, 224, 223, 225, 345, 346, 347, 348, 225, 230, 0, 0]), (12, [0, 331, 349, 262, 262, 262, 0, 350, 351, 332, 352, 131, 0, 353, 265]), (12, [0, 331, 354, 262, 262, 262, 0, 355, 356, 332, 357, 131, 0, 353, 358]), (3, [240, 150, 241, 0, 0, 0, 242, 243, 244, 155, 245, 72, 246, 247, 248]), (6, [0, 73, 211, 77, 213, 359, 0, 214, 215, 283, 217, 218, 359, 0, 360]), (11, [210, 106, 210, 74, 210, 0, 0, 210, 210, 210, 210, 0, 361, 210, 210]), (9, [362, 0, 0, 363, 75, 362, 362, 362, 362, 0, 76, 362, 362, 364, 365]), (10, [366, 167, 167, 0, 0, 367, 167, 366, 366, 366, 0, 167, 367, 167, 167]), (2, [368, 169, 0, 0, 170, 369, 169, 368, 368, 368, 0, 169, 369, 169, 169]), (11, [212, 212, 212, 78, 212, 0, 0, 212, 212, 212, 212, 0, 370, 212, 212]), (10, [366, 79, 366, 0, 0, 366, 366, 366, 366, 366, 0, 366, 366, 83, 87]), (9, [167, 0, 0, 167, 167, 167, 362, 167, 167, 0, 80, 362, 167, 81, 82]), (2, [368, 169, 0, 0, 170, 368, 169, 368, 368, 368, 0, 169, 368, 169, 169]), (12, [0, 260, 261, 262, 262, 262, 0, 278, 279, 280, 263, 371, 0, 281, 265]), (12, [0, 260, 261, 262, 262, 262, 0, 299, 300, 301, 263, 371, 0, 281, 265]), (9, [167, 0, 0, 167, 167, 167, 362, 167, 167, 0, 84, 362, 167, 85, 86]), (2, [368, 169, 0, 0, 170, 368, 169, 368, 368, 368, 0, 169, 368, 169, 169]), (12, [0, 331, 261, 262, 262, 262, 0, 372, 373, 332, 263, 371, 0, 374, 265]), (12, [0, 331, 261, 262, 262, 262, 0, 299, 300, 332, 263, 371, 0, 374, 265]), (12, [0, 331, 375, 262, 262, 262, 0, 376, 377, 332, 378, 371, 0, 374, 379]), (3, [240, 150, 241, 0, 0, 0, 242, 243, 244, 155, 245, 89, 246, 247, 248]), (10, [380, 90, 380, 0, 0, 380, 380, 380, 380, 380, 0, 380, 380, 380, 93]), (9, [167, 0, 0, 167, 167, 167, 381, 167, 167, 0, 91, 381, 167, 381, 92]), (2, [382, 169, 0, 0, 170, 382, 169, 382, 382, 382, 0, 169, 382, 169, 169]), (12, [0, 260, 261, 262, 262, 262, 0, 299, 300, 301, 263, 383, 0, 281, 265]), (9, [167, 0, 0, 167, 167, 167, 381, 167, 167, 0, 94, 381, 167, 381, 95]), (2, [382, 169, 0, 0, 170, 382, 169, 382, 382, 382, 0, 169, 382, 169, 169]), (12, [0, 331, 261, 262, 262, 262, 0, 384, 385, 332, 263, 383, 0, 374, 386])]
private def br_3 : List (Nat × List Nat) := [(5, [387, 388, 389, 140, 390, 0, 0, 391, 392, 393, 394, 97, 0, 395, 396]), (4, [231, 232, 233, 234, 0, 0, 207, 235, 236, 237, 238, 0, 146, 397, 398])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(4139, 27732), (4139, 26704), (4155, 26688), (4139, 28628), (4139, 28500), (4139, 28244), (4139, 27728), (24680, 3991), (24680, 3094), (107, 3092), (107, 2064), (107, 3988), (107, 3860), (107, 3604), (107, 3088), (24680, 8087), (4525, 26706), (4541, 26690), (4541, 27202), (4525, 27730), (4138, 28629), (4156, 27587), (4152, 27587), (4540, 26691), (4412, 26819), (4668, 26819), (5176, 27587), (28728, 3011), (20536, 11203), (27, 6176), (26, 6176), (28, 31715)]
private def lf_1 : List (Nat × Nat) := [(24, 31715), (91, 6176), (154, 6176), (284, 30947), (538, 6176), (1048, 31715), (24600, 7139), (16408, 15331), (28760, 2979), (60, 27587), (40, 32727), (56, 27587), (444, 26691), (316, 26819), (572, 26819), (1080, 27587), (4123, 2080), (24632, 3011), (16440, 11203), (397, 30818), (10, 32757), (12, 31715), (24648, 8119), (396, 30819), (268, 30947), (522, 32245), (1032, 31715), (4493, 26722), (24584, 8183), (16392, 16375), (413, 30818), (24664, 7075)]
private def lf_2 : List (Nat × Nat) := [(412, 30819), (540, 30947), (4509, 26722), (26, 32741), (26, 31713), (5049, 27718), (26, 31717), (6073, 26694), (6057, 26710), (4157, 27586), (4153, 27586), (4282, 26689), (4413, 26818), (4669, 26818), (5177, 27586), (28760, 2978), (4650, 28117), (4157, 27458), (4153, 27458), (4266, 28501), (4266, 28245), (5177, 27458), (4281, 27458), (4285, 27458), (4412, 26817), (5305, 27458), (4521, 27734), (4797, 26946), (4392, 28375), (4781, 26962), (4781, 27986), (284, 6176)]
private def lf_3 : List (Nat × Nat) := [(28760, 2850), (445, 30786), (42, 28629), (60, 31683), (56, 31683), (444, 30787), (316, 30915), (572, 30915), (1080, 31683), (24632, 7107), (16440, 15299), (27, 2080), (26, 2080), (91, 2080), (154, 2080), (538, 2080), (106, 28565), (4139, 3156), (104, 28567), (4139, 2128), (4139, 4052), (4139, 3924), (618, 28053), (4139, 3152), (4155, 2112), (4200, 28567), (16488, 12183), (8298, 20373), (4139, 11348), (8296, 20375), (4139, 10320), (4155, 10304)]
private def lf_4 : List (Nat × Nat) := [(4139, 12244), (4139, 12116), (8810, 19861), (4139, 11344), (12392, 20375), (27, 30816), (26, 30816), (28, 30816), (24, 30816), (154, 30816), (284, 30816), (538, 30816), (1048, 30816), (4123, 26720), (11, 30816), (12, 30816), (24650, 8117), (138, 30816), (268, 30816), (1032, 30816), (4107, 26720), (24586, 8181), (16394, 16373), (24666, 8101), (24696, 3975), (24696, 3078), (24696, 3974), (24696, 3846), (24696, 3590), (24696, 8071), (8280, 8103), (4139, 11860)]
private def lf_5 : List (Nat × Nat) := [(8282, 7073), (21433, 11334), (4154, 27585), (4156, 27585), (4152, 28615), (5176, 27585), (12346, 3009), (20536, 12231), (4266, 27733), (4153, 27718), (4282, 27457), (4282, 27201), (4266, 27729), (20537, 11334), (4281, 27718), (4906, 27861), (4412, 27329), (4396, 27857), (20665, 11334), (8282, 7077), (29624, 3143), (29496, 3271), (29240, 3527), (28728, 4039), (88, 8103), (4139, 3668), (90, 7073), (13241, 3142), (21433, 3142), (90, 6176), (12344, 4039), (12345, 3142)]
private def lf_6 : List (Nat × Nat) := [(20537, 3142), (12473, 3142), (20665, 3142), (90, 7077), (24666, 7073), (24666, 7077), (13240, 3143), (13112, 3271), (12856, 3527), (21432, 11335), (21304, 11463), (21048, 11719), (12344, 20423), (59, 6208), (58, 6208), (60, 6208), (56, 32711), (186, 6208), (316, 6208), (570, 6208), (1080, 6208), (4184, 2080), (8248, 8135), (16440, 16327), (13241, 19526), (12345, 19526), (12473, 19526), (59, 14400), (58, 14400), (60, 14400), (186, 14400), (316, 14400)]
private def lf_7 : List (Nat × Nat) := [(570, 14400), (1080, 14400), (24632, 4039), (88, 32679), (120, 28551), (4216, 28551), (16504, 12167), (8312, 20359), (12408, 20359), (4154, 28613), (4666, 28101), (4282, 27717), (4282, 28485), (4282, 28229), (4282, 27713), (4922, 27845), (4412, 27841), (4155, 3140), (4155, 4036), (4155, 3908), (4155, 3652), (4155, 3136), (4155, 11332), (4155, 12228), (4155, 12100), (4155, 11844), (4155, 11328), (91, 31780), (91, 32676), (91, 32548), (91, 31776), (91, 30752)]
private def lf_8 : List (Nat × Nat) := [(91, 23588), (91, 24484), (91, 24356), (91, 23584), (91, 22560), (8219, 6240), (8219, 22624), (106, 32661), (24602, 7137), (5033, 27734), (13225, 3158), (21417, 3158), (24602, 8165), (9113, 7270), (24602, 7141), (10137, 6246), (104, 32663), (8219, 6176), (29608, 3159), (29480, 3287), (28712, 4055), (8219, 23588), (8219, 24484), (8219, 24356), (8219, 23584), (8219, 22560), (16410, 16357), (16410, 15329), (16410, 15333), (16410, 6176), (21416, 11351), (21288, 11479)]
private def lf_9 : List (Nat × Nat) := [(20520, 12247), (59, 30784), (58, 30784), (60, 30784), (56, 30784), (186, 30784), (316, 30784), (570, 30784), (1080, 30784), (24618, 4053), (16426, 12245), (8219, 2080), (16410, 2080)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 98 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 98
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

private def g_s1 : Graph := extend g_0 14 3

private def g_s2 : Graph := extend g_s1 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 3 (extend g_s2 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s2 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 11 (extend g_s2 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 15 (extend g_s2 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 21 (extend g_s2 1 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4525) (b := 26706) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 4541) (b := 26690) sub' (by decide)
  · exact sound deg 4 11 _ sub' cert_2
  · exact sound deg 4 15 _ sub' cert_3
  · exact good_sound (a := 4541) (b := 27202) sub' (by decide)
  · exact good_sound (a := 4525) (b := 27730) sub' (by decide)
  · exact good_sound (a := 4541) (b := 26690) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_4
  · exact good_sound (a := 4541) (b := 26690) sub' (by decide)
  · exact good_sound (a := 4541) (b := 26690) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 23 (extend g_s1 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 24 (extend g_s1 11 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24680) (b := 3991) sub' (by decide)
  · exact good_sound (a := 24680) (b := 3094) sub' (by decide)
  · exact good_sound (a := 107) (b := 3092) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 107) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 107) (b := 3988) sub' (by decide)
  · exact good_sound (a := 107) (b := 3860) sub' (by decide)
  · exact good_sound (a := 107) (b := 3604) sub' (by decide)
  · exact good_sound (a := 107) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24680) (b := 8087) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_5
  · exact sound deg 2 24 _ sub' cert_6

private def g_s3 : Graph := extend g_0 14 5

private def g_s4 : Graph := extend g_s3 4 6

private def g_s5 : Graph := extend g_s4 3 11

private def g_s6 : Graph := extend g_s5 10 1

private def g_s7 : Graph := extend g_s6 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 30 (extend g_s7 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 36 (extend g_s7 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 56 (extend g_s7 13 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 4 30 _ sub' cert_7
  · exact good_sound (a := 4139) (b := 11348) sub' (by decide)
  · exact good_sound (a := 8280) (b := 8103) sub' (by decide)
  · exact good_sound (a := 8280) (b := 8103) sub' (by decide)
  · exact sound deg 5 36 _ sub' cert_8
  · exact good_sound (a := 4155) (b := 10304) sub' (by decide)
  · exact good_sound (a := 4139) (b := 12244) sub' (by decide)
  · exact good_sound (a := 4139) (b := 12116) sub' (by decide)
  · exact good_sound (a := 4139) (b := 11860) sub' (by decide)
  · exact good_sound (a := 4139) (b := 11344) sub' (by decide)
  · exact good_sound (a := 4155) (b := 10304) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 57 (extend g_s6 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 58 (extend g_s6 11 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24696) (b := 3975) sub' (by decide)
  · exact good_sound (a := 24696) (b := 3078) sub' (by decide)
  · exact good_sound (a := 24696) (b := 3078) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 107) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24696) (b := 3974) sub' (by decide)
  · exact good_sound (a := 24696) (b := 3846) sub' (by decide)
  · exact good_sound (a := 24696) (b := 3590) sub' (by decide)
  · exact good_sound (a := 24696) (b := 3078) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24696) (b := 8071) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_10
  · exact sound deg 2 58 _ sub' cert_11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 59 (extend g_s5 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 69 (extend g_s5 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 70 (extend g_s5 10 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact sound deg 5 59 _ sub' cert_12
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_13
  · exact sound deg 2 70 _ sub' cert_14

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 30816) sub' (by decide)
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact good_sound (a := 12) (b := 30816) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24650) (b := 8117) sub' (by decide)
  · exact good_sound (a := 138) (b := 30816) sub' (by decide)
  · exact good_sound (a := 268) (b := 30816) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact good_sound (a := 1032) (b := 30816) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 4107) (b := 26720) sub' (by decide)
  · exact good_sound (a := 24586) (b := 8181) sub' (by decide)
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

private def g_s8 : Graph := extend g_s3 4 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 72 (extend g_s8 3 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 30816) sub' (by decide)
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact good_sound (a := 12) (b := 30816) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24650) (b := 8117) sub' (by decide)
  · exact good_sound (a := 138) (b := 30816) sub' (by decide)
  · exact good_sound (a := 268) (b := 30816) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact good_sound (a := 1032) (b := 30816) sub' (by decide)
  · exact sound deg 6 72 _ sub' cert_15
  · exact good_sound (a := 4107) (b := 26720) sub' (by decide)
  · exact good_sound (a := 24586) (b := 8181) sub' (by decide)
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 88 (extend g_s3 4 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27) (b := 30816) sub' (by decide)
  · exact good_sound (a := 26) (b := 30816) sub' (by decide)
  · exact good_sound (a := 28) (b := 30816) sub' (by decide)
  · exact good_sound (a := 24) (b := 30816) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 154) (b := 30816) sub' (by decide)
  · exact good_sound (a := 284) (b := 30816) sub' (by decide)
  · exact good_sound (a := 538) (b := 30816) sub' (by decide)
  · exact good_sound (a := 1048) (b := 30816) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4123) (b := 26720) sub' (by decide)
  · exact node_8 deg sub'
  · exact sound deg 5 88 _ sub' cert_16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 96 (extend g_0 14 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4139) (b := 27732) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4139) (b := 26704) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 4155) (b := 26688) sub' (by decide)
  · exact good_sound (a := 4139) (b := 28628) sub' (by decide)
  · exact good_sound (a := 4139) (b := 28500) sub' (by decide)
  · exact good_sound (a := 4139) (b := 28244) sub' (by decide)
  · exact good_sound (a := 4139) (b := 27728) sub' (by decide)
  · exact good_sound (a := 4155) (b := 26688) sub' (by decide)
  · exact sound deg 3 96 _ sub' cert_17
  · exact good_sound (a := 4155) (b := 26688) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30193

theorem PEqualNP.Outside.L_lib_30193 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [0, 6], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30193.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
