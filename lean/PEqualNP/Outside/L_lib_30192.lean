import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30192

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [5, 12], [4, 5], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 5 ∧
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
  a.testBit 3 && b.testBit 5 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [81, 1, 0, 0, 0, 81, 19, 81, 81, 81, 82, 83, 84, 49, 65]), (12, [2, 85, 3, 86, 0, 0, 87, 6, 10, 88, 86, 86, 0, 89, 90]), (14, [0, 0, 91, 92, 92, 93, 92, 94, 95, 96, 97, 98, 99, 92, 0]), (9, [100, 0, 0, 4, 101, 100, 102, 100, 100, 0, 103, 104, 105, 102, 102]), (14, [0, 0, 5, 92, 92, 106, 92, 107, 108, 109, 97, 98, 99, 92, 0]), (1, [110, 0, 0, 0, 111, 110, 112, 110, 110, 110, 113, 114, 115, 112, 112]), (0, [0, 0, 116, 7, 117, 118, 119, 0, 120, 121, 122, 123, 124, 119, 119]), (5, [0, 125, 125, 8, 126, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134]), (14, [0, 0, 135, 92, 92, 136, 92, 9, 137, 138, 97, 98, 99, 92, 0]), (9, [100, 0, 0, 107, 107, 100, 107, 100, 100, 0, 103, 104, 105, 107, 107]), (7, [139, 0, 140, 11, 141, 139, 142, 0, 0, 18, 143, 144, 145, 142, 142]), (5, [0, 146, 146, 12, 147, 0, 0, 15, 148, 149, 150, 151, 152, 153, 154]), (14, [0, 0, 155, 92, 92, 156, 92, 157, 13, 14, 97, 98, 99, 92, 0]), (9, [100, 0, 0, 108, 108, 100, 108, 100, 100, 0, 103, 104, 105, 108, 108]), (9, [100, 0, 0, 109, 109, 100, 109, 100, 100, 0, 103, 104, 105, 109, 109]), (0, [0, 0, 158, 127, 127, 118, 127, 0, 16, 17, 159, 160, 161, 162, 163]), (9, [164, 0, 0, 164, 164, 165, 164, 165, 165, 0, 166, 167, 168, 169, 170]), (9, [171, 0, 0, 171, 171, 165, 171, 165, 165, 0, 166, 167, 168, 172, 173]), (9, [100, 0, 0, 174, 175, 100, 176, 100, 100, 0, 103, 104, 105, 176, 176]), (4, [20, 177, 24, 178, 0, 0, 0, 26, 39, 179, 180, 181, 182, 183, 184]), (14, [0, 0, 185, 21, 23, 186, 186, 187, 188, 189, 190, 191, 192, 186, 0]), (1, [193, 0, 0, 0, 22, 194, 194, 193, 193, 195, 196, 197, 198, 194, 194]), (12, [199, 85, 111, 86, 0, 0, 200, 201, 202, 88, 86, 86, 0, 203, 204]), (12, [205, 85, 206, 86, 0, 0, 87, 207, 208, 88, 86, 86, 0, 89, 90]), (1, [209, 0, 0, 0, 25, 209, 209, 209, 209, 209, 210, 211, 212, 209, 209]), (12, [199, 85, 111, 86, 0, 0, 87, 201, 202, 88, 86, 86, 0, 89, 90]), (0, [0, 0, 213, 27, 36, 118, 214, 0, 215, 216, 122, 123, 124, 214, 214]), (1, [217, 0, 0, 0, 28, 217, 217, 29, 33, 218, 219, 220, 221, 217, 217]), (12, [222, 85, 111, 86, 0, 0, 87, 201, 202, 88, 86, 86, 0, 89, 90]), (12, [222, 85, 112, 86, 0, 0, 87, 30, 223, 88, 86, 86, 0, 89, 90]), (5, [0, 224, 225, 31, 126, 0, 0, 224, 224, 224, 226, 227, 228, 229, 230]), (14, [0, 0, 110, 193, 193, 231, 193, 32, 232, 233, 234, 235, 236, 193, 0])]
private def br_1 : List (Nat × List Nat) := [(9, [100, 0, 0, 237, 237, 100, 238, 100, 100, 0, 103, 104, 105, 239, 240]), (14, [0, 0, 110, 193, 193, 231, 193, 34, 241, 242, 234, 235, 236, 193, 0]), (7, [139, 0, 243, 244, 244, 139, 245, 0, 0, 35, 143, 144, 145, 245, 245]), (8, [246, 247, 0, 248, 248, 246, 249, 246, 0, 0, 250, 251, 252, 253, 254]), (12, [37, 85, 255, 86, 0, 0, 87, 117, 256, 88, 86, 86, 0, 89, 90]), (14, [0, 0, 257, 38, 94, 231, 231, 94, 241, 242, 258, 259, 260, 231, 0]), (1, [193, 0, 0, 0, 199, 193, 217, 193, 193, 193, 261, 262, 263, 217, 217]), (1, [264, 0, 0, 0, 40, 264, 264, 264, 41, 265, 266, 267, 268, 264, 264]), (12, [199, 85, 111, 86, 0, 0, 87, 201, 202, 88, 86, 86, 0, 89, 90]), (9, [100, 0, 0, 269, 269, 100, 42, 100, 100, 0, 103, 104, 105, 47, 48]), (7, [139, 0, 270, 43, 45, 139, 271, 0, 0, 272, 143, 144, 145, 271, 271]), (12, [273, 85, 112, 86, 0, 0, 87, 274, 44, 88, 86, 86, 0, 89, 90]), (14, [0, 0, 110, 193, 193, 275, 193, 245, 276, 277, 234, 235, 236, 193, 0]), (14, [0, 0, 110, 193, 193, 275, 193, 245, 46, 277, 234, 235, 236, 193, 0]), (12, [95, 85, 111, 86, 0, 0, 87, 137, 141, 88, 86, 86, 0, 89, 90]), (14, [0, 0, 110, 193, 193, 275, 193, 239, 278, 277, 234, 235, 236, 193, 0]), (14, [0, 0, 110, 193, 193, 275, 193, 240, 279, 277, 234, 235, 236, 193, 0]), (6, [0, 280, 50, 281, 281, 52, 0, 53, 60, 282, 283, 284, 285, 0, 286]), (12, [287, 85, 51, 86, 0, 0, 87, 288, 289, 88, 86, 86, 0, 290, 90]), (1, [291, 0, 0, 0, 111, 291, 112, 291, 291, 291, 292, 293, 294, 295, 296]), (4, [297, 177, 298, 178, 0, 0, 0, 299, 300, 179, 180, 181, 182, 301, 184]), (9, [100, 0, 0, 302, 302, 100, 302, 302, 302, 0, 303, 304, 305, 54, 57]), (12, [306, 85, 102, 86, 0, 0, 87, 55, 56, 88, 86, 86, 0, 307, 90]), (14, [0, 0, 135, 308, 207, 136, 136, 308, 137, 138, 308, 308, 308, 136, 0]), (0, [0, 0, 309, 310, 256, 311, 312, 0, 313, 314, 315, 316, 317, 318, 319]), (12, [306, 85, 102, 86, 0, 0, 87, 58, 59, 88, 86, 86, 0, 307, 90]), (14, [0, 0, 135, 320, 320, 136, 320, 320, 320, 320, 321, 322, 323, 136, 0]), (0, [0, 0, 309, 324, 256, 311, 312, 0, 313, 314, 315, 316, 317, 318, 319]), (9, [100, 0, 0, 325, 325, 100, 325, 302, 325, 0, 326, 327, 328, 61, 63]), (12, [329, 85, 102, 86, 0, 0, 87, 330, 62, 88, 86, 86, 0, 331, 90]), (14, [0, 0, 155, 332, 208, 156, 156, 308, 332, 333, 332, 332, 332, 156, 0]), (12, [329, 85, 102, 86, 0, 0, 87, 330, 64, 88, 86, 86, 0, 331, 90])]
private def br_2 : List (Nat × List Nat) := [(14, [0, 0, 155, 334, 334, 156, 334, 320, 334, 334, 335, 336, 337, 156, 0]), (12, [66, 85, 67, 86, 0, 0, 87, 70, 75, 88, 86, 86, 0, 89, 90]), (13, [0, 338, 339, 340, 340, 341, 340, 342, 343, 344, 345, 346, 347, 0, 0]), (9, [100, 0, 0, 68, 101, 100, 102, 100, 100, 0, 103, 104, 105, 102, 102]), (13, [0, 338, 69, 340, 340, 348, 340, 349, 350, 351, 345, 346, 347, 0, 0]), (1, [352, 0, 0, 0, 111, 352, 112, 352, 352, 352, 353, 354, 355, 112, 356]), (0, [0, 0, 116, 71, 117, 118, 119, 0, 120, 121, 122, 123, 124, 119, 119]), (5, [0, 134, 134, 72, 126, 0, 0, 357, 358, 359, 360, 361, 362, 133, 134]), (13, [0, 338, 363, 340, 340, 364, 340, 73, 365, 344, 345, 346, 347, 0, 0]), (9, [100, 0, 0, 349, 349, 100, 349, 349, 349, 0, 366, 367, 368, 349, 74]), (14, [0, 0, 135, 369, 207, 136, 136, 369, 137, 138, 369, 369, 369, 136, 0]), (7, [139, 0, 140, 76, 141, 139, 142, 0, 0, 80, 143, 144, 145, 142, 142]), (13, [0, 338, 370, 340, 340, 371, 340, 372, 77, 344, 345, 346, 347, 0, 0]), (1, [373, 0, 0, 0, 202, 373, 223, 373, 78, 374, 375, 376, 377, 223, 378]), (9, [100, 0, 0, 350, 350, 100, 350, 349, 350, 0, 379, 380, 381, 350, 79]), (14, [0, 0, 110, 193, 193, 156, 193, 245, 382, 333, 234, 235, 236, 193, 0]), (9, [100, 0, 0, 174, 175, 100, 176, 100, 100, 0, 103, 104, 105, 176, 176])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(24666, 933), (24666, 8101), (24666, 7077), (24666, 5029), (7178, 25589), (7176, 25591), (31818, 949), (7690, 25077), (31754, 1013), (23562, 9205), (7179, 24692), (24664, 935), (7179, 24672), (7179, 25588), (7179, 25460), (7179, 25204), (25688, 935), (30808, 935), (28760, 935), (24666, 929), (7180, 25585), (7180, 25569), (24666, 8097), (24666, 7073), (24666, 5025), (7180, 24672), (25560, 39), (25432, 167), (25176, 423), (24668, 931), (7180, 25587), (7180, 25571)]
private def lf_1 : List (Nat × Nat) := [(24668, 8099), (24668, 7075), (24668, 5027), (7306, 24693), (7306, 24689), (24666, 33), (7306, 24673), (7306, 25461), (7306, 25205), (24666, 7201), (24666, 6177), (24666, 4129), (89, 38), (7306, 48), (89, 934), (89, 806), (89, 550), (89, 8102), (89, 7078), (89, 5030), (89, 24614), (89, 16422), (7306, 24692), (7306, 24672), (7306, 25460), (7306, 25204), (24666, 161), (7946, 24821), (7436, 24817), (7436, 24801), (24666, 7329), (24666, 6305)]
private def lf_2 : List (Nat × Nat) := [(24666, 4257), (217, 38), (7436, 48), (217, 806), (217, 550), (91, 7200), (91, 6176), (91, 4128), (217, 24614), (217, 16422), (7946, 24692), (7436, 24672), (24792, 39), (7946, 24693), (1113, 934), (6233, 934), (4185, 934), (8281, 934), (16473, 934), (857, 166), (91, 928), (91, 8096), (91, 7072), (91, 5024), (9049, 166), (17241, 166), (601, 422), (8793, 422), (16985, 422), (7944, 24823), (7436, 25329), (7436, 25313)]
private def lf_3 : List (Nat × Nat) := [(26, 25573), (24, 25575), (538, 25061), (1048, 25575), (6168, 25575), (4120, 25575), (24602, 997), (16410, 9189), (27, 24676), (27, 24672), (27, 25572), (27, 25444), (27, 25188), (27, 31840), (27, 30816), (27, 28768), (24664, 931), (413, 24674), (413, 25186), (413, 31842), (413, 30818), (413, 28770), (7565, 24690), (31816, 951), (7564, 24691), (7436, 24819), (31752, 1015), (23560, 9207), (7179, 24688), (7180, 24688), (7306, 24688), (7436, 24688)]
private def lf_4 : List (Nat × Nat) := [(28, 25571), (28, 32739), (28, 31715), (28, 29667), (154, 24677), (154, 24673), (154, 25445), (154, 25189), (412, 24675), (412, 25187), (412, 31843), (412, 30819), (412, 28771), (7177, 25590), (7436, 24803), (89, 930), (7306, 52), (89, 8098), (89, 7074), (89, 5026), (89, 25506), (89, 17314), (154, 24672), (24924, 163), (25180, 163), (25688, 931), (30808, 931), (28760, 931), (920, 24679), (32712, 55), (25496, 103), (17304, 8295)]
private def lf_5 : List (Nat × Nat) := [(154, 25444), (154, 25188), (24796, 803), (152, 25447), (24792, 803), (24666, 417), (25308, 291), (408, 24679), (668, 24931), (24666, 7585), (24666, 6561), (24666, 4513), (24984, 103), (16792, 8295), (7180, 24689), (7436, 24689), (154, 24676), (154, 31840), (154, 30816), (154, 28768), (24664, 8099), (24664, 7075), (24664, 5027), (284, 24803), (284, 25315), (284, 31971), (284, 30947), (284, 28899), (792, 24807), (794, 24805), (284, 24801), (284, 25313)]
private def lf_6 : List (Nat × Nat) := [(7305, 25462), (7304, 25463), (284, 24672), (32584, 183), (284, 25184), (25368, 231), (17176, 8423), (90, 25509), (88, 25511), (602, 24997), (1112, 25511), (6232, 25511), (4184, 25511), (16474, 9125), (7179, 116), (7306, 116), (7946, 116), (15371, 116), (92, 931), (92, 8099), (92, 7075), (92, 5027), (92, 25507), (92, 17315), (27, 96), (28, 96), (154, 96), (284, 96), (8219, 96), (984, 24615), (2008, 24615), (7128, 24615)]
private def lf_7 : List (Nat × Nat) := [(5080, 24615), (7179, 1012), (15371, 1012), (32648, 119), (218, 24613), (16137, 246), (218, 33), (7436, 24673), (218, 25381), (218, 25125), (218, 32549), (218, 31525), (218, 29477), (218, 24609), (218, 16417), (17368, 8231), (18392, 8231), (23512, 8231), (21464, 8231), (24329, 246), (856, 24743), (1880, 24743), (7000, 24743), (4952, 24743), (7179, 884), (7306, 884), (15371, 884), (32520, 247), (7436, 25184), (17240, 8359), (18264, 8359), (23384, 8359)]
private def lf_8 : List (Nat × Nat) := [(21336, 8359), (8282, 17317), (7179, 8308), (8280, 17319), (7179, 8288), (7179, 9204), (7179, 9076), (8794, 16805), (9304, 17319), (14424, 17319), (12376, 17319), (7180, 8288), (9176, 16423), (9048, 16551), (8792, 16807), (8284, 931), (8284, 8099), (8284, 7075), (8284, 5027), (8284, 17315), (89, 17318), (89, 17190), (89, 16934), (89, 24486), (89, 23462), (89, 21414), (7306, 8308), (7306, 8288), (7306, 9076), (10200, 16423), (15320, 16423), (13272, 16423)]
private def lf_9 : List (Nat × Nat) := [(24456, 8311), (7946, 8308), (7436, 8288), (8408, 16423), (8540, 163), (8540, 675), (8540, 7331), (8540, 6307), (8540, 4259), (8540, 16547), (10072, 16551), (15192, 16551), (13144, 16551), (24328, 8439)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 81 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 81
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 1 (extend g_0 2 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 20 (extend g_s1 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 24 (extend g_s1 4 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 27 (extend g_s2 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 36 (extend g_s2 0 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 154) (b := 24677) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_3
  · exact sound deg 4 36 _ sub' cert_4
  · exact good_sound (a := 24666) (b := 33) sub' (by decide)
  · exact good_sound (a := 154) (b := 24673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 154) (b := 25445) sub' (by decide)
  · exact good_sound (a := 154) (b := 25189) sub' (by decide)
  · exact good_sound (a := 24666) (b := 7201) sub' (by decide)
  · exact good_sound (a := 24666) (b := 6177) sub' (by decide)
  · exact good_sound (a := 24666) (b := 4129) sub' (by decide)
  · exact good_sound (a := 154) (b := 24673) sub' (by decide)
  · exact good_sound (a := 154) (b := 24673) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 39 (extend g_s1 4 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 20 _ sub' cert_1
  · exact good_sound (a := 26) (b := 25573) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_2
  · exact good_sound (a := 24) (b := 25575) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact sound deg 6 39 _ sub' cert_5
  · exact good_sound (a := 538) (b := 25061) sub' (by decide)
  · exact good_sound (a := 1048) (b := 25575) sub' (by decide)
  · exact good_sound (a := 6168) (b := 25575) sub' (by decide)
  · exact good_sound (a := 4120) (b := 25575) sub' (by decide)
  · exact good_sound (a := 24602) (b := 997) sub' (by decide)
  · exact good_sound (a := 16410) (b := 9189) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 49 (extend g_0 2 13) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 2 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 66 (extend g_s3 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 67 (extend g_s3 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 70 (extend g_s3 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 75 (extend g_s3 12 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 66 _ sub' cert_7
  · exact good_sound (a := 7178) (b := 25589) sub' (by decide)
  · exact sound deg 4 67 _ sub' cert_8
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 31818) (b := 949) sub' (by decide)
  · exact sound deg 6 70 _ sub' cert_9
  · exact sound deg 6 75 _ sub' cert_10
  · exact good_sound (a := 7690) (b := 25077) sub' (by decide)
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 31754) (b := 1013) sub' (by decide)
  · exact good_sound (a := 23562) (b := 9205) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24666) (b := 933) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24666) (b := 933) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 24666) (b := 933) sub' (by decide)
  · exact good_sound (a := 24666) (b := 933) sub' (by decide)
  · exact good_sound (a := 24666) (b := 933) sub' (by decide)
  · exact good_sound (a := 24666) (b := 8101) sub' (by decide)
  · exact good_sound (a := 24666) (b := 7077) sub' (by decide)
  · exact good_sound (a := 24666) (b := 5029) sub' (by decide)
  · exact sound deg 5 49 _ sub' cert_6
  · exact node_3 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30192

theorem PEqualNP.Outside.L_lib_30192 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [5, 12], [4, 5], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30192.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
