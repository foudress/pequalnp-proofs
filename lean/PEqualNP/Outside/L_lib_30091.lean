import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30091

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 14], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 14 ∧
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
  a.testBit 10 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 69, 1, 70, 18, 0, 71, 72, 73, 40, 74, 75, 76, 77]), (4, [78, 79, 80, 2, 0, 0, 3, 81, 82, 83, 80, 80, 80, 84, 0]), (13, [85, 86, 87, 0, 0, 88, 89, 90, 91, 92, 87, 87, 87, 0, 89]), (1, [93, 0, 0, 4, 94, 93, 95, 93, 93, 93, 0, 96, 97, 98, 93]), (10, [99, 100, 0, 0, 101, 102, 103, 104, 105, 106, 0, 107, 108, 109, 5]), (13, [85, 86, 110, 0, 0, 88, 6, 90, 111, 112, 110, 110, 110, 0, 113]), (14, [114, 115, 116, 117, 118, 0, 0, 119, 120, 121, 7, 122, 123, 124, 0]), (12, [125, 126, 127, 8, 0, 128, 13, 129, 130, 131, 127, 127, 0, 0, 132]), (9, [133, 0, 0, 134, 135, 133, 9, 133, 133, 0, 136, 11, 12, 137, 133]), (3, [10, 138, 139, 0, 0, 0, 140, 141, 142, 143, 144, 145, 146, 147, 140]), (5, [0, 148, 149, 149, 150, 0, 0, 151, 152, 153, 149, 154, 155, 156, 157]), (2, [158, 159, 0, 0, 160, 161, 162, 163, 164, 165, 166, 0, 167, 168, 169]), (11, [170, 171, 172, 0, 173, 174, 175, 176, 177, 178, 172, 0, 0, 179, 180]), (9, [133, 0, 0, 134, 181, 133, 14, 133, 133, 0, 136, 16, 17, 137, 133]), (3, [15, 138, 139, 0, 0, 0, 140, 141, 142, 143, 144, 145, 182, 147, 140]), (5, [0, 148, 149, 149, 150, 0, 0, 151, 152, 153, 149, 154, 155, 156, 157]), (2, [158, 159, 0, 0, 160, 161, 162, 163, 164, 165, 166, 0, 167, 183, 169]), (11, [170, 171, 172, 0, 173, 174, 175, 176, 177, 178, 172, 0, 0, 184, 180]), (3, [185, 186, 187, 0, 0, 0, 188, 189, 190, 191, 144, 192, 193, 194, 19]), (4, [195, 196, 197, 197, 0, 0, 20, 198, 199, 200, 197, 201, 202, 203, 0]), (13, [204, 205, 206, 0, 0, 207, 21, 208, 209, 210, 206, 206, 206, 0, 207]), (14, [114, 211, 116, 212, 118, 0, 0, 119, 120, 213, 22, 122, 123, 124, 0]), (10, [214, 100, 0, 0, 101, 23, 103, 215, 216, 106, 0, 107, 108, 109, 27]), (9, [217, 0, 0, 134, 135, 217, 24, 217, 217, 0, 136, 218, 219, 137, 217]), (5, [0, 148, 149, 149, 220, 0, 0, 25, 26, 221, 222, 223, 224, 225, 226]), (0, [0, 0, 227, 228, 229, 230, 231, 0, 232, 233, 234, 235, 236, 237, 231]), (7, [238, 0, 239, 240, 241, 242, 238, 0, 0, 243, 244, 245, 246, 247, 238]), (12, [248, 249, 250, 28, 0, 251, 34, 252, 253, 254, 250, 250, 0, 0, 251]), (9, [217, 0, 0, 134, 135, 217, 29, 217, 217, 0, 136, 32, 33, 137, 217]), (5, [0, 148, 149, 149, 220, 0, 0, 30, 31, 221, 149, 223, 224, 225, 226]), (0, [0, 0, 227, 228, 229, 230, 231, 0, 232, 233, 234, 235, 236, 237, 231]), (7, [238, 0, 239, 240, 241, 242, 238, 0, 0, 243, 244, 245, 246, 247, 238])]
private def br_1 : List (Nat × List Nat) := [(2, [255, 159, 0, 0, 160, 256, 162, 257, 258, 259, 260, 0, 167, 168, 261]), (11, [262, 171, 263, 0, 173, 264, 175, 265, 266, 267, 263, 0, 0, 179, 268]), (9, [217, 0, 0, 134, 181, 217, 35, 217, 217, 0, 136, 38, 39, 137, 217]), (5, [0, 148, 149, 149, 220, 0, 0, 36, 37, 221, 149, 223, 224, 225, 226]), (0, [0, 0, 227, 228, 229, 230, 231, 0, 232, 233, 234, 235, 236, 237, 231]), (7, [238, 0, 239, 240, 241, 242, 238, 0, 0, 243, 244, 245, 246, 247, 238]), (2, [255, 159, 0, 0, 160, 256, 162, 257, 258, 259, 260, 0, 167, 183, 261]), (11, [262, 171, 263, 0, 173, 264, 175, 265, 266, 267, 263, 0, 0, 184, 268]), (1, [41, 0, 0, 43, 94, 50, 95, 57, 62, 269, 0, 96, 97, 98, 95]), (5, [0, 270, 271, 271, 272, 0, 0, 273, 274, 275, 271, 276, 277, 278, 42]), (4, [279, 280, 281, 281, 0, 0, 93, 282, 283, 284, 281, 285, 286, 287, 0]), (4, [288, 44, 289, 49, 0, 0, 290, 291, 292, 293, 289, 289, 289, 294, 0]), (13, [295, 45, 110, 0, 0, 296, 297, 298, 111, 112, 110, 110, 110, 0, 299]), (14, [300, 301, 301, 302, 118, 0, 0, 303, 304, 305, 46, 122, 123, 124, 0]), (9, [306, 0, 0, 307, 308, 306, 306, 306, 306, 0, 136, 47, 48, 309, 306]), (2, [310, 159, 0, 0, 311, 312, 313, 314, 164, 165, 166, 0, 315, 316, 317]), (11, [318, 171, 172, 0, 319, 320, 321, 322, 177, 178, 172, 0, 0, 323, 324]), (13, [295, 89, 110, 0, 0, 296, 297, 298, 111, 112, 110, 110, 110, 0, 89]), (3, [325, 326, 327, 0, 0, 0, 328, 329, 330, 331, 144, 332, 333, 334, 51]), (4, [335, 52, 281, 281, 0, 0, 93, 336, 283, 284, 281, 285, 286, 287, 0]), (13, [337, 53, 338, 0, 0, 299, 339, 340, 341, 342, 338, 338, 338, 0, 299]), (14, [300, 301, 301, 343, 118, 0, 0, 303, 304, 305, 54, 122, 123, 124, 0]), (9, [306, 0, 0, 307, 308, 306, 306, 306, 306, 0, 136, 55, 56, 309, 306]), (2, [344, 159, 0, 0, 311, 317, 313, 345, 346, 347, 166, 0, 315, 316, 317]), (11, [348, 171, 172, 0, 319, 324, 321, 349, 350, 351, 172, 0, 0, 323, 324]), (0, [0, 0, 352, 352, 352, 352, 58, 0, 353, 354, 352, 355, 356, 357, 60]), (4, [59, 358, 281, 281, 0, 0, 93, 359, 283, 284, 281, 285, 286, 287, 0]), (5, [0, 360, 271, 271, 272, 0, 0, 360, 360, 360, 271, 276, 277, 278, 279]), (4, [61, 358, 281, 281, 0, 0, 93, 359, 283, 284, 281, 285, 286, 287, 0]), (5, [0, 361, 271, 271, 272, 0, 0, 231, 274, 275, 271, 276, 277, 278, 279]), (14, [362, 363, 116, 63, 118, 0, 0, 364, 363, 363, 64, 122, 123, 124, 0]), (3, [365, 366, 327, 0, 0, 0, 328, 367, 366, 366, 144, 332, 333, 334, 212])]
private def br_2 : List (Nat × List Nat) := [(5, [0, 270, 271, 271, 272, 0, 0, 65, 66, 368, 271, 276, 277, 278, 68]), (0, [0, 0, 369, 369, 369, 369, 231, 0, 370, 371, 369, 372, 373, 374, 231]), (7, [238, 0, 375, 375, 375, 375, 238, 0, 0, 67, 375, 376, 377, 378, 238]), (8, [379, 380, 0, 381, 382, 381, 380, 379, 0, 0, 381, 383, 384, 385, 380]), (4, [279, 280, 281, 281, 0, 0, 93, 282, 386, 387, 281, 285, 286, 287, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(1067, 30804), (1071, 16464), (1067, 31700), (1067, 31572), (1067, 31316), (1071, 30800), (1071, 28752), (1071, 24656), (1087, 16448), (7191, 16488), (7190, 16488), (7188, 16488), (7318, 16488), (7444, 16488), (7700, 16488), (15380, 16488), (15367, 16504), (15366, 16504), (15364, 16504), (15399, 16472), (1048, 31719), (15494, 16504), (15620, 16504), (15876, 16504), (1116, 17315), (1453, 16466), (1469, 16450), (1453, 30802), (1453, 28754), (1453, 24658), (1027, 16504), (1026, 31741)]
private def lf_1 : List (Nat × Nat) := [(1106, 31661), (1059, 16472), (1090, 31677), (1154, 16504), (1794, 16504), (1538, 31229), (7250, 17325), (5202, 19373), (9298, 19373), (15364, 17403), (15620, 16635), (15876, 16635), (1112, 31655), (1128, 31639), (15813, 16410), (1128, 30740), (15430, 16408), (1132, 16400), (1128, 31638), (1128, 31510), (15813, 16922), (1132, 30736), (1132, 28688), (1132, 24592), (7175, 16504), (7174, 16504), (7172, 17403), (7207, 16472), (7302, 16504), (7428, 16635), (7684, 16635), (1112, 23463)]
private def lf_2 : List (Nat × Nat) := [(1116, 17313), (7254, 17321), (15430, 17329), (1977, 30790), (7254, 25513), (1038, 17377), (1036, 17377), (7223, 16456), (7223, 17352), (7223, 17224), (7223, 16968), (1032, 31735), (3084, 17377), (5132, 17377), (9228, 17377), (1086, 17345), (1068, 17345), (1039, 16432), (7604, 16459), (7476, 16587), (7732, 16587), (1039, 30768), (1039, 28720), (1039, 24624), (1039, 16416), (1031, 16504), (1030, 31737), (1110, 31657), (1063, 16472), (1094, 31673), (1158, 16504), (1284, 16635)]
private def lf_3 : List (Nat × Nat) := [(1540, 16635), (1028, 31739), (5206, 19369), (9302, 23465), (1112, 17319), (3079, 16504), (3078, 29689), (3076, 29691), (3158, 29609), (3111, 16472), (3142, 29625), (3206, 16504), (3332, 16635), (3588, 16635), (11350, 21417), (1112, 19367), (7238, 17329), (13324, 17377), (9302, 19369), (11334, 21425), (1039, 16480), (1038, 16480), (1036, 16480), (1098, 31669), (1166, 16480), (1292, 16480), (1548, 16480), (3084, 16480), (13324, 16480), (9228, 16480), (1055, 16480), (1054, 16480)]
private def lf_4 : List (Nat × Nat) := [(1052, 16480), (1182, 16480), (1308, 16480), (1564, 16480), (3100, 16480), (5148, 16480), (9244, 16480), (15367, 16480), (15366, 16480), (15364, 16480), (1114, 31653), (15494, 16480), (15620, 16480), (15876, 16480), (1128, 30742), (7284, 16392), (1128, 31254), (1027, 16480), (1154, 16480), (1794, 16480), (1118, 17313), (8113, 16462), (6065, 18510), (1084, 17345), (1594, 31173), (1056, 31711), (3132, 17345), (5180, 17345), (9276, 17345), (1118, 16416), (1210, 30789), (7350, 16457)]
private def lf_5 : List (Nat × Nat) := [(1198, 16465), (1118, 16417), (1214, 16449), (1214, 17217), (1214, 16961), (1081, 30790), (1214, 30785), (1214, 28737), (1214, 24641), (1340, 16577), (1850, 30917), (7476, 16585), (1324, 16593), (1118, 16545), (1340, 17089), (1209, 30790), (1340, 30913), (1340, 28865), (1340, 24769), (7175, 16480), (7174, 16480), (7172, 16480), (1114, 23461), (7302, 16480), (7428, 16480), (7684, 16480), (1031, 16480), (1114, 17317), (1158, 16480), (1284, 16480), (1540, 16480), (1028, 31737)]
private def lf_6 : List (Nat × Nat) := [(4025, 16454), (3079, 16480), (3076, 29689), (1114, 19365), (3206, 16480), (3332, 16480), (3588, 16480), (6073, 18502), (1469, 16962), (1066, 31701), (1068, 17347), (1084, 17347), (1468, 16451), (1340, 16579), (1596, 16579), (3132, 17347), (5180, 17347), (9276, 17347), (1055, 16416), (1054, 16416), (1052, 17379), (1182, 16416), (1308, 16611), (1564, 16611), (3100, 17379), (5148, 17379), (9244, 17379), (7573, 16490), (7188, 17387), (7252, 17323), (7572, 16491), (7444, 16619)]
private def lf_7 : List (Nat × Nat) := [(7700, 16619), (15380, 17387), (15749, 16506), (15781, 16474), (15428, 17339), (15748, 16507), (1050, 31717), (1144, 31623), (1144, 30726), (15366, 16408), (1144, 31622), (1144, 31494), (1144, 31238), (1054, 17377), (7190, 17385), (15366, 17393), (7190, 25577), (1413, 16506), (1046, 31721), (1445, 16474), (1092, 31675), (1412, 16507), (5142, 19433), (9222, 23545), (1050, 17381), (3461, 16506), (3094, 29673), (3493, 16474), (3140, 29627), (3460, 16507), (11270, 21489), (1050, 19429)]
private def lf_8 : List (Nat × Nat) := [(1421, 16482), (1034, 31733), (1036, 17379), (1100, 17315), (1420, 16483), (1292, 16611), (1548, 16611), (3084, 17379), (13324, 17379), (9228, 17379), (1437, 16482), (1436, 16483), (15749, 16482), (15364, 17379), (15428, 17315), (15748, 16483), (15620, 16611), (15876, 16611), (7190, 16392), (1413, 16482), (1412, 16483), (1284, 16611), (1540, 16611), (3461, 16482), (3460, 16483), (3332, 16611), (3588, 16611), (1085, 17346), (1341, 16578), (1597, 16578), (3133, 17346), (5181, 17346)]
private def lf_9 : List (Nat × Nat) := [(9277, 17346), (1054, 16481), (1182, 16481), (1117, 17314), (1086, 16449), (1148, 17283), (1148, 17154), (1148, 17282), (7284, 17291), (7284, 17162), (7284, 17290), (1578, 31189), (1085, 17218), (1194, 31573), (1194, 31317), (3133, 17218), (5181, 17218), (9277, 17218), (1213, 17218), (3261, 17218), (5309, 17218), (9405, 17218), (1449, 30806), (1725, 16706), (1320, 31447), (1709, 16722), (1709, 31058), (1709, 29010), (1709, 24914), (1308, 16416), (1564, 16416)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 69 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 69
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

private def g_s1 : Graph := extend g_0 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 4 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 6

private def g_s3 : Graph := extend g_s2 1 3

private def g_s4 : Graph := extend g_s3 10 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s4 13 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15367) (b := 16504) sub' (by decide)
  · exact good_sound (a := 15366) (b := 16504) sub' (by decide)
  · exact good_sound (a := 15364) (b := 17403) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15399) (b := 16472) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 15494) (b := 16504) sub' (by decide)
  · exact good_sound (a := 15620) (b := 16635) sub' (by decide)
  · exact good_sound (a := 15876) (b := 16635) sub' (by decide)
  · exact good_sound (a := 15364) (b := 17403) sub' (by decide)
  · exact good_sound (a := 15364) (b := 17403) sub' (by decide)
  · exact good_sound (a := 15364) (b := 17403) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1112) (b := 31655) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 16504) sub' (by decide)
  · exact good_sound (a := 1026) (b := 31741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 31661) sub' (by decide)
  · exact good_sound (a := 1059) (b := 16472) sub' (by decide)
  · exact good_sound (a := 1090) (b := 31677) sub' (by decide)
  · exact good_sound (a := 1154) (b := 16504) sub' (by decide)
  · exact good_sound (a := 1794) (b := 16504) sub' (by decide)
  · exact good_sound (a := 1538) (b := 31229) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7250) (b := 17325) sub' (by decide)
  · exact good_sound (a := 5202) (b := 19373) sub' (by decide)
  · exact good_sound (a := 9298) (b := 19373) sub' (by decide)
  · exact node_4 deg sub'

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1116) (b := 17315) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1453) (b := 16466) sub' (by decide)
  · exact good_sound (a := 1116) (b := 17315) sub' (by decide)
  · exact good_sound (a := 1469) (b := 16450) sub' (by decide)
  · exact good_sound (a := 1116) (b := 17315) sub' (by decide)
  · exact good_sound (a := 1116) (b := 17315) sub' (by decide)
  · exact good_sound (a := 1116) (b := 17315) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)
  · exact good_sound (a := 1453) (b := 28754) sub' (by decide)
  · exact good_sound (a := 1453) (b := 24658) sub' (by decide)
  · exact good_sound (a := 1116) (b := 17315) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7191) (b := 16488) sub' (by decide)
  · exact good_sound (a := 7190) (b := 16488) sub' (by decide)
  · exact good_sound (a := 7188) (b := 16488) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 7318) (b := 16488) sub' (by decide)
  · exact good_sound (a := 7444) (b := 16488) sub' (by decide)
  · exact good_sound (a := 7700) (b := 16488) sub' (by decide)
  · exact good_sound (a := 7188) (b := 16488) sub' (by decide)
  · exact good_sound (a := 7188) (b := 16488) sub' (by decide)
  · exact good_sound (a := 7188) (b := 16488) sub' (by decide)
  · exact good_sound (a := 15380) (b := 16488) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s5 : Graph := extend g_0 6 5

private def g_s6 : Graph := extend g_s5 3 14

private def g_s7 : Graph := extend g_s6 4 6

private def g_s8 : Graph := extend g_s7 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 22 (extend g_s8 14 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1128) (b := 31639) sub' (by decide)
  · exact good_sound (a := 1128) (b := 30742) sub' (by decide)
  · exact good_sound (a := 1128) (b := 30740) sub' (by decide)
  · exact good_sound (a := 7284) (b := 16392) sub' (by decide)
  · exact good_sound (a := 1132) (b := 16400) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1128) (b := 31638) sub' (by decide)
  · exact good_sound (a := 1128) (b := 31510) sub' (by decide)
  · exact good_sound (a := 1128) (b := 31254) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_2
  · exact good_sound (a := 1132) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1132) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1132) (b := 24592) sub' (by decide)
  · exact absurd rfl hne

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15367) (b := 16480) sub' (by decide)
  · exact good_sound (a := 15366) (b := 16480) sub' (by decide)
  · exact good_sound (a := 15364) (b := 16480) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 15494) (b := 16480) sub' (by decide)
  · exact good_sound (a := 15620) (b := 16480) sub' (by decide)
  · exact good_sound (a := 15876) (b := 16480) sub' (by decide)
  · exact good_sound (a := 15364) (b := 16480) sub' (by decide)
  · exact good_sound (a := 15364) (b := 16480) sub' (by decide)
  · exact good_sound (a := 15364) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1055) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1054) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1052) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1052) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 1182) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1308) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1564) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1052) (b := 16480) sub' (by decide)
  · exact good_sound (a := 3100) (b := 16480) sub' (by decide)
  · exact good_sound (a := 5148) (b := 16480) sub' (by decide)
  · exact good_sound (a := 9244) (b := 16480) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1039) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1038) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1036) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1098) (b := 31669) sub' (by decide)
  · exact good_sound (a := 1166) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1292) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1548) (b := 16480) sub' (by decide)
  · exact good_sound (a := 1032) (b := 31735) sub' (by decide)
  · exact good_sound (a := 3084) (b := 16480) sub' (by decide)
  · exact good_sound (a := 13324) (b := 16480) sub' (by decide)
  · exact good_sound (a := 9228) (b := 16480) sub' (by decide)
  · exact node_6 deg sub'

private def g_s9 : Graph := extend g_0 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 41 (extend g_s9 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 43 (extend g_s9 1 3) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 51 (extend g_s10 3 14) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1421) (b := 16482) sub' (by decide)
  · exact good_sound (a := 1034) (b := 31733) sub' (by decide)
  · exact good_sound (a := 1036) (b := 17379) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1100) (b := 17315) sub' (by decide)
  · exact good_sound (a := 1420) (b := 16483) sub' (by decide)
  · exact good_sound (a := 1292) (b := 16611) sub' (by decide)
  · exact good_sound (a := 1548) (b := 16611) sub' (by decide)
  · exact good_sound (a := 1032) (b := 31735) sub' (by decide)
  · exact good_sound (a := 3084) (b := 17379) sub' (by decide)
  · exact good_sound (a := 13324) (b := 17379) sub' (by decide)
  · exact good_sound (a := 9228) (b := 17379) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 57 (extend g_s9 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 62 (extend g_s9 1 8) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 41 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 43 _ sub' cert_4
  · exact good_sound (a := 1453) (b := 16466) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 1469) (b := 16450) sub' (by decide)
  · exact sound deg 4 57 _ sub' cert_6
  · exact sound deg 5 62 _ sub' cert_7
  · exact good_sound (a := 1469) (b := 16962) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)
  · exact good_sound (a := 1453) (b := 28754) sub' (by decide)
  · exact good_sound (a := 1453) (b := 24658) sub' (by decide)
  · exact good_sound (a := 1469) (b := 16450) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 30804) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1071) (b := 16464) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 1067) (b := 31700) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31572) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31316) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 1071) (b := 30800) sub' (by decide)
  · exact good_sound (a := 1071) (b := 28752) sub' (by decide)
  · exact good_sound (a := 1071) (b := 24656) sub' (by decide)
  · exact good_sound (a := 1087) (b := 16448) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30091

theorem PEqualNP.Outside.L_lib_30091 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 14], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30091.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
