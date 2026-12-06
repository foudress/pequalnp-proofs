import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29839

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [77, 1, 78, 34, 79, 0, 0, 80, 81, 50, 82, 0, 83]), (6, [0, 0, 84, 2, 85, 17, 0, 86, 87, 25, 88, 89, 32]), (4, [90, 91, 91, 3, 0, 0, 4, 92, 93, 94, 91, 0, 95]), (10, [96, 97, 97, 0, 0, 98, 99, 100, 101, 102, 0, 99, 103]), (9, [104, 105, 0, 0, 106, 107, 108, 109, 110, 0, 111, 5, 112]), (10, [96, 97, 97, 0, 0, 98, 6, 100, 101, 102, 0, 113, 103]), (1, [114, 0, 0, 7, 115, 116, 117, 118, 119, 0, 120, 12, 121]), (2, [122, 123, 0, 0, 8, 124, 10, 125, 126, 127, 0, 128, 129]), (8, [130, 0, 0, 131, 132, 130, 9, 130, 0, 133, 134, 130, 130]), (12, [0, 135, 135, 135, 135, 136, 0, 137, 138, 139, 140, 136, 0]), (8, [141, 0, 0, 142, 143, 141, 11, 141, 0, 144, 145, 141, 141]), (12, [0, 135, 135, 146, 147, 148, 0, 137, 138, 149, 150, 148, 0]), (2, [122, 123, 0, 0, 13, 124, 15, 125, 126, 127, 0, 151, 129]), (8, [130, 0, 0, 131, 132, 130, 14, 130, 0, 133, 134, 130, 130]), (12, [0, 135, 135, 135, 135, 136, 0, 137, 152, 139, 140, 136, 0]), (8, [141, 0, 0, 142, 143, 141, 16, 141, 0, 144, 145, 141, 141]), (12, [0, 135, 135, 146, 147, 148, 0, 137, 152, 149, 150, 148, 0]), (3, [153, 154, 154, 0, 0, 0, 155, 156, 157, 158, 159, 18, 160]), (4, [161, 162, 162, 162, 0, 0, 19, 163, 164, 165, 166, 0, 167]), (10, [168, 169, 169, 0, 0, 113, 20, 170, 171, 172, 0, 113, 173]), (2, [174, 175, 0, 0, 21, 151, 23, 176, 177, 178, 0, 151, 179]), (8, [130, 0, 0, 131, 132, 130, 22, 130, 0, 180, 134, 130, 130]), (12, [0, 135, 135, 135, 135, 136, 0, 137, 152, 181, 140, 136, 0]), (8, [141, 0, 0, 142, 143, 141, 24, 141, 0, 144, 145, 141, 141]), (12, [0, 135, 135, 146, 147, 148, 0, 137, 152, 149, 150, 148, 0]), (1, [182, 0, 0, 183, 26, 184, 117, 185, 186, 0, 27, 28, 187]), (10, [188, 189, 189, 0, 0, 190, 191, 192, 193, 191, 0, 191, 194]), (2, [195, 196, 0, 0, 197, 198, 199, 200, 201, 199, 0, 199, 202]), (9, [29, 105, 0, 0, 203, 30, 204, 109, 110, 0, 205, 204, 31]), (12, [0, 206, 207, 208, 209, 210, 0, 211, 212, 206, 213, 210, 0]), (3, [214, 215, 215, 0, 0, 0, 216, 217, 218, 216, 219, 216, 220]), (5, [221, 222, 222, 222, 223, 0, 0, 224, 225, 226, 227, 228, 0])]
private def br_1 : List (Nat × List Nat) := [(5, [229, 230, 230, 230, 231, 0, 0, 232, 233, 234, 235, 33, 0]), (4, [161, 162, 162, 162, 0, 0, 236, 163, 164, 165, 166, 0, 237]), (10, [238, 239, 239, 0, 0, 240, 241, 242, 243, 244, 0, 35, 245]), (2, [246, 247, 0, 0, 36, 248, 249, 250, 251, 252, 0, 43, 253]), (12, [0, 254, 37, 254, 254, 254, 0, 255, 152, 254, 256, 42, 0]), (3, [257, 258, 38, 0, 0, 0, 155, 259, 260, 261, 262, 263, 41]), (9, [207, 105, 0, 0, 264, 265, 108, 109, 110, 0, 266, 39, 267]), (6, [0, 0, 268, 40, 269, 154, 0, 270, 271, 215, 272, 154, 154]), (4, [273, 274, 274, 99, 0, 0, 113, 275, 276, 277, 91, 0, 278]), (5, [279, 226, 280, 226, 281, 0, 0, 282, 283, 226, 284, 285, 0]), (3, [286, 287, 287, 0, 0, 0, 288, 289, 290, 291, 292, 263, 293]), (12, [0, 254, 44, 254, 254, 254, 0, 255, 152, 254, 294, 49, 0]), (3, [257, 258, 45, 0, 0, 0, 155, 259, 260, 295, 296, 297, 48]), (9, [207, 105, 0, 0, 264, 265, 108, 109, 110, 0, 266, 46, 267]), (6, [0, 0, 268, 47, 269, 154, 0, 270, 271, 215, 272, 154, 154]), (4, [90, 91, 91, 99, 0, 0, 113, 92, 93, 94, 91, 0, 298]), (5, [279, 226, 280, 226, 281, 0, 0, 282, 283, 226, 284, 285, 0]), (3, [286, 287, 287, 0, 0, 0, 288, 289, 290, 291, 292, 297, 299]), (10, [300, 301, 301, 0, 0, 302, 303, 304, 305, 51, 0, 59, 306]), (6, [0, 0, 84, 102, 85, 172, 0, 86, 87, 52, 88, 89, 172]), (1, [182, 0, 0, 307, 308, 309, 310, 185, 186, 0, 53, 54, 311]), (2, [195, 196, 0, 0, 312, 313, 314, 200, 201, 315, 0, 315, 316]), (8, [317, 0, 0, 318, 319, 317, 317, 317, 0, 55, 57, 317, 317]), (9, [320, 105, 0, 0, 321, 56, 204, 322, 323, 0, 324, 325, 326]), (3, [214, 327, 327, 0, 0, 0, 328, 329, 218, 295, 330, 295, 220]), (9, [331, 105, 0, 0, 321, 58, 204, 332, 333, 0, 324, 325, 334]), (3, [214, 335, 335, 0, 0, 0, 336, 337, 218, 338, 219, 295, 220]), (1, [339, 0, 0, 307, 308, 309, 310, 185, 186, 0, 60, 61, 311]), (2, [340, 341, 0, 0, 312, 313, 314, 342, 343, 315, 0, 315, 316]), (9, [62, 105, 0, 0, 321, 63, 108, 109, 110, 0, 324, 325, 76]), (12, [0, 254, 207, 208, 209, 210, 0, 211, 212, 254, 213, 210, 0]), (2, [340, 341, 0, 0, 64, 313, 314, 342, 343, 69, 0, 71, 316])]
private def br_2 : List (Nat × List Nat) := [(12, [0, 254, 65, 254, 254, 254, 0, 255, 152, 254, 256, 68, 0]), (3, [257, 258, 66, 0, 0, 0, 155, 259, 260, 261, 344, 261, 67]), (6, [0, 0, 268, 345, 346, 215, 0, 270, 271, 215, 347, 215, 215]), (5, [279, 348, 280, 226, 349, 0, 0, 282, 283, 350, 351, 350, 0]), (3, [352, 353, 353, 0, 0, 0, 354, 355, 356, 291, 357, 261, 358]), (6, [0, 0, 268, 127, 359, 178, 0, 270, 271, 70, 360, 178, 178]), (3, [214, 215, 215, 0, 0, 0, 216, 217, 218, 295, 219, 295, 220]), (12, [0, 254, 72, 254, 254, 254, 0, 255, 152, 254, 294, 75, 0]), (3, [257, 258, 73, 0, 0, 0, 155, 259, 260, 295, 296, 295, 74]), (6, [0, 0, 268, 345, 346, 215, 0, 270, 271, 215, 347, 215, 215]), (5, [279, 348, 280, 226, 349, 0, 0, 282, 283, 350, 351, 350, 0]), (3, [352, 353, 353, 0, 0, 0, 354, 355, 356, 291, 357, 295, 361]), (5, [362, 226, 363, 226, 364, 0, 0, 282, 283, 226, 365, 228, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(618, 3477), (618, 3092), (110, 2064), (618, 3476), (618, 3348), (110, 3088), (618, 7573), (4779, 3156), (4271, 2128), (4907, 3284), (4779, 3412), (4271, 3152), (4287, 2112), (1175, 6248), (1046, 6248), (1174, 6248), (1302, 6248), (1558, 6248), (5271, 2152), (1159, 6264), (1030, 6264), (5287, 2136), (538, 7653), (1158, 6264), (1286, 6264), (1542, 6264), (5255, 2168), (643, 6264), (514, 7677), (594, 7597), (4771, 2136), (578, 7613)]
private def lf_1 : List (Nat × Nat) := [(642, 7549), (770, 7421), (1618, 6573), (4739, 2168), (602, 7589), (131, 6264), (82, 7597), (4259, 2136), (66, 7613), (130, 7549), (258, 7421), (1090, 6589), (4227, 2168), (135, 6264), (6, 6264), (4263, 2136), (134, 6264), (262, 6264), (518, 6264), (90, 6565), (4231, 2168), (94, 6561), (86, 6569), (1094, 6577), (94, 7073), (86, 7593), (4158, 2497), (94, 6176), (4286, 2369), (4410, 3269), (94, 6688), (5182, 2497)]
private def lf_2 : List (Nat × Nat) := [(70, 6561), (70, 6585), (70, 6577), (70, 7097), (70, 7609), (70, 6200), (70, 6192), (70, 6176), (70, 6712), (70, 7224), (602, 6565), (4922, 3269), (143, 6240), (14, 6240), (586, 7605), (142, 6240), (270, 6240), (526, 6240), (1038, 6240), (4239, 2144), (159, 6240), (30, 6240), (158, 6240), (286, 6240), (542, 6240), (1054, 6240), (4255, 2144), (1159, 6240), (1030, 6240), (1158, 6240), (1286, 6240), (1542, 6240)]
private def lf_3 : List (Nat × Nat) := [(5255, 2144), (135, 6240), (6, 6240), (134, 6240), (262, 6240), (518, 6240), (4231, 2144), (86, 7081), (4670, 2497), (131, 7804), (4267, 3668), (4259, 3676), (130, 8061), (258, 7933), (4227, 3708), (1159, 6776), (1030, 6776), (5287, 2648), (4275, 3652), (1158, 6776), (1286, 6776), (5255, 2680), (135, 6776), (6, 6776), (5291, 2644), (4263, 2648), (5307, 2628), (134, 6776), (262, 6776), (4231, 2680), (4271, 2640), (4287, 2624)]
private def lf_4 : List (Nat × Nat) := [(4271, 3664), (4650, 3541), (643, 7228), (643, 6200), (643, 6192), (643, 6176), (771, 7356), (643, 7484), (643, 7224), (143, 6752), (14, 6752), (5303, 2632), (142, 6752), (270, 6752), (1038, 6752), (4239, 2656), (191, 6720), (46, 6720), (62, 6720), (190, 6720), (318, 6720), (554, 3541), (1086, 6720), (4674, 2080), (191, 6208), (46, 6208), (62, 6208), (190, 6208), (318, 6208), (574, 6208), (1086, 6208), (94, 2080)]
private def lf_5 : List (Nat × Nat) := [(4190, 2080), (1159, 2072), (1030, 2072), (1126, 2072), (1094, 2072), (1158, 2072), (1286, 2072), (1542, 2072), (5190, 2072), (135, 2072), (6, 2072), (102, 2072), (70, 2072), (134, 2072), (262, 2072), (518, 2072), (4166, 2072), (4666, 3525), (4794, 3397), (5674, 2517), (651, 7220), (522, 7669), (650, 7541), (778, 7413), (118, 2568), (118, 3080), (118, 2056), (626, 3084), (610, 3100), (1650, 2060), (4674, 3100), (4795, 3140)]
private def lf_6 : List (Nat × Nat) := [(14, 6256), (4923, 3268), (4795, 3396), (14, 7280), (151, 6248), (22, 6248), (150, 6248), (278, 6248), (534, 6248), (4118, 2152), (4682, 3509), (4682, 3124), (4110, 2096), (698, 3397), (826, 3269), (4110, 3120), (4110, 2080), (143, 6176), (14, 6176), (78, 6176), (142, 6176), (270, 6176), (526, 6176), (1038, 6176), (118, 6152), (5690, 2501), (1142, 2568), (1546, 6629), (1142, 2056), (5142, 2152), (1142, 6152), (1159, 2584)]
private def lf_7 : List (Nat × Nat) := [(1030, 2584), (1126, 2584), (1094, 2584), (1158, 2584), (1286, 2584), (5190, 2584), (122, 3588), (114, 3588), (98, 3612), (66, 8125), (4162, 3612), (1130, 2580), (102, 2584), (70, 2584), (1146, 2564), (4166, 2584), (1542, 6625), (1542, 6649), (1542, 6641), (126, 2945), (110, 2576), (126, 2944), (126, 2816), (126, 3584), (126, 2560), (126, 7041), (14, 7137), (78, 7073), (142, 7009), (1038, 7137), (126, 3969), (126, 3968)]
private def lf_8 : List (Nat × Nat) := [(126, 3840), (126, 8065), (14, 8177), (78, 8113), (142, 8049), (526, 7665), (131, 3612), (135, 2584), (6, 2584), (134, 2584), (262, 2584), (118, 3592), (4771, 3164), (14, 6768), (14, 7792), (546, 7645), (4110, 2608), (4110, 2592), (4110, 3632), (143, 6688), (14, 6688), (78, 6688), (142, 6688), (270, 6688), (1038, 6688), (118, 6664), (518, 6256), (518, 7288), (1142, 6664), (4674, 3517), (4674, 3132), (570, 3525)]
private def lf_9 : List (Nat × Nat) := [(4674, 3128)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 77 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 77
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 11 1

private def g_s2 : Graph := extend g_s1 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 4 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 9 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 643) (b := 6264) sub' (by decide)
  · exact good_sound (a := 514) (b := 7677) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 594) (b := 7597) sub' (by decide)
  · exact good_sound (a := 4771) (b := 2136) sub' (by decide)
  · exact good_sound (a := 578) (b := 7613) sub' (by decide)
  · exact good_sound (a := 642) (b := 7549) sub' (by decide)
  · exact good_sound (a := 770) (b := 7421) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1618) (b := 6573) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 4739) (b := 2168) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1175) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1046) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1046) (b := 6248) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1174) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1302) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1558) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1046) (b := 6248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5271) (b := 2152) sub' (by decide)

private def g_s4 : Graph := extend g_s1 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 18 (extend g_s4 3 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 6240) sub' (by decide)
  · exact good_sound (a := 14) (b := 6240) sub' (by decide)
  · exact good_sound (a := 14) (b := 6240) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 586) (b := 7605) sub' (by decide)
  · exact good_sound (a := 142) (b := 6240) sub' (by decide)
  · exact good_sound (a := 270) (b := 6240) sub' (by decide)
  · exact good_sound (a := 526) (b := 6240) sub' (by decide)
  · exact good_sound (a := 1038) (b := 6240) sub' (by decide)
  · exact sound deg 6 18 _ sub' cert_2
  · exact good_sound (a := 4239) (b := 2144) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 25 (extend g_s1 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 32 (extend g_s1 6 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4779) (b := 3156) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4271) (b := 2128) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 4907) (b := 3284) sub' (by decide)
  · exact good_sound (a := 4779) (b := 3412) sub' (by decide)
  · exact sound deg 4 25 _ sub' cert_3
  · exact good_sound (a := 4271) (b := 3152) sub' (by decide)
  · exact good_sound (a := 4287) (b := 2112) sub' (by decide)
  · exact sound deg 3 32 _ sub' cert_4

private def g_s5 : Graph := extend g_0 11 3

private def g_s6 : Graph := extend g_s5 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 36 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 43 (extend g_s6 2 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 2072) sub' (by decide)
  · exact good_sound (a := 6) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 36 _ sub' cert_5
  · exact good_sound (a := 102) (b := 2072) sub' (by decide)
  · exact good_sound (a := 70) (b := 2072) sub' (by decide)
  · exact good_sound (a := 134) (b := 2072) sub' (by decide)
  · exact good_sound (a := 262) (b := 2072) sub' (by decide)
  · exact good_sound (a := 518) (b := 2072) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 43 _ sub' cert_6
  · exact good_sound (a := 4166) (b := 2072) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1159) (b := 2072) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2072) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2072) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1126) (b := 2072) sub' (by decide)
  · exact good_sound (a := 1094) (b := 2072) sub' (by decide)
  · exact good_sound (a := 1158) (b := 2072) sub' (by decide)
  · exact good_sound (a := 1286) (b := 2072) sub' (by decide)
  · exact good_sound (a := 1542) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact node_6 deg sub'
  · exact good_sound (a := 5190) (b := 2072) sub' (by decide)

private def g_s7 : Graph := extend g_0 11 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 51 (extend g_s7 10 9) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 60 (extend g_s8 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 61 (extend g_s8 1 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 3612) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 122) (b := 3588) sub' (by decide)
  · exact good_sound (a := 114) (b := 3588) sub' (by decide)
  · exact good_sound (a := 98) (b := 3612) sub' (by decide)
  · exact good_sound (a := 66) (b := 8125) sub' (by decide)
  · exact good_sound (a := 130) (b := 8061) sub' (by decide)
  · exact good_sound (a := 258) (b := 7933) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 60 _ sub' cert_8
  · exact sound deg 6 61 _ sub' cert_9
  · exact good_sound (a := 4162) (b := 3612) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1159) (b := 2584) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2584) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2584) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1126) (b := 2584) sub' (by decide)
  · exact good_sound (a := 1094) (b := 2584) sub' (by decide)
  · exact good_sound (a := 1158) (b := 2584) sub' (by decide)
  · exact good_sound (a := 1286) (b := 2584) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_7
  · exact absurd rfl hne
  · exact node_8 deg sub'
  · exact good_sound (a := 5190) (b := 2584) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 618) (b := 3477) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 618) (b := 3092) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 110) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 618) (b := 3476) sub' (by decide)
  · exact good_sound (a := 618) (b := 3348) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 110) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 618) (b := 7573) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29839

theorem PEqualNP.Outside.L_lib_29839 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29839.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
