import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29829

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 80, 2, 81, 82, 83, 84, 85, 62, 86]), (12, [0, 0, 87, 88, 89, 90, 90, 91, 92, 93, 94, 90, 0]), (3, [3, 95, 20, 0, 0, 0, 96, 97, 98, 21, 99, 23, 100]), (12, [0, 0, 101, 4, 102, 103, 103, 104, 105, 106, 107, 103, 0]), (11, [0, 5, 108, 109, 110, 111, 0, 112, 113, 114, 115, 0, 116]), (5, [6, 13, 117, 118, 119, 0, 0, 120, 121, 122, 123, 0, 124]), (6, [0, 7, 125, 10, 126, 127, 0, 128, 129, 130, 131, 127, 0]), (9, [132, 133, 133, 0, 0, 134, 8, 135, 136, 0, 9, 137, 138]), (10, [139, 140, 140, 141, 140, 0, 0, 142, 143, 140, 0, 144, 145]), (4, [146, 147, 147, 148, 0, 0, 149, 150, 151, 147, 0, 152, 153]), (10, [139, 140, 140, 11, 140, 0, 0, 142, 143, 140, 0, 144, 154]), (9, [132, 133, 133, 0, 0, 141, 141, 135, 136, 0, 12, 137, 155]), (4, [146, 147, 147, 148, 0, 0, 149, 150, 151, 147, 0, 152, 156]), (6, [0, 14, 125, 17, 126, 127, 0, 128, 129, 130, 131, 127, 0]), (9, [132, 133, 133, 0, 0, 134, 15, 135, 136, 0, 16, 137, 138]), (10, [139, 140, 140, 141, 140, 0, 0, 142, 143, 140, 0, 144, 145]), (4, [146, 147, 147, 148, 0, 0, 149, 150, 151, 147, 0, 152, 153]), (10, [139, 140, 140, 18, 140, 0, 0, 142, 143, 140, 0, 144, 154]), (9, [132, 133, 133, 0, 0, 141, 141, 135, 136, 0, 19, 137, 155]), (4, [146, 147, 147, 148, 0, 0, 149, 150, 151, 147, 0, 152, 156]), (8, [157, 0, 0, 158, 159, 157, 157, 157, 0, 160, 161, 157, 157]), (2, [162, 22, 0, 0, 163, 162, 162, 162, 162, 0, 164, 162, 162]), (8, [165, 0, 0, 166, 167, 165, 165, 165, 0, 166, 168, 165, 165]), (5, [169, 24, 170, 118, 171, 0, 0, 172, 173, 174, 175, 0, 61]), (6, [0, 25, 176, 42, 177, 178, 0, 179, 180, 181, 182, 45, 0]), (9, [134, 26, 134, 0, 0, 134, 27, 134, 134, 0, 30, 134, 138]), (12, [0, 0, 183, 133, 184, 185, 185, 186, 187, 188, 189, 185, 0]), (8, [190, 0, 0, 191, 192, 190, 28, 190, 0, 29, 193, 190, 194]), (11, [0, 195, 195, 195, 196, 197, 0, 198, 199, 200, 201, 0, 202]), (2, [203, 166, 0, 0, 204, 203, 205, 206, 203, 0, 207, 203, 208]), (12, [0, 0, 183, 31, 209, 210, 210, 186, 187, 188, 211, 32, 0]), (4, [146, 147, 147, 148, 0, 0, 149, 150, 151, 147, 0, 212, 153])]
private def br_1 : List (Nat × List Nat) := [(4, [213, 214, 214, 214, 0, 0, 149, 215, 216, 217, 0, 33, 153]), (10, [218, 219, 219, 219, 219, 0, 0, 220, 221, 222, 0, 34, 37]), (11, [0, 223, 35, 224, 225, 197, 0, 226, 227, 36, 228, 0, 229]), (8, [195, 0, 0, 230, 231, 195, 195, 195, 0, 232, 233, 190, 195]), (2, [234, 235, 0, 0, 236, 203, 237, 238, 239, 0, 240, 203, 241]), (2, [242, 243, 0, 0, 38, 203, 244, 245, 246, 0, 40, 203, 247]), (8, [190, 0, 0, 248, 249, 190, 250, 190, 0, 204, 39, 190, 194]), (11, [0, 233, 233, 233, 251, 197, 0, 252, 227, 253, 254, 0, 229]), (8, [190, 0, 0, 255, 249, 190, 250, 190, 0, 207, 41, 190, 194]), (11, [0, 233, 233, 233, 251, 197, 0, 252, 227, 253, 254, 0, 229]), (10, [256, 257, 257, 43, 257, 0, 0, 258, 259, 257, 0, 260, 154]), (9, [261, 262, 262, 0, 0, 141, 141, 263, 264, 0, 44, 265, 155]), (4, [266, 267, 267, 148, 0, 0, 149, 268, 269, 267, 0, 270, 156]), (10, [271, 272, 272, 272, 272, 0, 0, 273, 274, 275, 0, 46, 276]), (12, [0, 0, 183, 277, 209, 278, 278, 186, 187, 188, 211, 47, 0]), (4, [213, 214, 214, 214, 0, 0, 48, 215, 216, 217, 0, 54, 279]), (9, [280, 185, 185, 0, 0, 281, 49, 282, 283, 0, 284, 281, 285]), (2, [242, 243, 0, 0, 50, 286, 52, 245, 246, 0, 287, 286, 288]), (11, [0, 223, 51, 289, 290, 291, 0, 292, 293, 294, 295, 0, 296]), (8, [195, 0, 0, 297, 231, 195, 195, 195, 0, 232, 233, 298, 195]), (11, [0, 223, 53, 299, 300, 291, 0, 292, 293, 301, 295, 0, 296]), (8, [195, 0, 0, 302, 231, 195, 195, 195, 0, 232, 233, 298, 195]), (9, [280, 185, 185, 0, 0, 303, 55, 282, 283, 0, 58, 303, 285]), (11, [0, 223, 56, 109, 290, 304, 0, 292, 293, 57, 305, 0, 306]), (8, [195, 0, 0, 230, 231, 195, 195, 195, 0, 232, 233, 307, 195]), (2, [234, 235, 0, 0, 308, 309, 301, 238, 239, 0, 310, 309, 311]), (11, [0, 223, 59, 109, 312, 304, 0, 226, 227, 60, 228, 0, 306]), (8, [195, 0, 0, 230, 231, 195, 195, 195, 0, 232, 233, 307, 195]), (2, [234, 235, 0, 0, 308, 309, 301, 238, 239, 0, 310, 309, 311]), (6, [0, 313, 176, 313, 177, 178, 0, 179, 180, 181, 182, 313, 0]), (12, [0, 0, 314, 315, 316, 317, 317, 318, 319, 320, 321, 63, 0]), (3, [103, 95, 322, 0, 0, 0, 96, 323, 324, 325, 99, 64, 100])]
private def br_2 : List (Nat × List Nat) := [(5, [169, 65, 170, 118, 171, 0, 0, 172, 173, 174, 175, 0, 79]), (6, [0, 66, 176, 326, 177, 178, 0, 179, 180, 181, 182, 76, 0]), (9, [280, 185, 185, 0, 0, 134, 67, 282, 283, 0, 70, 134, 138]), (10, [218, 219, 219, 219, 219, 0, 0, 220, 221, 222, 0, 68, 145]), (11, [0, 327, 69, 328, 196, 197, 0, 292, 293, 329, 201, 0, 229]), (8, [195, 0, 0, 191, 231, 195, 195, 195, 0, 232, 233, 190, 195]), (4, [213, 214, 214, 214, 0, 0, 149, 215, 216, 217, 0, 71, 153]), (10, [218, 219, 219, 219, 219, 0, 0, 220, 221, 222, 0, 72, 74]), (11, [0, 327, 73, 224, 225, 197, 0, 226, 227, 330, 228, 0, 229]), (8, [195, 0, 0, 230, 231, 195, 195, 195, 0, 232, 233, 190, 195]), (11, [0, 327, 75, 224, 225, 197, 0, 226, 227, 330, 254, 0, 229]), (8, [195, 0, 0, 230, 231, 195, 195, 195, 0, 232, 233, 190, 195]), (10, [218, 219, 219, 219, 219, 0, 0, 220, 221, 222, 0, 77, 276]), (11, [0, 327, 78, 109, 331, 304, 0, 332, 199, 329, 228, 0, 306]), (8, [195, 0, 0, 333, 231, 195, 195, 195, 0, 232, 233, 307, 195]), (6, [0, 313, 176, 313, 177, 178, 0, 179, 180, 181, 182, 313, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(5202, 2989), (4162, 4029), (130, 8061), (258, 7933), (5714, 2477), (5186, 3005), (4098, 4093), (131, 7804), (131, 7288), (131, 7280), (131, 6240), (259, 7932), (131, 8060), (131, 7800), (131, 7264), (10, 8181), (4170, 4021), (138, 8053), (266, 7925), (5194, 2997), (4106, 4085), (139, 7796), (143, 7280), (143, 6240), (267, 7924), (139, 8052), (143, 7792), (143, 7264), (139, 3636), (5718, 2088), (143, 3120), (143, 2080)]
private def lf_1 : List (Nat × Nat) := [(267, 3764), (139, 3892), (143, 3632), (143, 3104), (1751, 6184), (139, 1588), (5718, 40), (143, 1072), (267, 1716), (139, 1844), (143, 1584), (143, 1056), (1751, 4136), (139, 3700), (143, 3184), (143, 2144), (267, 3828), (139, 3956), (143, 3696), (143, 3168), (647, 7288), (518, 7288), (1114, 2981), (646, 7288), (774, 7288), (2566, 5240), (1114, 7077), (1687, 6248), (1558, 6248), (1050, 7141), (1686, 6248), (1814, 6248)]
private def lf_2 : List (Nat × Nat) := [(3606, 4200), (5146, 3045), (663, 6248), (534, 6248), (26, 8165), (90, 4005), (662, 6248), (790, 6248), (2582, 4200), (4122, 4069), (5654, 2152), (4614, 3192), (4630, 2152), (14, 6625), (5718, 2473), (14, 7665), (14, 8177), (14, 7649), (522, 6629), (522, 7669), (522, 7653), (6, 6625), (6, 8185), (6, 7665), (6, 7649), (6218, 1973), (2187, 1588), (2191, 1072), (2315, 1716), (2187, 1844), (2191, 1584), (2191, 1056)]
private def lf_3 : List (Nat × Nat) := [(2187, 1652), (2191, 1136), (2191, 96), (2315, 1780), (2187, 1908), (2191, 1648), (2191, 1120), (2187, 5748), (518, 7280), (518, 6240), (2315, 5876), (2187, 6004), (2191, 5744), (518, 7264), (1118, 2465), (582, 3513), (582, 3505), (582, 3489), (1118, 6561), (2062, 4577), (582, 3120), (1118, 2080), (2190, 4449), (2314, 5877), (2574, 4577), (582, 3104), (6158, 481), (1114, 2469), (1110, 2985), (70, 4025), (134, 8057), (1094, 3001)]
private def lf_4 : List (Nat × Nat) := [(4102, 4089), (2191, 5232), (2191, 4192), (2191, 5216), (2711, 4200), (159, 6240), (30, 6240), (158, 6240), (286, 6240), (542, 6240), (1183, 6240), (1054, 6240), (1182, 6240), (1310, 6240), (1566, 6240), (2058, 6133), (1622, 2088), (1606, 2096), (2202, 5989), (2330, 5861), (3082, 5109), (1118, 6176), (2582, 4585), (2062, 5617), (2062, 6129), (2062, 5601), (135, 7800), (6, 7800), (1110, 2600), (70, 3640), (134, 7800), (262, 7800)]
private def lf_5 : List (Nat × Nat) := [(1094, 2616), (4102, 3640), (135, 6240), (6, 6240), (5146, 2533), (134, 6240), (262, 6240), (1114, 6565), (1110, 2473), (1606, 2481), (5150, 2529), (2078, 5601), (2206, 5473), (2590, 5601), (7178, 1013), (1622, 2473), (1687, 2152), (1558, 2152), (1686, 2152), (1814, 2152), (3735, 104), (647, 3192), (518, 3192), (646, 3192), (774, 3192), (2695, 1144), (663, 2152), (534, 2152), (662, 2152), (790, 2152), (2711, 104), (1183, 2144)]
private def lf_6 : List (Nat × Nat) := [(1054, 2144), (1182, 2144), (1310, 2144), (1566, 2144), (5150, 2144), (3735, 4200), (3231, 4192), (4126, 2144), (647, 6240), (4186, 2981), (646, 6240), (774, 6240), (4186, 4005), (4614, 2144), (4186, 2469), (4186, 3493), (4102, 2144), (4182, 2088), (4678, 3120), (4190, 2080), (3226, 4965), (3354, 4837), (4182, 2600), (4190, 3104), (223, 6176), (4182, 2473), (4190, 2465), (4166, 3128), (4166, 3120), (4166, 3640), (4166, 3513), (5210, 2981)]
private def lf_7 : List (Nat × Nat) := [(5214, 2080), (4678, 3104), (1247, 6176), (5214, 2465), (5206, 2600), (5210, 2469), (5190, 2616), (4102, 3704), (5702, 2096), (2122, 6069), (2179, 5756), (2179, 5240), (2179, 5232), (2179, 4192), (2307, 5884), (2179, 6012), (2179, 5752), (2179, 5216), (14, 6240), (142, 6240), (270, 6240), (526, 6240), (2179, 1144), (2050, 6141), (582, 3128), (3602, 4589), (2578, 4589), (3090, 5101), (2186, 6005), (3606, 4585)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 80 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 80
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 5

private def g_s2 : Graph := extend g_s1 3 0

private def g_s3 : Graph := extend g_s2 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 11 1) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 139) (b := 3636) sub' (by decide)
  · exact good_sound (a := 5718) (b := 2088) sub' (by decide)
  · exact good_sound (a := 143) (b := 3120) sub' (by decide)
  · exact good_sound (a := 143) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 267) (b := 3764) sub' (by decide)
  · exact good_sound (a := 139) (b := 3892) sub' (by decide)
  · exact good_sound (a := 143) (b := 3632) sub' (by decide)
  · exact good_sound (a := 143) (b := 3104) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1751) (b := 6184) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 139) (b := 7796) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 143) (b := 7280) sub' (by decide)
  · exact good_sound (a := 143) (b := 6240) sub' (by decide)
  · exact good_sound (a := 143) (b := 6240) sub' (by decide)
  · exact good_sound (a := 267) (b := 7924) sub' (by decide)
  · exact good_sound (a := 139) (b := 8052) sub' (by decide)
  · exact good_sound (a := 143) (b := 7792) sub' (by decide)
  · exact good_sound (a := 143) (b := 7264) sub' (by decide)
  · exact good_sound (a := 143) (b := 6240) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s1 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 21 (extend g_s1 3 9) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 3 11

private def g_s5 : Graph := extend g_s4 5 1

private def g_s6 : Graph := extend g_s5 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 26 (extend g_s6 9 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 27 (extend g_s6 9 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 31 (extend g_s7 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 32 (extend g_s7 12 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2187) (b := 5748) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_6
  · exact good_sound (a := 2191) (b := 5232) sub' (by decide)
  · exact good_sound (a := 2191) (b := 4192) sub' (by decide)
  · exact good_sound (a := 2191) (b := 4192) sub' (by decide)
  · exact good_sound (a := 2315) (b := 5876) sub' (by decide)
  · exact good_sound (a := 2187) (b := 6004) sub' (by decide)
  · exact good_sound (a := 2191) (b := 5744) sub' (by decide)
  · exact good_sound (a := 2191) (b := 5216) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_7
  · exact absurd rfl hne

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1114) (b := 2981) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_4
  · exact good_sound (a := 1114) (b := 2981) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1114) (b := 2981) sub' (by decide)
  · exact sound deg 3 27 _ sub' cert_5
  · exact good_sound (a := 1114) (b := 2981) sub' (by decide)
  · exact good_sound (a := 1114) (b := 2981) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact good_sound (a := 1114) (b := 2981) sub' (by decide)
  · exact good_sound (a := 1114) (b := 7077) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 42 (extend g_s5 6 3) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s5 6 11

private def g_s9 : Graph := extend g_s8 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 47 (extend g_s9 12 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2187) (b := 5748) sub' (by decide)
  · exact good_sound (a := 3735) (b := 4200) sub' (by decide)
  · exact good_sound (a := 2191) (b := 5232) sub' (by decide)
  · exact good_sound (a := 3231) (b := 4192) sub' (by decide)
  · exact good_sound (a := 3231) (b := 4192) sub' (by decide)
  · exact good_sound (a := 2315) (b := 5876) sub' (by decide)
  · exact good_sound (a := 2187) (b := 6004) sub' (by decide)
  · exact good_sound (a := 2191) (b := 5744) sub' (by decide)
  · exact good_sound (a := 2191) (b := 5216) sub' (by decide)
  · exact sound deg 6 47 _ sub' cert_9
  · exact absurd rfl hne

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1183) (b := 2144) sub' (by decide)
  · exact good_sound (a := 1054) (b := 2144) sub' (by decide)
  · exact good_sound (a := 1054) (b := 2144) sub' (by decide)
  · exact good_sound (a := 1054) (b := 2144) sub' (by decide)
  · exact good_sound (a := 1054) (b := 2144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1182) (b := 2144) sub' (by decide)
  · exact good_sound (a := 1310) (b := 2144) sub' (by decide)
  · exact good_sound (a := 1566) (b := 2144) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'
  · exact good_sound (a := 5150) (b := 2144) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 2187) (b := 1652) sub' (by decide)
  · exact sound deg 4 42 _ sub' cert_8
  · exact good_sound (a := 2191) (b := 1136) sub' (by decide)
  · exact good_sound (a := 2191) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2315) (b := 1780) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1908) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1648) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1120) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 61 (extend g_s4 5 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6218) (b := 1973) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2187) (b := 1588) sub' (by decide)
  · exact good_sound (a := 5718) (b := 40) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2315) (b := 1716) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1844) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1584) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 61 _ sub' cert_10

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_3
  · exact good_sound (a := 5194) (b := 2997) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private def g_s10 : Graph := extend g_0 1 11

private def g_s11 : Graph := extend g_s10 12 11

private def g_s12 : Graph := extend g_s11 3 11

private def g_s13 : Graph := extend g_s12 5 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 66 (extend g_s13 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 76 (extend g_s13 6 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 66 _ sub' cert_11
  · exact good_sound (a := 2187) (b := 1652) sub' (by decide)
  · exact good_sound (a := 2179) (b := 1144) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1136) sub' (by decide)
  · exact good_sound (a := 2191) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2315) (b := 1780) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1908) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1648) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1120) sub' (by decide)
  · exact sound deg 4 76 _ sub' cert_12
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 79 (extend g_s12 5 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6218) (b := 1973) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 2187) (b := 1588) sub' (by decide)
  · exact good_sound (a := 5718) (b := 40) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2315) (b := 1716) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1844) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1584) sub' (by decide)
  · exact good_sound (a := 2191) (b := 1056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 79 _ sub' cert_13

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 6240) sub' (by decide)
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact good_sound (a := 14) (b := 6240) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 142) (b := 6240) sub' (by decide)
  · exact good_sound (a := 270) (b := 6240) sub' (by decide)
  · exact good_sound (a := 526) (b := 6240) sub' (by decide)
  · exact good_sound (a := 5194) (b := 2997) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2179) (b := 5756) sub' (by decide)
  · exact good_sound (a := 2179) (b := 5240) sub' (by decide)
  · exact good_sound (a := 2179) (b := 5232) sub' (by decide)
  · exact good_sound (a := 2179) (b := 4192) sub' (by decide)
  · exact good_sound (a := 2179) (b := 4192) sub' (by decide)
  · exact good_sound (a := 2307) (b := 5884) sub' (by decide)
  · exact good_sound (a := 2179) (b := 6012) sub' (by decide)
  · exact good_sound (a := 2179) (b := 5752) sub' (by decide)
  · exact good_sound (a := 2179) (b := 5216) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5202) (b := 2989) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4162) (b := 4029) sub' (by decide)
  · exact good_sound (a := 130) (b := 8061) sub' (by decide)
  · exact good_sound (a := 258) (b := 7933) sub' (by decide)
  · exact good_sound (a := 5714) (b := 2477) sub' (by decide)
  · exact good_sound (a := 5186) (b := 3005) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4098) (b := 4093) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29829

theorem PEqualNP.Outside.L_lib_29829 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29829.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
