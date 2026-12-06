import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30136

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 11], [0, 12], [1, 8], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 11 ∧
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
  a.testBit 10 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [48, 1, 0, 0, 0, 49, 12, 48, 48, 13, 25, 48, 36]), (4, [50, 2, 50, 51, 0, 0, 0, 50, 50, 52, 53, 50, 8]), (12, [0, 0, 3, 54, 55, 56, 57, 6, 7, 58, 55, 57, 0]), (5, [59, 60, 4, 61, 62, 0, 0, 63, 64, 65, 66, 0, 67]), (3, [68, 68, 5, 0, 0, 69, 68, 68, 68, 68, 0, 68, 68]), (9, [70, 71, 0, 0, 71, 72, 73, 74, 75, 0, 71, 76, 77]), (8, [78, 0, 0, 79, 80, 81, 78, 78, 0, 82, 80, 78, 78]), (8, [78, 0, 0, 83, 84, 81, 78, 78, 0, 85, 84, 78, 78]), (6, [0, 86, 9, 87, 88, 89, 0, 10, 11, 90, 88, 91, 0]), (8, [92, 0, 0, 93, 94, 95, 96, 92, 0, 97, 94, 92, 98]), (0, [0, 0, 99, 100, 101, 102, 103, 0, 104, 105, 101, 106, 107]), (7, [108, 0, 109, 110, 111, 112, 113, 0, 0, 114, 111, 108, 115]), (4, [50, 116, 50, 51, 0, 0, 0, 50, 50, 52, 53, 50, 117]), (4, [50, 14, 50, 51, 0, 0, 0, 50, 50, 18, 53, 50, 19]), (12, [0, 0, 15, 54, 55, 56, 57, 16, 17, 118, 55, 57, 0]), (1, [119, 0, 0, 120, 121, 122, 123, 124, 125, 0, 121, 126, 127]), (8, [78, 0, 0, 79, 80, 81, 78, 78, 0, 128, 80, 78, 78]), (8, [78, 0, 0, 83, 84, 81, 78, 78, 0, 129, 84, 78, 78]), (1, [130, 0, 0, 131, 122, 122, 122, 130, 130, 0, 122, 130, 122]), (6, [0, 86, 20, 87, 88, 89, 0, 21, 23, 132, 88, 91, 0]), (1, [133, 0, 0, 131, 122, 122, 122, 133, 133, 0, 122, 133, 134]), (0, [0, 0, 99, 100, 101, 102, 103, 0, 104, 22, 101, 106, 107]), (1, [135, 0, 0, 136, 137, 137, 137, 137, 138, 0, 137, 135, 139]), (1, [140, 0, 0, 131, 122, 122, 122, 140, 24, 0, 122, 140, 141]), (7, [142, 0, 143, 110, 111, 144, 113, 0, 0, 143, 111, 142, 145]), (5, [146, 60, 147, 148, 26, 0, 0, 149, 150, 151, 66, 0, 67]), (3, [152, 152, 152, 0, 0, 27, 152, 152, 152, 152, 0, 152, 152]), (9, [153, 153, 0, 0, 154, 28, 153, 153, 153, 0, 154, 153, 153]), (10, [155, 156, 157, 158, 0, 0, 159, 160, 161, 162, 0, 29, 163]), (1, [164, 0, 0, 30, 165, 33, 164, 164, 164, 0, 165, 164, 164]), (12, [0, 0, 69, 166, 167, 31, 168, 169, 170, 171, 167, 168, 0]), (4, [172, 56, 173, 174, 0, 0, 0, 175, 176, 177, 178, 179, 32])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 180, 181, 182, 183, 184, 0, 185, 186, 187, 183, 188, 0]), (12, [0, 0, 69, 166, 167, 34, 168, 169, 170, 189, 167, 168, 0]), (4, [172, 56, 173, 174, 0, 0, 0, 175, 176, 190, 178, 179, 35]), (6, [0, 180, 181, 182, 183, 184, 0, 185, 186, 191, 183, 188, 0]), (4, [50, 116, 50, 51, 0, 0, 0, 50, 50, 52, 53, 50, 37]), (6, [0, 192, 38, 193, 194, 195, 0, 41, 45, 196, 194, 91, 0]), (5, [197, 198, 39, 61, 62, 0, 0, 199, 200, 65, 66, 0, 201]), (3, [68, 68, 40, 0, 0, 181, 68, 68, 68, 68, 0, 68, 68]), (8, [202, 0, 0, 203, 204, 95, 202, 202, 0, 205, 204, 202, 202]), (8, [206, 0, 0, 207, 208, 208, 208, 208, 0, 209, 208, 206, 42]), (5, [210, 211, 202, 61, 62, 0, 0, 43, 44, 212, 66, 0, 213]), (12, [0, 0, 214, 215, 216, 217, 218, 217, 219, 220, 217, 218, 0]), (0, [0, 0, 221, 222, 223, 224, 225, 0, 226, 227, 228, 106, 107]), (8, [206, 0, 0, 229, 230, 230, 230, 208, 0, 231, 230, 206, 46]), (5, [232, 211, 202, 61, 62, 0, 0, 233, 47, 212, 66, 0, 234]), (12, [0, 0, 235, 236, 237, 238, 239, 240, 238, 241, 238, 239, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(5754, 2437), (5722, 2469), (5738, 2453), (1048, 7111), (1560, 6599), (1040, 7111), (5240, 2951), (5232, 2951), (1046, 6240), (1046, 6208), (5752, 2439), (1579, 6228), (1578, 6613), (1080, 7111), (1072, 7111), (1706, 6228), (1834, 6228), (1592, 6599), (1056, 7135), (5674, 2517), (1076, 7115), (5204, 2987), (1555, 6220), (1554, 6605), (5746, 2445), (5714, 2445), (1682, 6220), (1810, 6220), (1076, 7107), (5650, 2509), (1046, 6593), (5624, 2567)]
private def lf_1 : List (Nat × Nat) := [(5616, 2567), (1046, 6625), (6136, 2055), (5496, 2695), (5488, 2695), (6008, 2183), (1642, 6549), (1144, 2951), (1104, 2951), (1136, 2951), (1656, 2439), (5143, 2112), (1140, 2433), (5529, 2630), (5521, 2630), (1108, 2465), (5142, 2497), (6041, 2118), (1140, 6529), (1770, 6165), (5145, 3014), (5137, 3014), (1238, 2081), (5142, 2113), (1770, 6421), (5657, 2502), (1270, 2049), (1270, 6145), (1396, 2177), (1898, 6293), (5273, 2886), (5265, 2886)]
private def lf_2 : List (Nat × Nat) := [(1364, 2209), (5142, 2241), (5785, 2374), (1396, 6273), (1562, 6597), (5658, 2501), (5736, 2455), (1043, 6724), (1050, 7109), (1042, 7109), (5234, 2949), (5202, 2949), (1170, 6724), (1298, 6724), (5236, 2435), (5138, 3013), (6120, 2071), (5992, 2199), (1556, 6595), (5242, 2949), (1640, 6551), (1140, 2435), (1140, 6531), (1524, 2051), (1274, 2565), (1266, 2565), (1522, 2565), (5362, 2565), (1396, 2179), (1396, 6275), (1394, 2177), (1394, 2693)]
private def lf_3 : List (Nat × Nat) := [(1362, 2209), (1394, 6273), (1445, 6746), (1060, 7131), (1064, 7127), (1444, 6747), (1316, 6875), (1576, 6615), (1072, 7119), (1072, 7107), (5714, 2477), (1413, 6778), (1546, 6645), (1028, 7163), (1032, 7159), (5706, 2485), (1412, 6779), (1284, 6907), (1544, 6647), (5642, 2549), (1072, 6595), (5202, 2477), (5208, 2979), (5200, 2991), (1072, 6208), (5588, 2603), (5460, 2731), (5716, 2475), (1047, 6240), (1044, 7147), (1048, 7139), (1174, 6240)]
private def lf_4 : List (Nat × Nat) := [(1300, 6891), (1556, 6635), (1040, 7151), (5216, 2975), (5525, 2666), (1108, 2987), (1112, 2979), (1104, 2991), (5143, 2144), (1492, 2603), (1364, 2731), (1620, 2475), (1072, 2112), (5716, 2467), (1556, 6627), (1620, 2467), (1658, 6533), (1144, 7047), (1104, 7047), (1136, 7047), (1656, 6535), (1579, 2132), (1594, 6597), (1706, 2132), (1834, 2132), (5675, 2132), (1076, 6593), (5158, 2521), (5521, 2124), (5158, 3033), (5238, 2433), (1528, 6663)]
private def lf_5 : List (Nat × Nat) := [(1520, 6663), (2040, 6151), (1579, 2516), (1078, 6593), (1588, 6593), (5675, 2516), (1722, 6212), (5544, 2647), (1198, 6224), (5536, 2655), (1206, 6208), (1206, 6464), (6056, 2135), (1786, 6149), (5414, 2137), (1262, 6161), (1238, 6433), (1332, 6209), (1270, 6401), (5414, 2649), (5413, 2778), (1400, 6791), (1392, 6791), (1912, 6279), (1579, 2388), (1706, 2388), (5675, 2388), (1850, 6212), (5416, 2775), (1326, 6224), (5408, 2783), (1332, 6208)]
private def lf_6 : List (Nat × Nat) := [(5540, 2651), (5928, 2263)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 48 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 48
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
private theorem cert_0 : check 6 1 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 12 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 13 (extend g_0 2 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 10

private def g_s2 : Graph := extend g_s1 5 4

private def g_s3 : Graph := extend g_s2 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 28 (extend g_s3 9 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1072) (b := 7107) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7107) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5714) (b := 2477) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_3
  · exact good_sound (a := 1072) (b := 7107) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7107) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7107) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5714) (b := 2477) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7107) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7107) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1445) (b := 6746) sub' (by decide)
  · exact good_sound (a := 1578) (b := 6613) sub' (by decide)
  · exact good_sound (a := 1060) (b := 7131) sub' (by decide)
  · exact good_sound (a := 1064) (b := 7127) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1444) (b := 6747) sub' (by decide)
  · exact good_sound (a := 1316) (b := 6875) sub' (by decide)
  · exact good_sound (a := 1576) (b := 6615) sub' (by decide)
  · exact good_sound (a := 1056) (b := 7135) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5674) (b := 2517) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 36 (extend g_0 2 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5754) (b := 2437) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5722) (b := 2469) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_1
  · exact good_sound (a := 5754) (b := 2437) sub' (by decide)
  · exact good_sound (a := 5754) (b := 2437) sub' (by decide)
  · exact sound deg 5 13 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 5754) (b := 2437) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30136

theorem PEqualNP.Outside.L_lib_30136 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 11], [0, 12], [1, 8], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30136.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
