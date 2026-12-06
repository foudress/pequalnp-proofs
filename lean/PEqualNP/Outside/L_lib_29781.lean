import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29781

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 56, 1, 56, 22, 56, 57, 58, 59, 34, 56, 56, 56, 0]), (9, [60, 0, 0, 61, 2, 62, 5, 60, 63, 0, 64, 7, 16, 65, 66]), (3, [3, 67, 68, 0, 0, 0, 69, 70, 71, 4, 72, 68, 73, 74, 75]), (5, [0, 76, 77, 78, 77, 0, 0, 79, 80, 81, 82, 77, 77, 83, 84]), (10, [85, 85, 0, 0, 86, 87, 88, 85, 89, 90, 0, 91, 92, 93, 94]), (5, [0, 95, 96, 96, 96, 0, 0, 97, 98, 6, 99, 96, 96, 100, 101]), (10, [85, 85, 0, 0, 102, 103, 104, 85, 89, 90, 0, 105, 106, 93, 107]), (2, [8, 108, 0, 0, 109, 15, 110, 111, 112, 113, 114, 0, 115, 116, 117]), (3, [9, 118, 119, 0, 0, 0, 120, 121, 122, 10, 123, 11, 124, 125, 126]), (5, [0, 127, 77, 128, 77, 0, 0, 79, 80, 81, 129, 77, 77, 130, 131]), (10, [85, 85, 0, 0, 86, 87, 88, 85, 89, 90, 0, 91, 92, 93, 94]), (10, [132, 132, 0, 0, 133, 103, 134, 132, 135, 90, 0, 12, 136, 137, 138]), (12, [139, 139, 140, 13, 140, 0, 0, 139, 141, 142, 139, 140, 0, 143, 144]), (11, [145, 145, 146, 0, 0, 147, 148, 145, 149, 150, 145, 0, 14, 151, 152]), (4, [153, 153, 154, 155, 0, 0, 156, 153, 157, 158, 153, 154, 0, 159, 160]), (3, [161, 118, 119, 0, 0, 0, 120, 161, 161, 161, 162, 161, 124, 163, 164]), (4, [17, 165, 154, 166, 0, 0, 167, 168, 157, 158, 169, 154, 0, 170, 171]), (5, [0, 172, 173, 173, 173, 0, 0, 174, 175, 18, 176, 173, 19, 177, 178]), (10, [85, 85, 0, 0, 179, 103, 104, 85, 89, 90, 0, 180, 106, 93, 107]), (3, [77, 77, 181, 0, 0, 0, 182, 77, 183, 184, 77, 181, 20, 185, 186]), (10, [132, 132, 0, 0, 187, 103, 188, 132, 135, 90, 0, 189, 21, 137, 190]), (12, [191, 191, 140, 192, 140, 0, 0, 191, 141, 142, 191, 140, 0, 193, 194]), (9, [60, 0, 0, 61, 23, 62, 24, 60, 63, 0, 64, 26, 32, 65, 66]), (3, [195, 195, 68, 0, 0, 0, 69, 195, 196, 197, 195, 68, 73, 198, 75]), (5, [0, 95, 96, 96, 96, 0, 0, 97, 98, 25, 99, 96, 96, 100, 101]), (3, [199, 199, 200, 0, 0, 0, 201, 199, 202, 197, 199, 200, 203, 204, 205]), (3, [195, 195, 119, 0, 0, 0, 120, 195, 196, 197, 195, 27, 124, 198, 126]), (2, [28, 206, 0, 0, 207, 208, 208, 111, 112, 113, 209, 0, 210, 208, 208]), (10, [132, 132, 0, 0, 133, 211, 134, 132, 135, 90, 0, 29, 136, 137, 138]), (12, [139, 139, 140, 30, 140, 0, 0, 139, 141, 142, 139, 140, 0, 143, 144]), (11, [145, 145, 146, 0, 0, 212, 212, 145, 149, 150, 145, 0, 31, 212, 212]), (4, [213, 213, 154, 213, 0, 0, 214, 213, 157, 158, 213, 154, 0, 215, 216])]
private def br_1 : List (Nat × List Nat) := [(3, [195, 195, 181, 0, 0, 0, 217, 195, 196, 197, 195, 181, 33, 198, 218]), (12, [219, 219, 140, 219, 140, 0, 0, 219, 141, 142, 219, 140, 0, 220, 194]), (9, [60, 0, 0, 61, 35, 62, 38, 60, 63, 0, 64, 40, 50, 65, 66]), (3, [36, 67, 68, 0, 0, 0, 69, 70, 71, 37, 72, 68, 73, 74, 75]), (5, [0, 76, 77, 78, 77, 0, 0, 79, 80, 81, 82, 77, 77, 83, 84]), (1, [221, 0, 0, 222, 223, 224, 225, 221, 226, 227, 0, 228, 229, 230, 231]), (5, [0, 95, 96, 96, 96, 0, 0, 97, 98, 39, 99, 96, 96, 100, 101]), (1, [221, 0, 0, 222, 232, 233, 234, 221, 226, 227, 0, 235, 236, 230, 237]), (2, [41, 108, 0, 0, 109, 49, 110, 111, 112, 113, 114, 0, 115, 116, 117]), (3, [42, 118, 119, 0, 0, 0, 120, 121, 122, 43, 123, 44, 124, 125, 126]), (5, [0, 127, 77, 128, 77, 0, 0, 79, 80, 81, 129, 77, 77, 130, 131]), (1, [221, 0, 0, 222, 223, 224, 225, 221, 226, 227, 0, 228, 229, 230, 231]), (1, [238, 0, 0, 222, 239, 233, 240, 238, 241, 227, 0, 45, 242, 243, 244]), (10, [245, 245, 0, 0, 133, 211, 134, 245, 246, 247, 0, 46, 136, 248, 138]), (12, [249, 249, 140, 47, 140, 0, 0, 249, 141, 142, 250, 140, 0, 251, 144]), (11, [252, 252, 146, 0, 0, 253, 148, 252, 149, 150, 254, 0, 48, 255, 152]), (4, [256, 256, 154, 155, 0, 0, 257, 256, 157, 158, 258, 154, 0, 259, 260]), (3, [161, 118, 119, 0, 0, 0, 120, 161, 161, 161, 162, 161, 124, 163, 164]), (4, [51, 165, 154, 166, 0, 0, 167, 168, 157, 158, 169, 154, 0, 170, 171]), (5, [0, 172, 173, 173, 173, 0, 0, 174, 175, 52, 176, 173, 53, 177, 178]), (1, [221, 0, 0, 222, 261, 233, 234, 221, 226, 227, 0, 262, 236, 230, 237]), (1, [238, 0, 0, 222, 263, 233, 264, 238, 241, 227, 0, 265, 54, 243, 266]), (3, [77, 77, 242, 0, 0, 0, 182, 77, 183, 184, 77, 242, 55, 185, 186]), (12, [267, 267, 140, 268, 140, 0, 0, 267, 141, 142, 269, 140, 0, 270, 194])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1195, 30804), (1323, 31444), (1195, 31572), (1195, 31316), (641, 31870), (937, 31830), (929, 31838), (897, 31870), (1961, 30806), (9089, 23678), (17281, 15486), (945, 3086), (945, 2060), (945, 27726), (817, 3214), (689, 3342), (945, 3084), (945, 31822), (945, 27662), (945, 19470), (13265, 3118), (1163, 6196), (13265, 2092), (1291, 6836), (1163, 6964), (1163, 6708), (13265, 3116), (21457, 11310), (13265, 19502), (1155, 31356), (1203, 2572), (1187, 31324)]
private def lf_1 : List (Nat × Nat) := [(9411, 2572), (1411, 31356), (1667, 30844), (3251, 524), (5283, 2572), (9347, 23164), (17539, 2572), (9153, 7230), (9153, 6204), (9025, 7358), (8897, 7486), (9153, 7228), (17345, 15422), (9153, 23614), (13523, 2604), (1187, 30812), (9411, 6716), (15571, 556), (13507, 2620), (17539, 6716), (2985, 1030), (2985, 29782), (2985, 25670), (1323, 644), (1195, 772), (1195, 516), (2985, 1028), (2985, 29766), (2985, 25606), (2985, 17414), (2993, 1038), (2993, 12)]
private def lf_2 : List (Nat × Nat) := [(2993, 25678), (2865, 1166), (2737, 1294), (2993, 1036), (2993, 29774), (2993, 25614), (2993, 17422), (15313, 1070), (15313, 44), (15313, 1068), (23505, 9262), (15313, 17454), (1155, 30844), (1203, 2060), (9411, 2060), (1411, 30844), (5283, 2060), (9347, 22652), (17539, 2060), (7315, 24684), (1195, 6164), (1195, 6932), (1195, 6676), (15507, 16492), (23441, 9326), (3203, 28796), (1195, 2052), (3235, 28764), (11459, 4124), (1195, 2820), (1195, 2564), (11395, 20604)]
private def lf_3 : List (Nat × Nat) := [(19587, 4124), (3219, 24684), (1195, 2068), (7331, 28), (7331, 24668), (1195, 2836), (1195, 2580), (11411, 16492), (7331, 16412), (2953, 25702), (3977, 24678), (11145, 17510), (19337, 9318), (5025, 3102), (5025, 2076), (5025, 27742), (1323, 2708), (5025, 3100), (5025, 27678), (5025, 19486), (13249, 3134), (13249, 2108), (13121, 3262), (12993, 3390), (13249, 3132), (21441, 11326), (13249, 19518), (1171, 31340), (3219, 29292), (5025, 2060), (9419, 6196), (1419, 6196)]
private def lf_4 : List (Nat × Nat) := [(1675, 6196), (9355, 6196), (17547, 6196), (1171, 30828), (9411, 6204), (3219, 28780), (17539, 6204), (5251, 26748), (5001, 27766), (13443, 18556), (21377, 11390), (1163, 30836), (1419, 30836), (1675, 30836), (9355, 22644), (1163, 31348), (9153, 2060), (9419, 6708), (1419, 31348), (13515, 2612), (9355, 23156), (17547, 6708), (2953, 1030), (3211, 28788), (3211, 24676), (2953, 1028), (3211, 28772), (1187, 2060), (5275, 26724), (1179, 30820), (7073, 25694), (9371, 22628)]
private def lf_5 : List (Nat × Nat) := [(19345, 9326), (5025, 27726), (5025, 19470), (5259, 26740), (13451, 18548), (131, 32380), (171, 31828), (179, 2572), (163, 32348), (8387, 2572), (387, 32380), (643, 31868), (2227, 524), (4259, 2572), (8323, 24188), (16515, 2572), (12499, 2604), (163, 31836), (8387, 6716), (14547, 556), (12483, 2620), (16515, 6716), (131, 31868), (179, 2060), (8387, 2060), (387, 31868), (4259, 2060), (8323, 23676), (16515, 2060), (1155, 2060), (1411, 2060), (1667, 2060)]
private def lf_6 : List (Nat × Nat) := [(9347, 2060), (6291, 25708), (8081, 24686), (14483, 17516), (2179, 29820), (3235, 4124), (3203, 4124), (11395, 4124), (2195, 25708), (6307, 25692), (6307, 1052), (10387, 17516), (6307, 17436), (147, 32364), (2195, 30316), (147, 31852), (8387, 6204), (2195, 29804), (16515, 6204), (4227, 27772), (4235, 27764), (6025, 26742), (12419, 19580)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 56 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 56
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 9 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s2 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 15 (extend g_s2 2 5) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 2985) (b := 1030) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2985) (b := 29782) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_3
  · exact good_sound (a := 2985) (b := 25670) sub' (by decide)
  · exact good_sound (a := 1323) (b := 644) sub' (by decide)
  · exact good_sound (a := 1195) (b := 772) sub' (by decide)
  · exact good_sound (a := 1195) (b := 516) sub' (by decide)
  · exact good_sound (a := 2985) (b := 1028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2985) (b := 29766) sub' (by decide)
  · exact good_sound (a := 2985) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2985) (b := 17414) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 16 (extend g_s1 9 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 937) (b := 31830) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1961) (b := 30806) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 6 16 _ sub' cert_4
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact good_sound (a := 17281) (b := 15486) sub' (by decide)

private def g_s3 : Graph := extend g_0 14 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 23 (extend g_s3 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 24 (extend g_s3 9 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 27 (extend g_s4 3 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1163) (b := 30836) sub' (by decide)
  · exact good_sound (a := 1163) (b := 30836) sub' (by decide)
  · exact good_sound (a := 2993) (b := 12) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2993) (b := 25678) sub' (by decide)
  · exact good_sound (a := 1163) (b := 30836) sub' (by decide)
  · exact good_sound (a := 1419) (b := 30836) sub' (by decide)
  · exact good_sound (a := 1675) (b := 30836) sub' (by decide)
  · exact good_sound (a := 1163) (b := 30836) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_7
  · exact good_sound (a := 2993) (b := 29774) sub' (by decide)
  · exact good_sound (a := 9355) (b := 22644) sub' (by decide)
  · exact good_sound (a := 2993) (b := 17422) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 32 (extend g_s3 9 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 937) (b := 31830) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_5
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_6
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1961) (b := 30806) sub' (by decide)
  · exact node_4 deg sub'
  · exact sound deg 3 32 _ sub' cert_8
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact good_sound (a := 17281) (b := 15486) sub' (by decide)

private def g_s5 : Graph := extend g_0 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 35 (extend g_s5 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 38 (extend g_s5 9 6) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 9 11

private def g_s7 : Graph := extend g_s6 2 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 42 (extend g_s7 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 43 (extend g_s7 3 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 44 (extend g_s7 3 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 42 _ sub' cert_11
  · exact good_sound (a := 2993) (b := 1038) sub' (by decide)
  · exact good_sound (a := 2993) (b := 12) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2993) (b := 25678) sub' (by decide)
  · exact good_sound (a := 2865) (b := 1166) sub' (by decide)
  · exact good_sound (a := 2737) (b := 1294) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_12
  · exact good_sound (a := 2993) (b := 1036) sub' (by decide)
  · exact sound deg 6 44 _ sub' cert_13
  · exact good_sound (a := 2993) (b := 29774) sub' (by decide)
  · exact good_sound (a := 2993) (b := 25614) sub' (by decide)
  · exact good_sound (a := 2993) (b := 17422) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 49 (extend g_s6 2 5) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 2985) (b := 1030) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2985) (b := 29782) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_14
  · exact good_sound (a := 2985) (b := 25670) sub' (by decide)
  · exact good_sound (a := 1323) (b := 644) sub' (by decide)
  · exact good_sound (a := 1195) (b := 772) sub' (by decide)
  · exact good_sound (a := 1195) (b := 516) sub' (by decide)
  · exact good_sound (a := 2985) (b := 1028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2985) (b := 29766) sub' (by decide)
  · exact good_sound (a := 2985) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2985) (b := 17414) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 50 (extend g_s5 9 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 937) (b := 31830) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_9
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 3 38 _ sub' cert_10
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1961) (b := 30806) sub' (by decide)
  · exact node_6 deg sub'
  · exact sound deg 6 50 _ sub' cert_15
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact good_sound (a := 17281) (b := 15486) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1195) (b := 30804) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1195) (b := 30804) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1195) (b := 30804) sub' (by decide)
  · exact good_sound (a := 1323) (b := 31444) sub' (by decide)
  · exact good_sound (a := 1195) (b := 31572) sub' (by decide)
  · exact good_sound (a := 1195) (b := 31316) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1195) (b := 30804) sub' (by decide)
  · exact good_sound (a := 1195) (b := 30804) sub' (by decide)
  · exact good_sound (a := 1195) (b := 30804) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29781

theorem PEqualNP.Outside.L_lib_29781 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29781.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
